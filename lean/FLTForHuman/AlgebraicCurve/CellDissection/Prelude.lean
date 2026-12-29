/-
The pin family's shared arc/edge prelude: the one home of the material every `CellDissection`
`S_` file repeats (the pin's `S_` files are self-contained, so each re-declares it; the port
keeps one body and imports it).

Contents, all under the pin's own names:

* `AlgebraicCurve.Cell.U` and `Cell.{hU, hKU, hUt}` — a cell's ambient open set is its chart's
  target;
* the radial loop `CellPeriods.γ`/`γ'` with its arc-wise regularity (`γ_sub_c`, `norm_γ_sub_c`,
  `r_arg_γ`, `γ_mem_K`, `γ_add_two_pi`, `continuous_γ`, `γd`, `γ'_eq_γd`, `continuous_γd`,
  `hasDerivAt_γ`) and the clamped derivative `rd` — the pin's `rd` *is* the landed
  `RadialGreen.radialDeriv`, kept here as an alias, and `continuous_rd`/`hasDerivAt_rd` are the
  pin's two rows about it;
* the loop's bookkeeping in the dissection (`loop_eq`, `loop'_eq`, `loop_mem_K`, `arc_lt`), the
  boundary integrand `gθ`/`gθd` and the arc twin `arc_twin`;
* the chart weight (`coeff_apply_self`, `coeff_mul_deriv`, `analyticAt_transition`,
  `continuousAt_coeff`, `continuousOn_gθd`, `edge_pair`) and the dissection's own arcs
  (`arcOf`, `side_arcOf`, `arcOf_side`, `edgeInt`, `arcInt`, `coeff_zero`, `minusArc_integral`).

`Residue.lean` (`RadialResidue`'s loop lemmas), `PeriodsResidues.lean` (its `Part_book_cell` /
`Part_book` blocks), `Crossing.lean`, `Jumps.lean`, `ArcValues.lean`, `CellFamily.lean` and
`Assembly.lean` import this module instead of carrying a second copy.  Every row here is a pin
row; the `spec-pin:` lines below are the union of the pin files the rows come from (the residue
node's three and the periods-and-residues node).  `dedup 'AlgebraicCurve/CellDissection'` is the
instrument that found them.

spec-pin: Theorems/Thm_Complex_integral_radial_loop_eq_two_pi_I_mul_sum_residue.lean
spec-pin: P2M/Sol/S_Complex_integral_radial_loop_eq_two_pi_I_mul_sum_residue.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_exists_int_pathIntegral_eq_sum_periods_add_sum_residues.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_exists_int_pathIntegral_eq_sum_periods_add_sum_residues.lean
-/
module

public import FLTForHuman.AlgebraicCurve.CellDissection.LocalCalculus
public import FLTForHuman.AlgebraicCurve.CellDissection.RadialLoop
public import FLTForHuman.AlgebraicCurve.Defs.CellDissection
public import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology Interval Manifold ContDiff

universe u v

section CellChartTarget

variable {F : Type*} [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)]
  [ChartedSpace ℂ (Place ℂ F)]

/-- The chart target of a cell, as a set: the pin's `Cell.U`. -/
def _root_.AlgebraicCurve.Cell.U (C : AlgebraicCurve.Cell F) : Set ℂ := C.ζ.target

theorem _root_.AlgebraicCurve.Cell.hU (C : AlgebraicCurve.Cell F) :
    IsOpen C.U := C.ζ.open_target

theorem _root_.AlgebraicCurve.Cell.hKU (C : AlgebraicCurve.Cell F) :
    C.R.K ⊆ C.U := C.hKt

theorem _root_.AlgebraicCurve.Cell.hUt (C : AlgebraicCurve.Cell F) :
    C.U ⊆ C.ζ.target := fun _ h => h

end CellChartTarget

namespace CellPeriods

theorem norm_exp_mul_I (φ : ℝ) : ‖exp (φ * I)‖ = 1 := norm_exp_ofReal_mul_I φ

theorem exp_mul_I_add_two_pi (φ : ℝ) : exp (((φ + 2 * π : ℝ) : ℂ) * I) = exp (φ * I) := by
  rw [ofReal_add, add_mul, exp_add]
  have : exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
    rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring]
    exact exp_two_pi_mul_I
  rw [this, mul_one]

theorem periodic_apply_arg {r : ℝ → ℝ} (hper : Function.Periodic r (2 * π)) {t : ℝ} (ht : 0 < t)
    (φ : ℝ) : r (arg ((t : ℂ) * exp (φ * I))) = r φ := by
  rw [arg_real_mul _ ht, arg_exp_mul_I, toIocMod]
  exact hper.sub_zsmul_eq _

/-- The pin's `CellPeriods.γ`: the loop `c + r φ · e^{iφ}`.  One body for the whole family:
`RadialResidue` (`Residue.lean`) uses this definition, it does not carry a second loop. -/
noncomputable def γ (c : ℂ) (r : ℝ → ℝ) (φ : ℝ) : ℂ := c + (r φ : ℂ) * exp (φ * I)

/-- The pin's `CellPeriods.γ'`, the velocity of `γ`. -/
noncomputable def γ' (r : ℝ → ℝ) (φ : ℝ) : ℂ :=
  (((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I)

section Loop

variable {c : ℂ} {r : ℝ → ℝ}
  (hcont : Continuous r) (hper : Function.Periodic r (2 * π)) (hpos : ∀ φ, 0 < r φ)

theorem γ_sub_c (φ : ℝ) : γ c r φ - c = (r φ : ℂ) * exp (φ * I) := by
  show c + (r φ : ℂ) * exp (φ * I) - c = (r φ : ℂ) * exp (φ * I)
  ring

include hpos in
theorem norm_γ_sub_c (φ : ℝ) : ‖γ c r φ - c‖ = r φ := by
  rw [γ_sub_c, norm_mul, norm_exp_mul_I, mul_one, Complex.norm_of_nonneg (hpos φ).le]

include hper hpos in
theorem r_arg_γ (φ : ℝ) : r (arg (γ c r φ - c)) = r φ := by
  rw [γ_sub_c]; exact periodic_apply_arg hper (hpos φ) φ

include hper hpos in

theorem γ_mem_K (φ : ℝ) : ‖γ c r φ - c‖ ≤ r (arg (γ c r φ - c)) := by
  rw [norm_γ_sub_c hpos, r_arg_γ hper hpos]

include hper in
theorem γ_add_two_pi (φ : ℝ) : γ c r (φ + 2 * π) = γ c r φ := by
  change c + (r (φ + 2 * π) : ℂ) * exp (((φ + 2 * π : ℝ) : ℂ) * I) =
    c + (r φ : ℂ) * exp ((φ : ℂ) * I)
  rw [hper φ, exp_mul_I_add_two_pi]

include hcont in
theorem continuous_γ : Continuous (γ c r) := by
  have h : γ c r = fun φ => c + (r φ : ℂ) * exp (φ * I) := rfl
  rw [h]; fun_prop

/-- The pin's `rd`, the clamped derivative: the landed `RadialGreen.radialDeriv`
(`CellDissection/RadialLoop.lean`), under the pin's name.  An alias, not a second definition. -/
noncomputable abbrev rd (r : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (φ : ℝ) : ℝ :=
  RadialGreen.radialDeriv r a b hab φ

theorem continuous_rd {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) :
    Continuous (rd r a b hab.le) :=
  (hC.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun φ => (projIcc a b hab.le φ).2

theorem hasDerivAt_rd {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ : ℝ}
    (hφ : φ ∈ Ioo a b) : HasDerivAt r (rd r a b hab.le φ) φ := by
  have hmem : φ ∈ Icc a b := ⟨hφ.1.le, hφ.2.le⟩
  have hd : DifferentiableAt ℝ r φ :=
    (hC.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hφ.1 hφ.2)
  have : rd r a b hab.le φ = deriv r φ := by
    rw [rd, RadialGreen.radialDeriv, projIcc_of_mem hab.le hmem]
    exact hd.derivWithin (uniqueDiffOn_Icc hab φ hmem)
  rw [this]
  exact hd.hasDerivAt

noncomputable def γd (r : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (φ : ℝ) : ℂ :=
  (((rd r a b hab φ : ℝ) : ℂ) + r φ * I) * exp (φ * I)

theorem γ'_eq_γd {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ : ℝ}
    (hφ : φ ∈ Ioo a b) : γ' r φ = γd r a b hab.le φ := by
  rw [show γ' r φ = (((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I) from rfl]
  rw [show γd r a b hab.le φ = (((rd r a b hab.le φ : ℝ) : ℂ) + r φ * I) * exp (φ * I)
    from rfl]
  rw [(hasDerivAt_rd hab hC hφ).deriv]

include hcont in
theorem continuous_γd {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) :
    Continuous (γd r a b hab.le) := by
  unfold γd
  have := continuous_rd hab hC
  fun_prop

theorem hasDerivAt_γ {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ : ℝ}
    (hφ : φ ∈ Ioo a b) : HasDerivAt (γ c r) (γ' r φ) φ := by
  have hr : HasDerivAt (fun φ => (r φ : ℂ)) ((deriv r φ : ℝ) : ℂ) φ := by
    have := hasDerivAt_rd hab hC hφ
    rw [← this.deriv] at this
    exact this.ofReal_comp
  have he : HasDerivAt (fun φ : ℝ => exp (φ * I)) (exp (φ * I) * I) φ := by
    have h : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) φ :=
      (hasDerivAt_id φ).ofReal_comp.mul_const I
    have h2 := (Complex.hasDerivAt_exp ((φ : ℂ) * I)).comp φ h
    rw [one_mul] at h2
    exact h2
  have := (hr.mul he).const_add c
  refine this.congr_deriv ?_
  rw [show γ' r φ = (((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I) from rfl]
  ring

end Loop

/-! ### The arcs of a radial region -/

section Arc

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

theorem loop_eq (R : AlgebraicCurve.RadialRegion) : R.loop = γ R.q R.r := rfl

theorem loop'_eq (R : AlgebraicCurve.RadialRegion) : R.loop' = γ' R.r := rfl

theorem loop_mem_K (R : AlgebraicCurve.RadialRegion) (s : ℝ) : R.loop s ∈ R.K :=
  γ_mem_K R.hper R.hpos s

theorem arc_lt (R : AlgebraicCurve.RadialRegion) (k : Fin R.N) : R.φs k.castSucc < R.φs k.succ :=
  R.hmono Fin.castSucc_lt_succ

noncomputable abbrev gθ (C : AlgebraicCurve.Cell F) (θ : Ω[F⁄ℂ]) (s : ℝ) : ℂ :=
  C.bdryIntegrand θ s

noncomputable def gθd (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) (θ : Ω[F⁄ℂ]) (s : ℝ) : ℂ :=
  coeffIn C.ζ θ (C.R.loop s) * γd C.R.r _ _ (arc_lt C.R k).le s

theorem gθ_eq_gθd (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) (θ : Ω[F⁄ℂ]) {s : ℝ}
    (hs : s ∈ Ioo (C.R.φs k.castSucc) (C.R.φs k.succ)) : gθ C θ s = gθd C k θ s := by
  simp only [gθ, AlgebraicCurve.Cell.bdryIntegrand, gθd, loop'_eq,
    γ'_eq_γd (arc_lt C.R k) (C.R.hC2 k) hs]

theorem bdry_mem (C : AlgebraicCurve.Cell F) (s : ℝ) :
    C.bdry s ∈ C.ζ.source ∧ C.ζ (C.bdry s) = C.R.loop s := by
  have ht : C.R.loop s ∈ C.ζ.target := C.hUt (C.hKU (loop_mem_K C.R s))
  exact ⟨C.ζ.map_target ht, C.ζ.right_inv ht⟩

/-- The pin's `arc_twin`: a function and its clamped derivative have the same interval
integral over an arc, and the function is integrable there. -/
theorem arc_twin {a b : ℝ} (hab : a < b) {H Hd : ℝ → ℂ} (hcont : ContinuousOn Hd (Icc a b))
    (heq : ∀ s ∈ Ioo a b, H s = Hd s) :
    IntervalIntegrable H volume a b ∧ (∫ s in a..b, H s) = ∫ s in a..b, Hd s := by
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι a b → H s = Hd s := by
    have hb : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({b} : Set ℝ) :=
      compl_mem_ae_iff.2 (measure_singleton _)
    filter_upwards [hb] with s hsb hsI
    rw [uIoc_of_le hab.le] at hsI
    exact heq s ⟨hsI.1, lt_of_le_of_ne hsI.2 hsb⟩
  have hint : IntervalIntegrable Hd volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  refine ⟨?_, integral_congr_ae hae⟩
  rw [intervalIntegrable_iff] at hint ⊢
  refine hint.congr ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  filter_upwards [hae] with s hs hsI
  exact (hs hsI).symm

end Arc

/-! ### The weight of an arc: the chart coefficient times the velocity -/

section Weight

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

theorem coeff_apply_self (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ) {Q : Place ℂ F}
    (hQ : Q ∈ ζ.source) (θ : Ω[F⁄ℂ]) :
    coeffIn ζ θ (ζ Q) = Q.readDifferential θ (extChartAt 𝓘(ℂ, ℂ) Q Q) *
      deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) := by
  simp only [coeffIn, ζ.left_inv hQ]

theorem coeff_mul_deriv (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ) {Q : Place ℂ F}
    (hQ : Q ∈ ζ.source)
    (hζa : AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζd : deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (θ : Ω[F⁄ℂ]) {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) (hzt : z t = ζ Q) :
    HasDerivAt (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm ∘ z)
        (deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * z') t ∧
      coeffIn ζ θ (z t) * z' =
        Q.readDifferential θ (extChartAt 𝓘(ℂ, ℂ) Q Q) *
          (deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * z') := by
  obtain ⟨-, hστ, -, -⟩ := AlgebraicCurve.CellCoeffProof.local_inverse ζ hQ hζa hζd
  have hσd : DifferentiableAt ℂ (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) :=
    (hστ.self_of_nhds).2.2.differentiableAt
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm)
        (deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q)) (z t) := by
      rw [hzt]; exact hσd.hasDerivAt
    exact h1.comp t hz
  · rw [hzt, coeff_apply_self ζ hQ θ]
    ring

theorem analyticAt_transition (ζ₁ ζ₂ : OpenPartialHomeomorph (Place ℂ F) ℂ) {Q : Place ℂ F}
    (h₁ : Q ∈ ζ₁.source)
    (hζ₁a : AnalyticAt ℂ (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζ₁d : deriv (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (hζ₂a : AnalyticAt ℂ (ζ₂ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q)) :
    AnalyticAt ℂ (ζ₂ ∘ ζ₁.symm) (ζ₁ Q) := by
  obtain ⟨h12, hστ, hσcont, hσc⟩ := AlgebraicCurve.CellCoeffProof.local_inverse ζ₁ h₁ hζ₁a hζ₁d
  set σ : ℂ → ℂ := extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ₁.symm with hσ
  have hσd : ∀ᶠ w in 𝓝 (ζ₁ Q), HasDerivAt σ
      (deriv (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (σ w))⁻¹ w := hστ.mono fun w hw => hw.2.2
  have hσa : AnalyticAt ℂ σ (ζ₁ Q) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hσd
    have hdiff : DifferentiableOn ℂ σ (Metric.ball (ζ₁ Q) ε) := fun w hw =>
      (hball w hw).differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt (Metric.ball_mem_nhds _ hε)
  have hev : (ζ₂ ∘ ζ₁.symm) =ᶠ[𝓝 (ζ₁ Q)] (ζ₂ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) ∘ σ := by
    filter_upwards [h12] with w hw
    show ζ₂ (ζ₁.symm w) = ζ₂ ((extChartAt 𝓘(ℂ, ℂ) Q).symm (extChartAt 𝓘(ℂ, ℂ) Q (ζ₁.symm w)))
    rw [(extChartAt 𝓘(ℂ, ℂ) Q).left_inv hw.2]
  refine AnalyticAt.congr ?_ hev.symm
  exact hζ₂a.comp_of_eq hσa hσc

end Weight

/-! ### The edge integrand along an arc -/

section Edge

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
theorem continuousAt_coeff (C : AlgebraicCurve.Cell F) {Q : Place ℂ F} (hQ : Q ∈ C.ζ.source)
    {θ : Ω[F⁄ℂ]} (hθ : 0 ≤ Q.ordDifferential θ) :
    ContinuousAt (coeffIn C.ζ θ) (C.ζ Q) :=
  (AlgebraicCurve.CellCoeffProof.coeff_eq_near hfg hF C.ζ hQ (C.analytic Q hQ) (C.deriv_ne Q hQ)
    hθ).2.continuousAt

include hfg hF in
theorem continuousOn_gθd (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) {θ : Ω[F⁄ℂ]}
    (hθ : ∀ s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ), 0 ≤ (C.bdry s).ordDifferential θ) :
    ContinuousOn (gθd C k θ) (Icc (C.R.φs k.castSucc) (C.R.φs k.succ)) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_
    (continuous_γd C.R.hcont (arc_lt C.R k) (C.R.hC2 k)).continuousAt
  obtain ⟨hsrc, hζ⟩ := bdry_mem C s
  have hc : ContinuousAt (coeffIn C.ζ θ) (C.R.loop s) := by
    rw [← hζ]; exact continuousAt_coeff hfg hF C hsrc (hθ s hs)
  exact hc.comp (continuous_γ C.R.hcont).continuousAt

include hfg hF in
theorem edge_pair (C C' : AlgebraicCurve.Cell F) (k : Fin C.R.N) (k' : Fin C'.R.N) (ψ : ℝ → ℝ)
    (hψanti : StrictAntiOn ψ (C'.R.arcIcc k')) (hψC1 : ContDiffOn ℝ 1 ψ (C'.R.arcIcc k'))
    (hψa : ψ (C'.R.φs k'.castSucc) = C.R.φs k.succ)
    (hψb : ψ (C'.R.φs k'.succ) = C.R.φs k.castSucc)
    (hbd : ∀ t ∈ C'.R.arcIcc k', C'.bdry t = C.bdry (ψ t))
    {V V' : Set ℂ} (hKV : C.R.K ⊆ V) (hKV' : C'.R.K ⊆ V')
    {η θ : Ω[F⁄ℂ]} {Ψ Ψ' : ℂ → ℂ} (hΨ : ∀ w ∈ V, HasDerivAt Ψ (coeffIn C.ζ η w) w)
    (hΨ' : ∀ w ∈ V', HasDerivAt Ψ' (coeffIn C'.ζ η w) w)
    (hθ : ∀ s ∈ C.R.arcIcc k, 0 ≤ (C.bdry s).ordDifferential θ) :
    ∃ J : ℂ,
      (∀ s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ),
        Ψ (C.R.loop s) - Ψ' (C'.ζ (C.bdry s)) = J) ∧
      (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), Ψ (C.R.loop s) * gθ C θ s) +
          (∫ t in (C'.R.φs k'.castSucc)..(C'.R.φs k'.succ), Ψ' (C'.R.loop t) * gθ C' θ t) =
        J * ∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), gθ C θ s := by
  set a := C.R.φs k.castSucc with ha
  set b := C.R.φs k.succ with hb
  set a' := C'.R.φs k'.castSucc with ha'
  set b' := C'.R.φs k'.succ with hb'
  have hab : a < b := arc_lt C.R k
  have hab' : a' < b' := arc_lt C'.R k'
  have harc : C.R.arcIcc k = Icc a b := rfl
  have harc' : C'.R.arcIcc k' = Icc a' b' := rfl
  rw [harc'] at hψanti hψC1 hbd
  rw [harc] at hθ
  set ζ := C.ζ with hζdef
  set ζ' := C'.ζ with hζ'def
  have hψcont : ContinuousOn ψ (Icc a' b') := hψC1.continuousOn
  have hψanti' : AntitoneOn ψ (Icc a' b') := hψanti.antitoneOn

  -- the pin's `ψd`, `continuous_ψd` and `hasDerivAt_ψd`, at `ContDiffOn ℝ 1`
  have hψd_cont : Continuous (RadialGreen.radialDeriv ψ a' b' hab'.le) :=
    (hψC1.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc a' b' hab'.le t).2
  have hψd_deriv : ∀ t ∈ Ioo a' b',
      HasDerivAt ψ (RadialGreen.radialDeriv ψ a' b' hab'.le t) t := by
    intro t ht
    have hmem : t ∈ Icc a' b' := ⟨ht.1.le, ht.2.le⟩
    have hd : DifferentiableAt ℝ ψ t :=
      (hψC1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hclamp : RadialGreen.radialDeriv ψ a' b' hab'.le t = deriv ψ t := by
      rw [RadialGreen.radialDeriv, projIcc_of_mem hab'.le hmem]
      exact hd.derivWithin (uniqueDiffOn_Icc hab' t hmem)
    rw [hclamp]
    exact hd.hasDerivAt

  have hψmaps : ∀ t ∈ Icc a' b', ψ t ∈ Icc a b := by
    intro t ht
    have h := hψanti'.image_Icc_subset ⟨t, ht, rfl⟩
    rwa [hψa, hψb] at h
  have hψmaps' : ∀ t ∈ Ioo a' b', ψ t ∈ Ioo a b := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [← hψb]
      exact hψanti ⟨ht.1.le, ht.2.le⟩ (right_mem_Icc.2 hab'.le) ht.2
    · rw [← hψa]
      exact hψanti (left_mem_Icc.2 hab'.le) ⟨ht.1.le, ht.2.le⟩ ht.1
  have hψsurj : ∀ s ∈ Icc a b, ∃ t ∈ Icc a' b', ψ t = s := by
    intro s hs
    have h := intermediate_value_Icc' hab'.le hψcont
    rw [hψa, hψb] at h
    exact h hs

  have hs' : ∀ s ∈ Icc a b, C.bdry s ∈ ζ'.source ∧ ζ' (C.bdry s) ∈ C'.R.K := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hψsurj s hs
    rw [← hbd t ht]
    obtain ⟨hsrc, hζ⟩ := bdry_mem C' t
    exact ⟨hsrc, by rw [hζ]; exact loop_mem_K C'.R t⟩

  set D : ℝ → ℂ := fun s => Ψ (C.R.loop s) - Ψ' (ζ' (C.bdry s)) with hD
  have hDd : ∀ s ∈ Ioo a b, HasDerivAt D 0 s := by
    intro s hs
    have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hsrc, hζs⟩ := bdry_mem C s
    obtain ⟨hsrc', hK'⟩ := hs' s hsI
    set Q := C.bdry s with hQ
    have hls : C.R.loop s ∈ V := hKV (loop_mem_K C.R s)
    have hz₂V : ζ' Q ∈ V' := hKV' hK'

    have hγ : HasDerivAt C.R.loop (C.R.loop' s) s := by
      rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab (C.R.hC2 k) hs

    obtain ⟨hW1, hW1'⟩ := coeff_mul_deriv ζ hsrc (C.analytic Q hsrc) (C.deriv_ne Q hsrc) η hγ
      hζs.symm
    have hd1 : HasDerivAt (fun s => Ψ (C.R.loop s))
        (coeffIn ζ η (C.R.loop s) * C.R.loop' s) s := (hΨ _ hls).comp s hγ

    have hTa : AnalyticAt ℂ (ζ' ∘ ζ.symm) (ζ Q) :=
      analyticAt_transition ζ ζ' hsrc (C.analytic Q hsrc) (C.deriv_ne Q hsrc) (C'.analytic Q hsrc')
    have hz₂ : HasDerivAt (fun s => ζ' (C.bdry s))
        (deriv (ζ' ∘ ζ.symm) (ζ Q) * C.R.loop' s) s := by
      have h1 : HasDerivAt (ζ' ∘ ζ.symm) (deriv (ζ' ∘ ζ.symm) (ζ Q)) (C.R.loop s) := by
        rw [← hζs]; exact hTa.differentiableAt.hasDerivAt
      exact h1.comp s hγ
    obtain ⟨hW2, hW2'⟩ := coeff_mul_deriv ζ' hsrc' (C'.analytic Q hsrc') (C'.deriv_ne Q hsrc') η
      hz₂ rfl
    have hd2 : HasDerivAt (fun s => Ψ' (ζ' (C.bdry s)))
        (coeffIn ζ' η (ζ' Q) * (deriv (ζ' ∘ ζ.symm) (ζ Q) * C.R.loop' s)) s :=
      (hΨ' _ hz₂V).comp s hz₂

    have hagree : (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm ∘ C.R.loop) =ᶠ[𝓝 s]
        (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ'.symm ∘ fun s => ζ' (C.bdry s)) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      show extChartAt 𝓘(ℂ, ℂ) Q (ζ.symm (C.R.loop u)) =
        extChartAt 𝓘(ℂ, ℂ) Q (ζ'.symm (ζ' (C.bdry u)))
      rw [ζ'.left_inv (hs' u ⟨hu.1.le, hu.2.le⟩).1]
      rfl
    have huniq : deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * C.R.loop' s =
        deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ'.symm) (ζ' Q) *
          (deriv (ζ' ∘ ζ.symm) (ζ Q) * C.R.loop' s) :=
      (hW1.congr_of_eventuallyEq hagree.symm).unique hW2
    have hcoeff : coeffIn ζ η (C.R.loop s) * C.R.loop' s =
        coeffIn ζ' η (ζ' Q) * (deriv (ζ' ∘ ζ.symm) (ζ Q) * C.R.loop' s) := by
      rw [hW1', hW2', huniq]
    have := hd1.sub hd2
    rw [hcoeff, sub_self] at this
    exact this

  have hDconst : ∀ s ∈ Ioo a b, ∀ s₀ ∈ Ioo a b, D s = D s₀ := by
    intro s hs s₀ hs₀
    refine (isOpen_Ioo (a := a) (b := b)).is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hDd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hDd u hu).deriv) hs hs₀
  set s₀ : ℝ := (a + b) / 2 with hs₀
  have hs₀I : s₀ ∈ Ioo a b := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩

  have hθ' : ∀ s ∈ Icc a b, 0 ≤ (C.bdry s).ordDifferential θ := hθ
  have hgd : ContinuousOn (gθd C k θ) (Icc a b) := continuousOn_gθd hfg hF C k hθ'
  have hΨl : ContinuousOn (fun s => Ψ (C.R.loop s)) (Icc a b) := by
    intro s hs
    exact ((hΨ _ (hKV (loop_mem_K C.R s))).continuousAt.comp
      (continuous_γ C.R.hcont).continuousAt).continuousWithinAt
  have hWf : ContinuousOn (fun s => Ψ' (ζ' (C.bdry s))) (Icc a b) := by
    intro s hs
    obtain ⟨hsrc', hK'⟩ := hs' s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt C.bdry s := by
      have ht : C.R.loop s ∈ ζ.target := C.hUt (C.hKU (loop_mem_K C.R s))
      exact (ζ.continuousAt_symm ht).comp (continuous_γ C.R.hcont).continuousAt
    have h2 : ContinuousAt ζ' (C.bdry s) := ζ'.continuousAt hsrc'
    have h3 : ContinuousAt Ψ' (ζ' (C.bdry s)) := (hΨ' _ (hKV' hK')).continuousAt
    exact (h3.comp h2).comp h1

  have hJclosed : ∀ s ∈ Icc a b, D s = D s₀ := by
    have hDc : ContinuousOn D (Icc a b) := hΨl.sub hWf
    have heq : EqOn D (fun _ => D s₀) (Ioo a b) := fun s hs => hDconst s hs s₀ hs₀I
    have := heq.of_subset_closure hDc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
    exact this
  refine ⟨D s₀, hJclosed, ?_⟩

  obtain ⟨-, hI1⟩ := arc_twin hab (hΨl.mul hgd)
    (H := fun s => Ψ (C.R.loop s) * gθ C θ s) fun s hs => by
      show Ψ (C.R.loop s) * gθ C θ s = Ψ (C.R.loop s) * gθd C k θ s
      rw [gθ_eq_gθd C k θ hs]

  obtain ⟨-, hI2⟩ := arc_twin hab hgd (H := gθ C θ) fun s hs => gθ_eq_gθd C k θ hs

  set G : ℝ → ℂ := fun s => Ψ' (ζ' (C.bdry s)) * gθd C k θ s with hG
  have hGc : ContinuousOn G (Icc a b) := hWf.mul hgd
  have hsub : (∫ t in a'..b', RadialGreen.radialDeriv ψ a' b' hab'.le t • (G ∘ ψ) t) =
      ∫ s in ψ a'..ψ b', G s := by
    refine integral_deriv_smul_comp'' (by rwa [uIcc_of_le hab'.le]) ?_
      hψd_cont.continuousOn ?_
    · intro t ht
      rw [min_eq_left hab'.le, max_eq_right hab'.le] at ht
      exact (hψd_deriv t ht).hasDerivWithinAt
    · rw [uIcc_of_le hab'.le]
      refine hGc.mono ?_
      have h := hψanti'.image_Icc_subset (a := a') (b := b')
      rwa [hψa, hψb] at h
  rw [hψa, hψb] at hsub
  have hsub' : (∫ t in a'..b', RadialGreen.radialDeriv ψ a' b' hab'.le t • (G ∘ ψ) t) =
      -∫ s in a..b, G s := by
    rw [hsub, integral_symm a b]

  have hHd3 : ContinuousOn (fun t => (RadialGreen.radialDeriv ψ a' b' hab'.le t : ℝ) •
      (G ∘ ψ) t) (Icc a' b') := by
    refine (hψd_cont.continuousOn.smul (hGc.comp hψcont ?_))
    exact fun t ht => hψmaps t ht
  have heq3 : ∀ t ∈ Ioo a' b',
      Ψ' (C'.R.loop t) * gθ C' θ t =
        (RadialGreen.radialDeriv ψ a' b' hab'.le t : ℝ) • (G ∘ ψ) t := by
    intro t ht
    have htI : t ∈ Icc a' b' := ⟨ht.1.le, ht.2.le⟩
    have hψt : ψ t ∈ Ioo a b := hψmaps' t ht
    obtain ⟨hsrc', hζt⟩ := bdry_mem C' t
    set Q := C'.bdry t with hQ
    have hQ' : Q = C.bdry (ψ t) := hbd t htI
    obtain ⟨hsrc, hζs⟩ := bdry_mem C (ψ t)
    rw [← hQ'] at hsrc hζs

    have hγ' : HasDerivAt C'.R.loop (C'.R.loop' t) t := by
      rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab' (C'.R.hC2 k') ht
    have hγ : HasDerivAt C.R.loop (C.R.loop' (ψ t)) (ψ t) := by
      rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab (C.R.hC2 k) hψt
    have hψ' : HasDerivAt ψ (RadialGreen.radialDeriv ψ a' b' hab'.le t) t := hψd_deriv t ht
    obtain ⟨hW1, hW1'⟩ := coeff_mul_deriv ζ' hsrc' (C'.analytic Q hsrc') (C'.deriv_ne Q hsrc') θ
      hγ' hζt.symm
    obtain ⟨hW2, hW2'⟩ := coeff_mul_deriv ζ hsrc (C.analytic Q hsrc) (C.deriv_ne Q hsrc) θ
      hγ hζs.symm

    have hcomp : HasDerivAt ((extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm ∘ C.R.loop) ∘ ψ)
        (deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * C.R.loop' (ψ t) *
          RadialGreen.radialDeriv ψ a' b' hab'.le t) t := by
      refine (hW2.scomp t hψ').congr_deriv ?_
      rw [Complex.real_smul]
      ring
    have hagree : (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ'.symm ∘ C'.R.loop) =ᶠ[𝓝 t]
        ((extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm ∘ C.R.loop) ∘ ψ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      show extChartAt 𝓘(ℂ, ℂ) Q (ζ'.symm (C'.R.loop u)) =
        extChartAt 𝓘(ℂ, ℂ) Q (ζ.symm (C.R.loop (ψ u)))
      have := hbd u ⟨hu.1.le, hu.2.le⟩
      exact congrArg (extChartAt 𝓘(ℂ, ℂ) Q) this
    have huniq : deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ'.symm) (ζ' Q) * C'.R.loop' t =
        deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * C.R.loop' (ψ t) *
          RadialGreen.radialDeriv ψ a' b' hab'.le t :=
      hW1.unique (hcomp.congr_of_eventuallyEq hagree)
    have hg : gθ C' θ t = gθ C θ (ψ t) * RadialGreen.radialDeriv ψ a' b' hab'.le t := by
      simp only [gθ, AlgebraicCurve.Cell.bdryIntegrand]
      rw [hW1', huniq, ← hζs, coeff_apply_self ζ hsrc θ]
      ring
    rw [hg, gθ_eq_gθd C k θ hψt, ← hζt]
    simp only [hG, Function.comp_apply, Complex.real_smul]
    rw [← hQ']
    ring
  obtain ⟨-, hI3⟩ := arc_twin hab' hHd3 heq3

  rw [hI1, hI3, hsub', hI2, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add,
    ← intervalIntegral.integral_const_mul]
  rotate_left
  · exact ((hΨl.mul hgd).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  · exact ((hGc.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable).neg
  refine integral_congr_ae ?_
  have hb' : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({b} : Set ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton _)
  filter_upwards [hb'] with s hsb hsI
  rw [uIoc_of_le hab.le] at hsI
  have hs : s ∈ Ioo a b := ⟨hsI.1, lt_of_le_of_ne hsI.2 hsb⟩
  have hDs : Ψ (C.R.loop s) - Ψ' (ζ' (C.bdry s)) = D s₀ := hDconst s hs s₀ hs₀I
  simp only [hG, Pi.mul_apply]
  rw [← hDs]
  ring

end Edge

/-! ### The dissection's own arcs and edges -/

section Global

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

noncomputable abbrev _root_.CellPeriods.arcOf (𝒟 : AlgebraicCurve.CellDissection F)
    (q : 𝒟.ιE × Bool) : Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N :=
  𝒟.arcOf q

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem side_arcOf (𝒟 : AlgebraicCurve.CellDissection F) (q : 𝒟.ιE × Bool) :
    𝒟.side (arcOf 𝒟 q).1 (arcOf 𝒟 q).2 = q :=
  Function.surjInv_eq (f := fun p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) => 𝒟.side p.1 p.2)
    𝒟.side_bij.surjective q

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The other inverse of `𝒟.side`: `arcOf` is a section, so `arcOf (side p) = p`. -/
theorem arcOf_side (𝒟 : AlgebraicCurve.CellDissection F) (p : Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) :
    arcOf 𝒟 (𝒟.side p.1 p.2) = p :=
  Function.leftInverse_surjInv 𝒟.side_bij p

noncomputable abbrev _root_.CellPeriods.edgeInt (𝒟 : AlgebraicCurve.CellDissection F)
    (θ : Ω[F⁄ℂ]) (e : 𝒟.ιE) : ℂ :=
  𝒟.edgeInt θ e

noncomputable def arcInt (𝒟 : AlgebraicCurve.CellDissection F)
    (H : (C : 𝒟.ιC) → ℝ → ℂ) (p : Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) : ℂ :=
  ∫ s in ((𝒟.cell p.1).R.φs p.2.castSucc)..((𝒟.cell p.1).R.φs p.2.succ), H p.1 s

end Global

/-! ### The sign identity -/

section Skel

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

omit [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem coeff_zero (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ) (w : ℂ) :
    coeffIn ζ (0 : Ω[F⁄ℂ]) w = 0 := by
  have : (ζ.symm w).DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) _
  simp only [coeffIn, Place.readDifferential_apply, Place.differentialCoeff_zero,
    Place.chartRead_apply, Place.evalAt_zero, zero_mul]

include hfg hF in
theorem minusArc_integral (𝒟 : AlgebraicCurve.CellDissection F) {θ : Ω[F⁄ℂ]} (e : 𝒟.ιE)
    (hθ : ∀ s ∈ ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.arcIcc (arcOf 𝒟 (e, true)).2),
      0 ≤ ((𝒟.cell (arcOf 𝒟 (e, true)).1).bdry s).ordDifferential θ) :
    arcInt 𝒟 (fun C s => gθ (𝒟.cell C) θ s) (arcOf 𝒟 (e, false)) = -edgeInt 𝒟 θ e := by
  set C := (arcOf 𝒟 (e, true)).1 with hC
  set k := (arcOf 𝒟 (e, true)).2 with hk
  set C' := (arcOf 𝒟 (e, false)).1 with hC'
  set k' := (arcOf 𝒟 (e, false)).2 with hk'
  have hs1 : 𝒟.side C k = (e, true) := side_arcOf 𝒟 (e, true)
  have hs2 : 𝒟.side C' k' = (e, false) := side_arcOf 𝒟 (e, false)
  obtain ⟨ψ, hψanti, hψC1, hψa, hψb, hbd⟩ := 𝒟.arc_rev C k C' k' (by simp only [hs1, hs2])
    (by simp only [hs1]) (by simp only [hs2])
  have h1 : ∀ w ∈ (univ : Set ℂ), HasDerivAt (fun _ : ℂ => (1 : ℂ))
      (coeffIn (𝒟.cell C).ζ (0 : Ω[F⁄ℂ]) w) w := fun w _ => by
    rw [coeff_zero]; exact hasDerivAt_const w 1
  have h1' : ∀ w ∈ (univ : Set ℂ), HasDerivAt (fun _ : ℂ => (1 : ℂ))
      (coeffIn (𝒟.cell C').ζ (0 : Ω[F⁄ℂ]) w) w := fun w _ => by
    rw [coeff_zero]; exact hasDerivAt_const w 1
  obtain ⟨J, hJ, hsum⟩ := edge_pair hfg hF (𝒟.cell C) (𝒟.cell C') k k' ψ hψanti hψC1 hψa hψb
    hbd (subset_univ _) (subset_univ _) h1 h1' hθ
  have hJ0 : J = 0 := by
    have := hJ _ (left_mem_Icc.2 (arc_lt _ k).le)
    rw [sub_self] at this
    exact this.symm
  rw [hJ0, zero_mul] at hsum
  simp only [one_mul] at hsum
  show (∫ t in ((𝒟.cell C').R.φs k'.castSucc)..((𝒟.cell C').R.φs k'.succ),
      gθ (𝒟.cell C') θ t) = -∫ s in ((𝒟.cell C).R.φs k.castSucc)..((𝒟.cell C).R.φs k.succ),
      gθ (𝒟.cell C) θ s
  linear_combination hsum

end Skel

end CellPeriods

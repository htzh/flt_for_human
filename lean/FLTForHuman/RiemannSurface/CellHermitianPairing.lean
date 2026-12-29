/-
# Cell-sum Hermitian pairing on regular differentials

For a cell dissection `𝒟` of the place surface `Place ℂ F`, this module defines the
cell-sum Hermitian pairing on regular differentials

```text
⟨θ₁, θ₂⟩_𝒟 = ∑_C ∫_{K_C} coeffIn (ζ_C) θ₁ · conj (coeffIn (ζ_C) θ₂)
```

and proves its sesquilinearity, conjugate symmetry, nonnegativity, and strict positivity.
Strict positivity is proved from the finite cell cover, the analyticity of the chart
coefficients, and the identity principle applied on a star-convex neighborhood of each
cell; no fundamental-domain or uniformization input is used.
-/
module

public import FLTForHuman.AlgebraicCurve.CellDissection.PeriodsResidues
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Reciprocity
public import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondenceBall
public import FLTForHuman.AlgebraicCurve.RegularProlongationResidueIntegralClosure
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Filter MeasureTheory Set Complex

namespace RiemannSurface

open AlgebraicCurve

/-! ## Basic regularity and coefficient lemmas -/

section RegularCoeff

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

private lemma ordDifferential_nonneg_of_mem_regular
    {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) (v : Place ℂ F) :
    0 ≤ v.ordDifferential θ := by
  haveI : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  obtain ⟨f, hf, rfl⟩ := (mem_regularDifferentials_iff (K := ℂ) (F := F)).1 hθ v
  have hcoeff : v.differentialCoeff (f • v.dCoord) = f := v.differentialCoeff_unique rfl
  change 0 ≤ v.ord (v.differentialCoeff (f • v.dCoord))
  rw [hcoeff]
  exact v.ord_nonneg_of_mem hf

lemma coeffIn_add_of_mem
    (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    {θ₁ θ₂ : Ω[F⁄ℂ]}
    (hθ₁ : θ₁ ∈ regularDifferentials ℂ F)
    (hθ₂ : θ₂ ∈ regularDifferentials ℂ F)
    {w : ℂ} (hw : w ∈ ζ.target) :
    coeffIn ζ (θ₁ + θ₂) w = coeffIn ζ θ₁ w + coeffIn ζ θ₂ w := by
  haveI hgen : ∀ v : Place ℂ F, v.DCoordGenerates :=
    dCoordGenerates_of_isCurveOver (K := ℂ) (F := F)
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  set Q : Place ℂ F := ζ.symm w
  have hQ : Q ∈ ζ.source := ζ.map_target hw
  have hζQ : ζ Q = w := ζ.right_inv hw
  rw [← hζQ]
  rw [CellPeriods.coeff_apply_self ζ hQ (θ₁ + θ₂),
    CellPeriods.coeff_apply_self ζ hQ θ₁,
    CellPeriods.coeff_apply_self ζ hQ θ₂]
  rw [Place.readDifferential_apply, Place.readDifferential_apply, Place.readDifferential_apply]
  rw [AlgebraicCurve.FibreSumProof.chartRead_center,
    AlgebraicCurve.FibreSumProof.chartRead_center,
    AlgebraicCurve.FibreSumProof.chartRead_center]
  have hmem₁ : Q.differentialCoeff θ₁ ∈ Q.toValuationSubring :=
    PrimitiveAlongProof.differentialCoeff_mem hθ₁ Q
  have hmem₂ : Q.differentialCoeff θ₂ ∈ Q.toValuationSubring :=
    PrimitiveAlongProof.differentialCoeff_mem hθ₂ Q
  have hadd : Q.differentialCoeff (θ₁ + θ₂) =
      Q.differentialCoeff θ₁ + Q.differentialCoeff θ₂ :=
    CellPeriods.differentialCoeff_add Q θ₁ θ₂
  rw [hadd]
  rw [Place.evalAt_add Q (Place.isRational_of_isCurveOver Q) hmem₁ hmem₂]
  ring

lemma coeffIn_smul_of_mem
    (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    (c : ℂ) {θ : Ω[F⁄ℂ]}
    (hθ : θ ∈ regularDifferentials ℂ F)
    {w : ℂ} (hw : w ∈ ζ.target) :
    coeffIn ζ (c • θ) w = c * coeffIn ζ θ w := by
  haveI hgen : ∀ v : Place ℂ F, v.DCoordGenerates :=
    dCoordGenerates_of_isCurveOver (K := ℂ) (F := F)
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  set Q : Place ℂ F := ζ.symm w
  have hQ : Q ∈ ζ.source := ζ.map_target hw
  have hζQ : ζ Q = w := ζ.right_inv hw
  rw [← hζQ]
  rw [CellPeriods.coeff_apply_self ζ hQ (c • θ),
    CellPeriods.coeff_apply_self ζ hQ θ]
  rw [Place.readDifferential_apply, Place.readDifferential_apply]
  rw [AlgebraicCurve.FibreSumProof.chartRead_center,
    AlgebraicCurve.FibreSumProof.chartRead_center]
  have hmem : Q.differentialCoeff θ ∈ Q.toValuationSubring :=
    PrimitiveAlongProof.differentialCoeff_mem hθ Q
  have hsmul : Q.differentialCoeff (c • θ) =
      algebraMap ℂ F c * Q.differentialCoeff θ :=
    CellPeriods.differentialCoeff_smul_base Q c θ
  rw [hsmul]
  have hmul := Place.evalAt_mul Q (Place.isRational_of_isCurveOver Q)
    (Q.algebraMap_mem' c) hmem
  rw [Place.evalAt_algebraMap] at hmul
  rw [hmul]
  ring

lemma continuousOn_coeffIn_of_mem
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (C : Cell F) {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) :
    ContinuousOn (coeffIn C.ζ θ) C.R.K := by
  intro z hz
  exact (CellPeriods.analyticAt_coeff (F := F) hfg hF C (C.hKt hz)
    (ordDifferential_nonneg_of_mem_regular hθ (C.ζ.symm z))).continuousAt.continuousWithinAt

end RegularCoeff

/-! ## The cell-sum pairing -/

section Pairing

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The cell-sum Hermitian pairing on regular differentials. -/
noncomputable def cellPair (𝒟 : CellDissection F)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) : ℂ :=
  ∑ C : 𝒟.ιC, ∫ z in (𝒟.cell C).R.K,
    coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ]) z *
      conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z)

end Pairing

/-! ## Linearity and conjugate symmetry -/

section Linearity

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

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
private lemma integrableOn_cell_mul_conj
    (𝒟 : CellDissection F) (C : 𝒟.ιC)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    IntegrableOn
      (fun z : ℂ => coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ]) z *
        conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z))
      (𝒟.cell C).R.K volume := by
  have h1 : ContinuousOn (coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ])) (𝒟.cell C).R.K :=
    continuousOn_coeffIn_of_mem hfg hF (𝒟.cell C) θ₁.2
  have h2 : ContinuousOn
      (fun z : ℂ => conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z)) (𝒟.cell C).R.K :=
    Complex.continuous_conj.comp_continuousOn'
      (continuousOn_coeffIn_of_mem hfg hF (𝒟.cell C) θ₂.2)
  exact (h1.mul h2).integrableOn_compact
    (CellPeriods.isCompact_K (𝒟.cell C).R)

include hfg hF in
theorem cellPair_add_left (𝒟 : CellDissection F)
    (θ₁ θ₁' θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 (θ₁ + θ₁') θ₂ = cellPair 𝒟 θ₁ θ₂ + cellPair 𝒟 θ₁' θ₂ := by
  simp only [cellPair]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro C _
  simp only [Submodule.coe_add]
  set f₁ := coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ])
  set f₁' := coeffIn (𝒟.cell C).ζ (θ₁' : Ω[F⁄ℂ])
  set f₂ := coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ])
  have hpt : Set.EqOn
      (fun z : ℂ => coeffIn (𝒟.cell C).ζ ((θ₁ : Ω[F⁄ℂ]) + (θ₁' : Ω[F⁄ℂ])) z *
        conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z))
      (fun z : ℂ => f₁ z * conj (f₂ z) + f₁' z * conj (f₂ z))
      (𝒟.cell C).R.K := by
    intro z hz
    dsimp only
    have hz' : z ∈ (𝒟.cell C).ζ.target := (𝒟.cell C).hKt hz
    rw [coeffIn_add_of_mem (𝒟.cell C).ζ θ₁.2 θ₁'.2 hz']
    simp only [f₁, f₁', f₂]
    ring
  rw [setIntegral_congr_fun
    (CellPeriods.isCompact_K (𝒟.cell C).R).isClosed.measurableSet hpt]
  have hi₁ : IntegrableOn (fun z : ℂ => f₁ z * conj (f₂ z)) (𝒟.cell C).R.K volume :=
    integrableOn_cell_mul_conj hfg hF 𝒟 C θ₁ θ₂
  have hi₂ : IntegrableOn (fun z : ℂ => f₁' z * conj (f₂ z)) (𝒟.cell C).R.K volume :=
    integrableOn_cell_mul_conj hfg hF 𝒟 C θ₁' θ₂
  exact integral_add hi₁ hi₂

include hfg hF in
theorem cellPair_smul_left (𝒟 : CellDissection F)
    (c : ℂ) (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 (c • θ₁) θ₂ = c * cellPair 𝒟 θ₁ θ₂ := by
  simp only [cellPair]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro C _
  simp only [Submodule.coe_smul]
  have hpt : Set.EqOn
      (fun z : ℂ => coeffIn (𝒟.cell C).ζ (c • (θ₁ : Ω[F⁄ℂ])) z *
        conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z))
      (fun z : ℂ => c * (coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ]) z *
        conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z)))
      (𝒟.cell C).R.K := by
    intro z hz
    dsimp only
    have hz' : z ∈ (𝒟.cell C).ζ.target := (𝒟.cell C).hKt hz
    rw [coeffIn_smul_of_mem (𝒟.cell C).ζ c θ₁.2 hz']
    ring
  rw [setIntegral_congr_fun
    (CellPeriods.isCompact_K (𝒟.cell C).R).isClosed.measurableSet hpt]
  exact integral_const_mul c _

theorem cellPair_conj_symm (𝒟 : CellDissection F)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ₂ θ₁ = conj (cellPair 𝒟 θ₁ θ₂) := by
  simp only [cellPair, map_sum]
  refine Finset.sum_congr rfl ?_
  intro C _
  rw [← integral_conj]
  refine setIntegral_congr_fun
    (CellPeriods.isCompact_K (𝒟.cell C).R).isClosed.measurableSet ?_
  intro z _
  simp only [map_mul, Complex.conj_conj]
  ring

end Linearity

/-! ## Nonnegativity -/

section Nonnegative

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

private lemma cellPair_self_eq
    (𝒟 : CellDissection F) (θ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ θ =
      ((∑ C : 𝒟.ιC, ∫ z in (𝒟.cell C).R.K,
        ‖coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [cellPair]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro C _
  have hcongr :
      (∫ z in (𝒟.cell C).R.K,
        coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z *
          conj (coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z)) =
      ∫ z in (𝒟.cell C).R.K,
        ((‖coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z‖ ^ 2 : ℝ) : ℂ) := by
    refine setIntegral_congr_fun
      (CellPeriods.isCompact_K (𝒟.cell C).R).isClosed.measurableSet ?_
    intro z _
    dsimp only
    rw [Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq]
  rw [hcongr]
  exact integral_ofReal

theorem cellPair_self_nonneg
    (𝒟 : CellDissection F) (θ : ↥(regularDifferentials ℂ F)) :
    0 ≤ (cellPair 𝒟 θ θ).re ∧ (cellPair 𝒟 θ θ).im = 0 := by
  rw [cellPair_self_eq 𝒟 θ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact Finset.sum_nonneg fun C _ =>
    setIntegral_nonneg
      (CellPeriods.isCompact_K (𝒟.cell C).R).isClosed.measurableSet
      (fun z _ => sq_nonneg _)

end Nonnegative

/-! ## Strict positivity -/

section Definite

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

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
private lemma coeffIn_eq_zero_on_K_of_cell_integral_zero
    (C : Cell F) {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F)
    (hint0 : ∫ z in C.R.K, ‖coeffIn C.ζ θ z‖ ^ 2 = 0) :
    ∀ z ∈ C.R.K, coeffIn C.ζ θ z = 0 := by
  have hcont : ContinuousOn (fun z : ℂ => ‖coeffIn C.ζ θ z‖ ^ 2) C.R.K :=
    ((continuousOn_coeffIn_of_mem hfg hF C hθ).norm).pow 2
  have hint : IntegrableOn (fun z : ℂ => ‖coeffIn C.ζ θ z‖ ^ 2) C.R.K volume :=
    hcont.integrableOn_compact (CellPeriods.isCompact_K C.R)
  have hae : (fun z : ℂ => ‖coeffIn C.ζ θ z‖ ^ 2) =ᵐ[volume.restrict C.R.K] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => sq_nonneg _) hint).mp hint0
  obtain ⟨m, M, hm, hmin, hmax⟩ :=
    CellPeriods.exists_bounds C.R.hcont C.R.hper C.R.hpos
  have hballK : Metric.ball C.R.q m ⊆ C.R.K := by
    intro z hz
    have hz' : ‖z - C.R.q‖ < m := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact le_trans hz'.le (hmin (arg (z - C.R.q)))
  have haeBall : (fun z : ℂ => ‖coeffIn C.ζ θ z‖ ^ 2) =ᵐ[volume.restrict (Metric.ball C.R.q m)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hballK hae
  have hcontBall : ContinuousOn (fun z : ℂ => ‖coeffIn C.ζ θ z‖ ^ 2)
      (Metric.ball C.R.q m) := hcont.mono hballK
  have hzeroBall : ∀ z ∈ Metric.ball C.R.q m, ‖coeffIn C.ζ θ z‖ ^ 2 = 0 := by
    have heqOn := MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume)
      haeBall Metric.isOpen_ball hcontBall continuousOn_const
    intro z hz
    exact heqOn hz
  obtain ⟨V, hVopen, hqV, hVstar, hKV, hVt⟩ :=
    CellPeriods.exists_star C.R C.ζ.open_target C.hKt
  have hAnalV : AnalyticOnNhd ℂ (coeffIn C.ζ θ) V := by
    intro z hz
    exact CellPeriods.analyticAt_coeff (F := F) hfg hF C
      (hVt hz) (ordDifferential_nonneg_of_mem_regular hθ (C.ζ.symm z))
  have hpre : IsPreconnected V :=
    (hVstar.isPathConnected hqV).isConnected.isPreconnected
  have hev : coeffIn C.ζ θ =ᶠ[𝓝 C.R.q] 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds C.R.q hm) ?_
    intro z hz
    have hsq : ‖coeffIn C.ζ θ z‖ ^ 2 = 0 := hzeroBall z hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hzeroV : EqOn (coeffIn C.ζ θ) 0 V :=
    hAnalV.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hqV hev
  intro z hz
  exact hzeroV (hKV hz)

include hfg hF in
private lemma readDifferential_center_eq_zero_of_coeffIn_zero
    (C : Cell F) {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F)
    (Q : Place ℂ F) (hQ : Q ∈ C.ζ.source)
    (hzero : coeffIn C.ζ θ (C.ζ Q) = 0) :
    Q.readDifferential θ (extChartAt 𝓘(ℂ, ℂ) Q Q) = 0 := by
  have hcalc := AlgebraicCurve.coeffIn_local_calculus (F := F) hfg hF C.ζ Q hQ
    (C.analytic Q hQ) (C.deriv_ne Q hQ) θ
  have h3 := (hcalc.1 (ordDifferential_nonneg_of_mem_regular hθ Q)).2.2
  set c := extChartAt 𝓘(ℂ, ℂ) Q Q with hc
  have hEq : coeffIn C.ζ θ ((C.ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) c) *
      deriv (C.ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) c =
      Q.readDifferential θ c :=
    Filter.EventuallyEq.eq_of_nhds (show _ =ᶠ[𝓝 c] _ from h3)
  simp only [hc, Function.comp_apply, extChartAt_to_inv] at hEq
  rw [hzero, zero_mul] at hEq
  exact hEq.symm

include hfg hF in
private lemma eq_zero_of_readDifferential_center_zero
    {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F)
    (hread : ∀ Q : Place ℂ F, Q.readDifferential θ (extChartAt 𝓘(ℂ, ℂ) Q Q) = 0) :
    θ = 0 := by
  classical
  haveI hgen : ∀ v : Place ℂ F, v.DCoordGenerates :=
    dCoordGenerates_of_isCurveOver (K := ℂ) (F := F)
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  haveI : HasCanonicalDivisor (K := ℂ) (F := F) :=
    hasCanonicalDivisor_of_isCurveOver (K := ℂ) (F := F)
  refine Classical.byContradiction fun hθ0 => ?_
  have hpos : ∀ Q : Place ℂ F, 0 < Q.ordDifferential θ := by
    intro Q
    have hderiv : deriv (Q.chartRead Q.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 :=
      (AlgebraicCurve.CorrespondenceBallProof.chartRead_dCoordFn hF Q).2.2
    have hreadQ := hread Q
    rw [Place.readDifferential_apply,
      AlgebraicCurve.FibreSumProof.chartRead_center] at hreadQ
    have heval0 : Q.evalAt (Q.differentialCoeff θ) = 0 :=
      (mul_eq_zero.mp hreadQ).resolve_right hderiv
    have hmem : Q.differentialCoeff θ ∈ Q.toValuationSubring :=
      PrimitiveAlongProof.differentialCoeff_mem hθ Q
    by_cases hcoeff0 : Q.differentialCoeff θ = 0
    · exfalso
      apply hθ0
      rw [← Q.differentialCoeff_smul_dCoord θ, hcoeff0, zero_smul]
    · exact Place.ord_pos_of_evalAt_eq_zero Q (Place.isRational_of_isCurveOver Q)
        hcoeff0 hmem heval0
  obtain ⟨D, hD⟩ := HasCanonicalDivisor.exists_divisor (K := ℂ) (F := F) θ hθ0
  have hsupp : (Set.univ : Set (Place ℂ F)) ⊆ ↑D.support := by
    intro Q _
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hD Q]
    exact (hpos Q).ne'
  have hinf : Infinite (Place ℂ F) := by
    obtain ⟨x, htr, hfd⟩ := hfg
    haveI : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F := hfd
    obtain ⟨P₀⟩ :=
      AlgebraicCurve.RegularProlongation.ResidueIntegralClosure.nonempty_place_of_transcendental
        (K := ℂ) (F := F) (x := x) htr
    exact ReciprocityAssembly.infinite_place P₀
  have hfin : (Set.univ : Set (Place ℂ F)).Finite := D.support.finite_toSet.subset hsupp
  exact (Set.finite_univ_iff.1 hfin).not_infinite hinf

include hfg hF in
theorem eq_zero_of_cellPair_self_eq_zero
    (𝒟 : CellDissection F) (θ : ↥(regularDifferentials ℂ F))
    (hzero : cellPair 𝒟 θ θ = 0) : θ = 0 := by
  classical
  have hsum : (∑ C : 𝒟.ιC, ∫ z in (𝒟.cell C).R.K,
      ‖coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z‖ ^ 2 : ℝ) = 0 := by
    have h := hzero
    rw [cellPair_self_eq 𝒟 θ] at h
    exact Complex.ofReal_eq_zero.mp h
  have hnonneg : ∀ C ∈ (Finset.univ : Finset 𝒟.ιC),
      0 ≤ ∫ z in (𝒟.cell C).R.K,
        ‖coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z‖ ^ 2 := by
    intro C _
    exact setIntegral_nonneg
      (CellPeriods.isCompact_K (𝒟.cell C).R).isClosed.measurableSet
      (fun z _ => sq_nonneg _)
  have hterm : ∀ C : 𝒟.ιC,
      ∫ z in (𝒟.cell C).R.K, ‖coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z‖ ^ 2 = 0 := by
    intro C
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum C (Finset.mem_univ C)
  have hcoeffZero : ∀ (C : 𝒟.ιC) (z : ℂ), z ∈ (𝒟.cell C).R.K →
      coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) z = 0 := by
    intro C z hz
    exact coeffIn_eq_zero_on_K_of_cell_integral_zero hfg hF (𝒟.cell C) θ.2 (hterm C) z hz
  have hread : ∀ Q : Place ℂ F,
      Q.readDifferential (θ : Ω[F⁄ℂ]) (extChartAt 𝓘(ℂ, ℂ) Q Q) = 0 := by
    intro Q
    have hQcover : Q ∈ (⋃ C : 𝒟.ιC, (𝒟.cell C).carrier) := by
      rw [𝒟.cover]
      trivial
    rw [Set.mem_iUnion] at hQcover
    obtain ⟨C, hC⟩ := hQcover
    rcases hC with ⟨z, hzK, hzQ⟩
    have hQsrc : Q ∈ (𝒟.cell C).ζ.source := by
      rw [← hzQ]
      exact (𝒟.cell C).ζ.map_target ((𝒟.cell C).hKt hzK)
    have hζQ : (𝒟.cell C).ζ Q = z := by
      rw [← hzQ]
      exact (𝒟.cell C).ζ.right_inv ((𝒟.cell C).hKt hzK)
    have hzeroζ : coeffIn (𝒟.cell C).ζ (θ : Ω[F⁄ℂ]) ((𝒟.cell C).ζ Q) = 0 := by
      rw [hζQ]
      exact hcoeffZero C z hzK
    exact readDifferential_center_eq_zero_of_coeffIn_zero hfg hF (𝒟.cell C) θ.2 Q hQsrc hzeroζ
  have hθ0 : (θ : Ω[F⁄ℂ]) = 0 :=
    eq_zero_of_readDifferential_center_zero hfg hF θ.2 hread
  exact Subtype.ext hθ0

end Definite

end RiemannSurface

export RiemannSurface (cellPair cellPair_add_left cellPair_smul_left
  cellPair_conj_symm cellPair_self_nonneg eq_zero_of_cellPair_self_eq_zero)

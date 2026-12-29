/-
  Route-2 universal coefficient ring (with the intrinsic denominators only) and
  the transfer of the complex analytic `x`-only identities to formal power series.
-/
module

public import FLTForHuman.ModularCurve.TateXSeriesCoeff
public import FLTForHuman.ModularCurve.TateXVanishing
public import FLTForHuman.ModularCurve.TateXAdd
public import FLTForHuman.ModularForms.QCoeff
public import FLTForHuman.ModularCurve.Analytic.QParamUnique
public import FLTForHuman.TateCurve.Defect
public import FLTForHuman.TateCurve.QShift
public import FLTForHuman.Elliptic.PeriodPair.Separation
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Complex Real Filter
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm BigOperators NNReal
open UpperHalfPlane hiding I
open ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open PeriodPair WLight
open LaurentPolynomial AddMonoidAlgebra

namespace ModularCurve.TateX

/-- The intrinsic denominators of the universal addition identities:
`C, D, 1-C, 1-D, 1-CD, D-C` (i.e. `C, D, 1-C, 1-D, 1-CD, C-D`). -/
def denom0 : LPoly2 :=
  varC * varD * (1 - varC) * (1 - varD) * (1 - varC * varD) * (varD - varC)

/-- The universal coefficient ring for the formal point-addition identities. -/
abbrev URing0 : Type := Localization.Away denom0

lemma evalR_denom0_ne_zero (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    evalR F c d hc0 hd0 denom0 ≠ 0 := by
  have h1c : (1 : F) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have h1d : (1 : F) - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd1)
  have h1cd : (1 : F) - c * d ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
  simp only [denom0, map_mul, evalR_varC, evalR_varD, map_sub, map_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) h1c) h1d)
    h1cd) hdc

/-- Evaluation of the intrinsic universal ring at a non-degenerate pair. -/
def evalL0 (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    URing0 →+* F :=
  IsLocalization.Away.lift denom0
    (isUnit_iff_ne_zero.mpr
      (evalR_denom0_ne_zero F c d hc0 hd0 hc1 hd1 hcd hdc))

@[simp] lemma evalL0_varC (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc (algebraMap LPoly2 URing0 varC) = c := by
  rw [evalL0, IsLocalization.Away.lift_eq]
  simp

@[simp] lemma evalL0_varD (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc (algebraMap LPoly2 URing0 varD) = d := by
  rw [evalL0, IsLocalization.Away.lift_eq]
  simp

lemma evalL0_algebraMap (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) (a : LPoly2) :
    evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc (algebraMap LPoly2 URing0 a) =
      evalR F c d hc0 hd0 a := by
  rw [evalL0, IsLocalization.Away.lift_eq]

variable {F : Type*} [Field F] [CharZero F]

/-- Two-variable Laurent-polynomial vanishing on an infinite product set over an
arbitrary characteristic-zero field. -/
lemma laurent2_eval_eq_zero_of_infinite_field (p : LPoly2)
    {S1 S2 : Set F} (hS1 : S1.Infinite) (hS2 : S2.Infinite)
    (h01 : ∀ x ∈ S1, x ≠ 0) (h02 : ∀ x ∈ S2, x ≠ 0)
    (h : ∀ c (hc : c ∈ S1), ∀ d (hd : d ∈ S2),
      evalR F c d (h01 c hc) (h02 d hd) p = 0) : p = 0 := by
  classical
  apply LaurentPolynomial.ext
  intro i
  change p.coeff i = (0 : LaurentPolynomial ℤ)
  have hcoeff_eval : ∀ c (hc : c ∈ S1),
      LaurentPolynomial.eval₂ (Int.castRingHom F) (Units.mk0 c (h01 c hc)) (p.coeff i) = 0 := by
    intro c hc
    let fc : LaurentPolynomial ℤ →+* F :=
      LaurentPolynomial.eval₂ (Int.castRingHom F) (Units.mk0 c (h01 c hc))
    let q : LaurentPolynomial F := mapOuter fc p
    have hq_eval : ∀ d (hd : d ∈ S2),
        LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d (h02 d hd)) q = 0 := by
      intro d hd
      show LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d (h02 d hd)) (mapOuter fc p) = 0
      rw [eval₂_comp_mapOuter]
      have hcomp : (RingHom.id F).comp fc = fc := rfl
      rw [hcomp]
      exact h c hc d hd
    have hq0 : q = 0 :=
      ModularCurve.TateX.laurent_eval_eq_zero_of_infinite (f := RingHom.id F)
        Function.injective_id q hS2 h02 hq_eval
    have hcoeffq : q.coeff i = 0 := by rw [hq0]; simp
    rw [show q = mapOuter fc p from rfl, coeff_mapOuter] at hcoeffq
    exact hcoeffq
  exact ModularCurve.TateX.laurent_eval_eq_zero_of_infinite (f := Int.castRingHom F)
    (Int.cast_injective) (p.coeff i) hS1 h01 hcoeff_eval

/-- A coefficient in the intrinsic universal ring that vanishes under evaluation at every
pair in `S1 × S2` is zero. -/
lemma URing0_eq_zero_of_eval_eq_zero {S1 S2 : Set F}
    (hS1 : S1.Infinite) (hS2 : S2.Infinite)
    (h01 : ∀ x ∈ S1, x ≠ 0) (h02 : ∀ x ∈ S2, x ≠ 0)
    (h11 : ∀ x ∈ S1, x ≠ 1) (h12 : ∀ x ∈ S2, x ≠ 1)
    (hcd : ∀ x ∈ S1, ∀ y ∈ S2, x * y ≠ 1)
    (hdc : ∀ x ∈ S1, ∀ y ∈ S2, y - x ≠ 0)
    {x : URing0}
    (h : ∀ c (hc : c ∈ S1), ∀ d (hd : d ∈ S2),
      evalL0 F c d (h01 c hc) (h02 d hd) (h11 c hc) (h12 d hd)
        (hcd c hc d hd) (hdc c hc d hd) x = 0) : x = 0 := by
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj denom0 x
  have ha : a = 0 := by
    apply laurent2_eval_eq_zero_of_infinite_field a hS1 hS2 h01 h02
    intro c hc d hd
    have hx' := congrArg (evalL0 F c d (h01 c hc) (h02 d hd) (h11 c hc) (h12 d hd)
      (hcd c hc d hd) (hdc c hc d hd)) hx
    rw [map_mul, map_pow, h c hc d hd, zero_mul] at hx'
    rw [evalL0_algebraMap] at hx'
    exact hx'.symm
  rw [ha, map_zero] at hx
  have hu : IsUnit ((algebraMap LPoly2 URing0 denom0) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit denom0).pow n
  rcases hu with ⟨u, hu⟩
  have hx' := congrArg (fun y : URing0 => y * (u⁻¹ : URing0ˣ)) hx
  rw [← hu] at hx'
  simpa [mul_assoc] using hx'

section AnalyticCertificate

open ModularCurve.TateXBridge

/-- The analytic Tate `x`-coordinate at a fixed complex point. -/
def xAtFun (z : ℂ) : ℍ → ℂ := fun τ => xAt (periodPairOfTau τ) z

lemma cuspFunction_one_const' (c : ℂ) :
    cuspFunction (1 : ℝ) (fun _ : ℍ => c) = fun _ => c := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
      (tendsto_const_nhds (x := c)).limUnder_eq
  · have hq' := Function.Periodic.cuspFunction_eq_of_nonzero (h := (1 : ℝ))
      (f := fun _ : ℂ => c) hq
    simpa [cuspFunction, Function.comp_def] using hq'

lemma analyticAt_cuspFunction_const' (c : ℂ) :
    AnalyticAt ℂ (cuspFunction (1 : ℝ) (fun _ : ℍ => c)) 0 := by
  rw [cuspFunction_one_const']
  exact analyticAt_const

lemma analyticAt_cuspFunction_smul' (a : ℂ) {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction (1 : ℝ) f) 0) :
    AnalyticAt ℂ (cuspFunction (1 : ℝ) (a • f)) 0 := by
  have hcf : cuspFunction (1 : ℝ) (a • f) = a • cuspFunction (1 : ℝ) f := by
    have hh := Function.Periodic.cuspFunction_smul (h := (1 : ℝ)) (f := f ∘ ofComplex)
      hf.continuousAt a
    have hsm : (a • f) ∘ ofComplex = a • (f ∘ ofComplex) := rfl
    rw [cuspFunction, hsm]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.const_smul (c := a)

lemma analyticAt_cuspFunction_sub' {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction (1 : ℝ) f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction (1 : ℝ) (f - g)) 0 := by
  have hcf : cuspFunction (1 : ℝ) (f - g) = cuspFunction 1 f - cuspFunction 1 g := by
    have hh := Function.Periodic.cuspFunction_sub (h := (1 : ℝ)) (f := f ∘ ofComplex)
      (g := g ∘ ofComplex) hf.continuousAt hg.continuousAt
    have hsub : (f - g) ∘ ofComplex = (f ∘ ofComplex) - (g ∘ ofComplex) := rfl
    rw [cuspFunction, hsub]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.sub hg

lemma analyticAt_cuspFunction_add' {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction (1 : ℝ) f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction (1 : ℝ) (f + g)) 0 := by
  have hcf : cuspFunction (1 : ℝ) (f + g) = cuspFunction 1 f + cuspFunction 1 g := by
    have hh := Function.Periodic.cuspFunction_add (h := (1 : ℝ)) (f := f ∘ ofComplex)
      (g := g ∘ ofComplex) hf.continuousAt hg.continuousAt
    have hadd : (f + g) ∘ ofComplex = (f ∘ ofComplex) + (g ∘ ofComplex) := rfl
    rw [cuspFunction, hadd]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.add hg

lemma analyticAt_cuspFunction_mul' {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction (1 : ℝ) f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction (1 : ℝ) (f * g)) 0 := by
  have hcf : cuspFunction (1 : ℝ) (f * g) = cuspFunction 1 f * cuspFunction 1 g := by
    have hh := UpperHalfPlane.cuspFunction_mul (h := (1 : ℝ)) (f := f) (g := g)
      hf.continuousAt hg.continuousAt
    rw [cuspFunction, cuspFunction]
    simpa [cuspFunction, Function.comp_def] using hh
  rw [hcf]
  exact hf.mul hg

lemma qExpansion_const' (c : ℂ) :
    qExpansion (1 : ℝ) (fun _ : ℍ => c) = PowerSeries.C c := by
  have hfun : (fun _ : ℍ => c) = c • (1 : ℍ → ℂ) := by
    funext τ; simp
  have hc : AnalyticAt ℂ (cuspFunction (1 : ℝ) ((1 : ℍ → ℂ))) 0 := by
    have hfun1 : (fun _ : ℍ => (1 : ℂ)) = (1 : ℍ → ℂ) := by funext; simp
    rw [← hfun1]
    exact analyticAt_cuspFunction_const' 1
  rw [hfun, UpperHalfPlane.qExpansion_smul hc, UpperHalfPlane.qExpansion_one,
    PowerSeries.smul_eq_C_mul, mul_one]

lemma qExpansion_eq_mk_of_hasSum {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ => c m * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ)) :
    qExpansion (1 : ℝ) f = PowerSeries.mk c := by
  have hs : HasQCoeffWith f c := by
    intro τ
    simpa [smul_eq_mul] using hf τ
  ext n
  rw [PowerSeries.coeff_mk]
  exact qCoeff_eq_of_hasSum hs n

lemma hasQCoeffWith_xAtFun {z : ℂ} (hzim : z.im = 0) (hz : z ∈ Complex.integerComplement) :
    HasQCoeffWith (xAtFun z)
      (xSeriesCoeff (Complex.exp (2 * Real.pi * Complex.I * z))) := by
  intro τ
  have h := hasSum_xSeriesCoeff_xAt hzim hz τ
  simpa [xAtFun, smul_eq_mul] using h

lemma analyticAt_cuspFunction_xAtFun {z : ℂ} (hzim : z.im = 0)
    (hz : z ∈ Complex.integerComplement) :
    AnalyticAt ℂ (cuspFunction (1 : ℝ) (xAtFun z)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero_of_hasSum_qCoeff
    (hasQCoeff_of_hasSum (hasQCoeffWith_xAtFun hzim hz))

lemma qExpansion_xAtFun {z : ℂ} (hzim : z.im = 0)
    (hz : z ∈ Complex.integerComplement) :
    qExpansion (1 : ℝ) (xAtFun z) =
      XSeries ℂ (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  unfold XSeries
  apply qExpansion_eq_mk_of_hasSum
  intro τ
  exact hasSum_xSeriesCoeff_xAt hzim hz τ


/-- Periodicity of `a4an`. -/
lemma periodic_a4an :
    Function.Periodic (a4an ∘ ofComplex) 1 := by
  have hE : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₄) one_mem_strictPeriods_SL
  intro τ
  have h := hE τ
  simp only [Function.comp_apply] at h ⊢
  unfold a4an
  rw [h]

lemma mdifferentiable_a4an : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a4an := by
  have hfun : a4an =
      (48⁻¹ : ℂ) • ((fun _ : ℍ => (1 : ℂ)) - (ModularForm.E₄ : ℍ → ℂ)) := by
    funext τ
    unfold a4an
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  exact MDifferentiable.const_smul (48⁻¹)
    (mdifferentiable_const.sub (ModularFormClass.holo ModularForm.E₄))

lemma bdd_a4an : IsBoundedAtImInfty a4an := by
  have hfun : a4an =
      (48⁻¹ : ℂ) • ((fun _ : ℍ => (1 : ℂ)) - (ModularForm.E₄ : ℍ → ℂ)) := by
    funext τ
    unfold a4an
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  refine Filter.BoundedAtFilter.smul (48⁻¹ : ℂ) ?_
  exact Filter.BoundedAtFilter.add (Filter.const_boundedAtFilter atImInfty (1 : ℂ))
    (ModularFormClass.bdd_at_infty ModularForm.E₄).neg

lemma periodic_a6an :
    Function.Periodic (a6an ∘ ofComplex) 1 := by
  have hE4 : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₄) one_mem_strictPeriods_SL
  have hE6 : Function.Periodic ((ModularForm.E₆ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₆) one_mem_strictPeriods_SL
  intro τ
  have h4 := hE4 τ
  have h6 := hE6 τ
  simp only [Function.comp_apply] at h4 h6 ⊢
  unfold a6an
  rw [h4, h6]

lemma mdifferentiable_a6an : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a6an := by
  have hfun : a6an =
      (1728⁻¹ : ℂ) • (((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) +
        (2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) := by
    funext τ
    unfold a6an
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  refine MDifferentiable.const_smul (1728⁻¹) ?_
  refine MDifferentiable.add ?_ ?_
  · refine MDifferentiable.sub ?_ ?_
    · exact mdifferentiable_const
    · exact (ModularFormClass.holo ModularForm.E₄).const_smul (3 : ℂ)
  · exact (ModularFormClass.holo ModularForm.E₆).const_smul (2 : ℂ)

lemma bdd_a6an : IsBoundedAtImInfty a6an := by
  have hfun : a6an =
      (1728⁻¹ : ℂ) • (((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) +
        (2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) := by
    funext τ
    unfold a6an
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  have h1 : IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)) :=
    Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  have h3 : IsBoundedAtImInfty ((3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) :=
    Filter.BoundedAtFilter.smul (3 : ℂ) (ModularFormClass.bdd_at_infty ModularForm.E₄)
  have h2 : IsBoundedAtImInfty ((2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) :=
    Filter.BoundedAtFilter.smul (2 : ℂ) (ModularFormClass.bdd_at_infty ModularForm.E₆)
  exact Filter.BoundedAtFilter.smul (1728⁻¹ : ℂ)
    ((h1.add h3.neg).add h2)

lemma qExpansion_a4an :
    qExpansion (1 : ℝ) a4an = a4Series ℂ := by
  have hq' : qExpansion (1 : ℝ) (fun τ : ℍ =>
      (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) =
      PowerSeries.mk (fun n => (PowerSeries.map (Int.castRingHom ℂ)
        ModularCurve.tateA4).coeff n) := by
    simpa using ModularCurve.TateXAdd.qExpansion_a4 1
  unfold a4an a4Series
  rw [hq']
  ext n
  simp [PowerSeries.coeff_map]

lemma qExpansion_a6an :
    qExpansion (1 : ℝ) a6an = a6Series ℂ := by
  have hq' : qExpansion (1 : ℝ) (fun τ : ℍ =>
      (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) =
      PowerSeries.mk (fun n => (PowerSeries.map (Int.castRingHom ℂ)
        ModularCurve.tateA6).coeff n) := by
    simpa using ModularCurve.TateXAdd.qExpansion_a6 1
  unfold a6an a6Series
  rw [hq']
  ext n
  simp [PowerSeries.coeff_map]

lemma hasSum_a4an (τ : ℍ) :
    HasSum (fun n : ℕ => (a4Series ℂ).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (a4an τ) := by
  have hs := UpperHalfPlane.hasSum_qExpansion one_pos periodic_a4an mdifferentiable_a4an
    bdd_a4an τ
  rw [qExpansion_a4an] at hs
  simpa [smul_eq_mul] using hs

lemma hasSum_a6an (τ : ℍ) :
    HasSum (fun n : ℕ => (a6Series ℂ).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (a6an τ) := by
  have hs := UpperHalfPlane.hasSum_qExpansion one_pos periodic_a6an mdifferentiable_a6an
    bdd_a6an τ
  rw [qExpansion_a6an] at hs
  simpa [smul_eq_mul] using hs


section UniversalVariables

noncomputable def cU : URing0 := algebraMap LPoly2 URing0 varC
noncomputable def dU : URing0 := algebraMap LPoly2 URing0 varD

lemma isUnit_algebraMap_of_mul_eq_denom (a b : LPoly2)
    (h : denom0 = a * b) : IsUnit (algebraMap LPoly2 URing0 a) := by
  have hd : IsUnit (algebraMap LPoly2 URing0 denom0) :=
    IsLocalization.Away.algebraMap_isUnit denom0
  have hd' : IsUnit (algebraMap LPoly2 URing0 (a * b)) := by
    rw [← h]; exact hd
  rw [map_mul] at hd'
  exact isUnit_of_mul_isUnit_left hd' 

lemma cU_isUnit : IsUnit cU :=
  isUnit_algebraMap_of_mul_eq_denom varC
    (varD * (1 - varC) * (1 - varD) * (1 - varC * varD) * (varD - varC))
    (by rw [denom0]; ring)

lemma dU_isUnit : IsUnit dU :=
  isUnit_algebraMap_of_mul_eq_denom varD
    (varC * (1 - varC) * (1 - varD) * (1 - varC * varD) * (varD - varC))
    (by rw [denom0]; ring)

noncomputable def cUinv : URing0 := ↑(cU_isUnit.unit⁻¹)
noncomputable def dUinv : URing0 := ↑(dU_isUnit.unit⁻¹)

lemma cU_mul_cUinv : cU * cUinv = 1 := by
  rw [← cU_isUnit.unit_spec]
  change (cU_isUnit.unit : URing0) * ↑(cU_isUnit.unit⁻¹) = 1
  exact Units.mul_inv _

lemma cUinv_mul_cU : cUinv * cU = 1 := by
  rw [← cU_isUnit.unit_spec]
  change ↑(cU_isUnit.unit⁻¹) * (cU_isUnit.unit : URing0) = 1
  exact Units.inv_mul _

lemma dU_mul_dUinv : dU * dUinv = 1 := by
  rw [← dU_isUnit.unit_spec]
  change (dU_isUnit.unit : URing0) * ↑(dU_isUnit.unit⁻¹) = 1
  exact Units.mul_inv _

lemma dUinv_mul_dU : dUinv * dU = 1 := by
  rw [← dU_isUnit.unit_spec]
  change ↑(dU_isUnit.unit⁻¹) * (dU_isUnit.unit : URing0) = 1
  exact Units.inv_mul _

lemma cUinv_isUnit : IsUnit cUinv := ⟨cU_isUnit.unit⁻¹, rfl⟩
lemma dUinv_isUnit : IsUnit dUinv := ⟨dU_isUnit.unit⁻¹, rfl⟩

lemma isUnit_one_sub_cU : IsUnit (1 - cU) := by
  have h := isUnit_algebraMap_of_mul_eq_denom (1 - varC)
    (varC * varD * (1 - varD) * (1 - varC * varD) * (varD - varC))
    (by rw [denom0]; ring)
  simpa [cU] using h

lemma isUnit_one_sub_dU : IsUnit (1 - dU) := by
  have h := isUnit_algebraMap_of_mul_eq_denom (1 - varD)
    (varC * varD * (1 - varC) * (1 - varC * varD) * (varD - varC))
    (by rw [denom0]; ring)
  simpa [dU] using h

lemma isUnit_one_sub_cUdU : IsUnit (1 - cU * dU) := by
  have h := isUnit_algebraMap_of_mul_eq_denom (1 - varC * varD)
    (varC * varD * (1 - varC) * (1 - varD) * (varD - varC))
    (by rw [denom0]; ring)
  simpa [cU, dU, map_mul] using h

lemma isUnit_dU_sub_cU : IsUnit (dU - cU) := by
  have h := isUnit_algebraMap_of_mul_eq_denom (varD - varC)
    (varC * varD * (1 - varC) * (1 - varD) * (1 - varC * varD))
    (by rw [denom0]; ring)
  simpa [cU, dU, map_sub] using h

lemma isUnit_cU_dUinv : IsUnit (cU * dUinv) :=
  cU_isUnit.mul dUinv_isUnit

lemma isUnit_one_sub_cU_dUinv : IsUnit (1 - cU * dUinv) := by
  have h : 1 - cU * dUinv = (dU - cU) * dUinv := by
    calc 1 - cU * dUinv = dU * dUinv - cU * dUinv := by rw [dU_mul_dUinv]
      _ = (dU - cU) * dUinv := by ring
  rw [h]
  exact isUnit_dU_sub_cU.mul dUinv_isUnit

lemma evalL0_cU (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc cU = c := by
  unfold cU
  rw [evalL0_varC]

lemma evalL0_dU (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc dU = d := by
  unfold dU
  rw [evalL0_varD]

omit [CharZero F] in
lemma map_ring_inverse_of_isUnit (f : URing0 →+* F) {x : URing0} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  have hmul : f x * f (Ring.inverse x) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]
  calc f (Ring.inverse x) = (f x)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    _ = Ring.inverse (f x) := by rw [Ring.inverse_eq_inv]

omit [CharZero F] in
lemma map_xfunU (f : URing0 →+* F) {w : URing0} (hw : IsUnit (1 - w)) :
    f (xfunU w) = xfunU (f w) := by
  change f (w * Ring.inverse (1 - w) ^ 2) = f w * Ring.inverse (1 - f w) ^ 2
  simp only [map_mul, map_pow]
  rw [map_ring_inverse_of_isUnit f hw, map_sub, map_one]

omit [CharZero F] in
lemma map_yfunU (f : URing0 →+* F) {w : URing0} (hw : IsUnit (1 - w)) :
    f (yfunU w) = yfunU (f w) := by
  change f (w ^ 2 * Ring.inverse (1 - w) ^ 3) = f w ^ 2 * Ring.inverse (1 - f w) ^ 3
  simp only [map_mul, map_pow]
  rw [map_ring_inverse_of_isUnit f hw, map_sub, map_one]

omit [CharZero F] in
lemma map_xCoeffU (f : URing0 →+* F) {u : URing0} (hu : IsUnit u) (n : ℕ) :
    f (xCoeffU u n) = xCoeffU (f u) n := by
  change f (∑ d ∈ n.divisors, (d : URing0) * (u ^ d + (Ring.inverse u) ^ d - 2)) =
    ∑ d ∈ n.divisors, (d : F) * ((f u) ^ d + (Ring.inverse (f u)) ^ d - 2)
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [map_mul, map_pow, map_sub, map_add, map_natCast, map_ofNat]
  rw [map_ring_inverse_of_isUnit f hu]

omit [CharZero F] in
lemma map_yCoeffU (f : URing0 →+* F) {u : URing0} (hu : IsUnit u) (n : ℕ) :
    f (yCoeffU u n) = yCoeffU (f u) n := by
  change f (∑ d ∈ n.divisors,
      (((d.choose 2 : ℕ) : URing0) * (u ^ d - (Ring.inverse u) ^ d)
        - (d : URing0) * (Ring.inverse u) ^ d + (d : URing0))) =
    ∑ d ∈ n.divisors,
      (((d.choose 2 : ℕ) : F) * ((f u) ^ d - (Ring.inverse (f u)) ^ d)
        - (d : F) * (Ring.inverse (f u)) ^ d + (d : F))
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [map_mul, map_pow, map_sub, map_add, map_natCast]
  rw [map_ring_inverse_of_isUnit f hu]

omit [CharZero F] in
lemma map_xSeriesCoeff (f : URing0 →+* F) {u : URing0}
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) (n : ℕ) :
    f (xSeriesCoeff u n) = xSeriesCoeff (f u) n := by
  cases n with
  | zero => simp only [xSeriesCoeff, ↓reduceIte, map_xfunU f hu1]
  | succ n => simp only [xSeriesCoeff, Nat.succ_ne_zero, ↓reduceIte, map_xCoeffU f hu]

omit [CharZero F] in
lemma map_ySeriesCoeff (f : URing0 →+* F) {u : URing0}
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) (n : ℕ) :
    f (ySeriesCoeff u n) = ySeriesCoeff (f u) n := by
  cases n with
  | zero => simp only [ySeriesCoeff, ↓reduceIte, map_yfunU f hu1]
  | succ n => simp only [ySeriesCoeff, Nat.succ_ne_zero, ↓reduceIte, map_yCoeffU f hu]

omit [CharZero F] in
lemma map_XSeries (f : URing0 →+* F) {u : URing0}
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) :
    PowerSeries.map f (XSeries URing0 u) = XSeries F (f u) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [XSeries, PowerSeries.coeff_mk]
  exact map_xSeriesCoeff f hu hu1 n

omit [CharZero F] in
lemma map_YSeries (f : URing0 →+* F) {u : URing0}
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) :
    PowerSeries.map f (YSeries URing0 u) = YSeries F (f u) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [YSeries, PowerSeries.coeff_mk]
  exact map_ySeriesCoeff f hu hu1 n

omit [CharZero F] in
lemma map_a4Series_coeff (f : URing0 →+* F) (n : ℕ) :
    f ((a4Series URing0).coeff n) = (a4Series F).coeff n := by
  change f ((PowerSeries.map (Int.castRingHom URing0) ModularCurve.tateA4).coeff n) =
    (PowerSeries.map (Int.castRingHom F) ModularCurve.tateA4).coeff n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  have h : f.comp (Int.castRingHom URing0) = Int.castRingHom F := RingHom.ext_int _ _
  exact RingHom.congr_fun h _

omit [CharZero F] in
lemma map_a6Series_coeff (f : URing0 →+* F) (n : ℕ) :
    f ((a6Series URing0).coeff n) = (a6Series F).coeff n := by
  change f ((PowerSeries.map (Int.castRingHom URing0) ModularCurve.tateA6).coeff n) =
    (PowerSeries.map (Int.castRingHom F) ModularCurve.tateA6).coeff n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  have h : f.comp (Int.castRingHom URing0) = Int.castRingHom F := RingHom.ext_int _ _
  exact RingHom.congr_fun h _

omit [CharZero F] in
lemma map_a4Series (f : URing0 →+* F) :
    PowerSeries.map f (a4Series URing0) = a4Series F := by
  ext n
  rw [PowerSeries.coeff_map]
  exact map_a4Series_coeff f n

omit [CharZero F] in
lemma map_a6Series (f : URing0 →+* F) :
    PowerSeries.map f (a6Series URing0) = a6Series F := by
  ext n
  rw [PowerSeries.coeff_map]
  exact map_a6Series_coeff f n

end UniversalVariables


section ComplexSeriesAlgebra

open TateCurve

/-- A function of `τ` with a `q`-series presentation and absolutely summable coefficients. -/
abbrev QSeriesGen (c : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ,
    HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ) ∧
      Summable fun n : ℕ => ‖c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖

lemma QSeriesGen.add {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : QSeriesGen c f) (hg : QSeriesGen d g) :
    QSeriesGen (c + d) (f + g) := by
  intro τ
  obtain ⟨hfs, hfa⟩ := hf τ
  obtain ⟨hgs, hga⟩ := hg τ
  refine ⟨?_, ?_⟩
  · simpa [Pi.add_apply, add_mul] using hfs.add hgs
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hfa.add hga)
    rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _

lemma QSeriesGen.sub {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : QSeriesGen c f) (hg : QSeriesGen d g) :
    QSeriesGen (c - d) (f - g) := by
  intro τ
  obtain ⟨hfs, hfa⟩ := hf τ
  obtain ⟨hgs, hga⟩ := hg τ
  refine ⟨?_, ?_⟩
  · simpa [Pi.sub_apply, sub_mul] using hfs.sub hgs
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hfa.add hga)
    rw [Pi.sub_apply, sub_mul]
    exact norm_sub_le _ _

lemma QSeriesGen.const_mul {c : ℕ → ℂ} {f : ℍ → ℂ} (a : ℂ)
    (hf : QSeriesGen c f) : QSeriesGen (fun n => a * c n) (fun τ => a * f τ) := by
  intro τ
  obtain ⟨hfs, hfa⟩ := hf τ
  refine ⟨?_, ?_⟩
  · have h := hfs.mul_left a
    convert h using 1
    funext n
    ring
  · have h : Summable fun n : ℕ => ‖a‖ * ‖c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ :=
      hfa.mul_left ‖a‖
    have h' : Summable fun n : ℕ =>
        ‖a * (c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)‖ := by
      simpa [norm_mul, mul_assoc] using h
    simpa [Pi.mul_apply, mul_assoc] using h' 

lemma QSeriesGen.mul {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : QSeriesGen c f) (hg : QSeriesGen d g) :
    QSeriesGen (TateCurve.cauchyMul c d) (f * g) := by
  intro τ
  obtain ⟨hfs, hfa⟩ := hf τ
  obtain ⟨hgs, hga⟩ := hg τ
  refine ⟨?_, ?_⟩
  · have hsumm : Summable fun n : ℕ => TateCurve.cauchyMul c d n *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
      have h := TateCurve.summable_norm_cauchyMul (q := Function.Periodic.qParam 1 (τ : ℂ))
        hfa hga
      exact h.of_norm
    have heq : (∑' n : ℕ, TateCurve.cauchyMul c d n *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) = f τ * g τ := by
      rw [← hfs.tsum_eq, ← hgs.tsum_eq]
      exact (TateCurve.qSeries_mul (q := Function.Periodic.qParam 1 (τ : ℂ)) hfa hga).symm
    simpa [Pi.mul_apply] using (hsumm.hasSum_iff.mpr heq)
  · exact TateCurve.summable_norm_cauchyMul (q := Function.Periodic.qParam 1 (τ : ℂ))
      hfa hga

lemma QSeriesGen.sq {c : ℕ → ℂ} {f : ℍ → ℂ} (hf : QSeriesGen c f) :
    QSeriesGen (TateCurve.cauchyMul c c) (f * f) :=
  hf.mul hf

/-- An element of `XSeries ℂ u` has an absolutely summable `q`-series presentation. -/
lemma QSeriesGen_XSeries {z : ℂ} (hzim : z.im = 0) (hz : z ∈ Complex.integerComplement) :
    QSeriesGen (xSeriesCoeff (Complex.exp (2 * Real.pi * Complex.I * z))) (xAtFun z) := by
  intro τ
  have h := hasSum_xSeriesCoeff_xAt hzim hz τ
  have hnorm : Summable fun n : ℕ =>
      ‖xSeriesCoeff (Complex.exp (2 * Real.pi * Complex.I * z)) n *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ := by
    exact summable_norm_iff.mpr (by simpa [mul_comm] using h.summable)
  exact ⟨h, hnorm⟩

lemma QSeriesGen_a4 :
    QSeriesGen (fun n => (a4Series ℂ).coeff n) a4an := by
  intro τ
  have h := hasSum_a4an τ
  have hnorm : Summable fun n : ℕ =>
      ‖(a4Series ℂ).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ :=
    summable_norm_iff.mpr h.summable
  exact ⟨h, hnorm⟩

lemma QSeriesGen_a6 :
    QSeriesGen (fun n => (a6Series ℂ).coeff n) a6an := by
  intro τ
  have h := hasSum_a6an τ
  have hnorm : Summable fun n : ℕ =>
      ‖(a6Series ℂ).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ :=
    summable_norm_iff.mpr h.summable
  exact ⟨h, hnorm⟩


lemma cauchyMul_coeff_mul (p q : PowerSeries ℂ) (n : ℕ) :
    TateCurve.cauchyMul (fun k => p.coeff k) (fun k => q.coeff k) n = (p * q).coeff n := by
  rw [PowerSeries.coeff_mul]
  simp [TateCurve.cauchyMul]

/-- A power series presentation of a function of `τ`, indexed by a `PowerSeries ℂ`. -/
abbrev QPower (p : PowerSeries ℂ) (f : ℍ → ℂ) : Prop :=
  QSeriesGen (fun n => p.coeff n) f

lemma QPower.add {p q : PowerSeries ℂ} {f g : ℍ → ℂ}
    (hf : QPower p f) (hg : QPower q g) : QPower (p + q) (f + g) := by
  change QSeriesGen (fun n => (p + q).coeff n) (f + g)
  rw [show (fun n => (p + q).coeff n) = (fun n => p.coeff n + q.coeff n) by
    ext n; simp]
  have h := QSeriesGen.add hf hg
  have hfun : ((fun n => p.coeff n) + (fun n => q.coeff n)) =
      (fun n => p.coeff n + q.coeff n) := by
    funext n; rfl
  rwa [hfun] at h

lemma QPower.sub {p q : PowerSeries ℂ} {f g : ℍ → ℂ}
    (hf : QPower p f) (hg : QPower q g) : QPower (p - q) (f - g) := by
  change QSeriesGen (fun n => (p - q).coeff n) (f - g)
  rw [show (fun n => (p - q).coeff n) = (fun n => p.coeff n - q.coeff n) by
    ext n; simp]
  have h := QSeriesGen.sub hf hg
  have hfun : ((fun n => p.coeff n) - (fun n => q.coeff n)) =
      (fun n => p.coeff n - q.coeff n) := by
    funext n; rfl
  rwa [hfun] at h

lemma QPower.const_mul {p : PowerSeries ℂ} {f : ℍ → ℂ} (a : ℂ)
    (hf : QPower p f) : QPower (PowerSeries.C a * p) (fun τ => a * f τ) := by
  have h := QSeriesGen.const_mul a hf
  have hcoeff : (fun n => (PowerSeries.C a * p).coeff n) = (fun n => a * p.coeff n) := by
    ext n; simp
  simpa [QPower, hcoeff] using h

lemma QPower.mul {p q : PowerSeries ℂ} {f g : ℍ → ℂ}
    (hf : QPower p f) (hg : QPower q g) : QPower (p * q) (f * g) := by
  have h := QSeriesGen.mul hf hg
  have hcoeff : (fun n => (p * q).coeff n) =
      TateCurve.cauchyMul (fun n => p.coeff n) (fun n => q.coeff n) := by
    ext n; rw [cauchyMul_coeff_mul]
  simpa [QPower, hcoeff] using h


lemma exp_two_pi_I_mul_real_div {θ : ℝ} :
    Complex.exp (2 * Real.pi * Complex.I * ((θ : ℂ) / (2 * Real.pi))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma exists_param_of_arc1 {c : ℂ} (hc : c ∈ arc1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      c = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
  obtain ⟨θ, hθ0, hθ1, rfl⟩ := hc
  refine ⟨θ / (2 * Real.pi), ?_, ?_, ?_⟩
  · positivity
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  · rw [← exp_two_pi_I_mul_real_div]
    congr 1
    push_cast
    ring

lemma exists_param_of_arc2 {d : ℂ} (hd : d ∈ arc2) :
    ∃ r : ℝ, 1 / 2 < r ∧ r < 3 / 4 ∧
      d = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
  obtain ⟨φ, hφ0, hφ1, rfl⟩ := hd
  refine ⟨φ / (2 * Real.pi), ?_, ?_, ?_⟩
  · rw [one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  · rw [← exp_two_pi_I_mul_real_div]
    congr 1
    push_cast
    ring

lemma realCast_mem_integerComplement {r : ℝ} (hr0 : -1 < r) (hr1 : r < 1) (hrne : r ≠ 0) :
    (r : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have hn' : (n : ℝ) = r := by
    have hre := congrArg Complex.re hn
    simpa using hre
  have hlt1 : (n : ℝ) < 1 := by rw [hn']; exact hr1
  have hgt1 : (-1 : ℝ) < n := by rw [hn']; exact hr0
  have hn_int : n < 1 := by exact_mod_cast hlt1
  have hn_int2 : -1 < n := by exact_mod_cast hgt1
  have hn0 : n = 0 := by omega
  apply hrne
  rw [← hn', hn0]
  simp

lemma real_not_mem_lattice (τ : ℍ) {r : ℝ}
    (hr : ∀ n : ℤ, (n : ℝ) ≠ r) : (r : ℂ) ∉ (periodPairOfTau τ).lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  have hmn' : (m : ℂ) * (τ : ℂ) + (n : ℂ) = (r : ℂ) := by
    simpa [periodPairOfTau] using hmn
  have him : (m : ℝ) * (τ : ℂ).im = 0 := by
    have h0 : ((m : ℂ) * (τ : ℂ) + (n : ℂ)).im = 0 := by rw [hmn']; simp
    simpa using h0
  have hτim : (τ : ℂ).im ≠ 0 := by
    simpa using τ.im_pos.ne'
  have hm : m = 0 := by
    exact_mod_cast (mul_eq_zero.mp him).resolve_right hτim
  subst hm
  simp only [Int.cast_zero, zero_mul, zero_add] at hmn'
  exact hr n (by
    have hre := congrArg Complex.re hmn'
    simpa [eq_comm] using hre)


lemma not_intCast_of_bounds {r : ℝ} (h0 : -1 < r) (h1 : r < 1) (hr : r ≠ 0) :
    ∀ n : ℤ, (n : ℝ) ≠ r := by
  have hc := realCast_mem_integerComplement h0 h1 hr
  rw [Complex.mem_integerComplement_iff] at hc
  intro n hn
  apply hc
  exact ⟨n, by exact_mod_cast hn⟩

lemma QPower_XSeries {z : ℂ} (hzim : z.im = 0) (hz : z ∈ Complex.integerComplement) :
    QPower (XSeries ℂ (Complex.exp (2 * Real.pi * Complex.I * z))) (xAtFun z) := by
  have h := QSeriesGen_XSeries hzim hz
  change QSeriesGen (fun n => (XSeries ℂ (Complex.exp (2 * Real.pi * Complex.I * z))).coeff n)
    (xAtFun z)
  simpa [XSeries] using h

lemma QPower_a4 : QPower (a4Series ℂ) a4an := by
  change QSeriesGen (fun n => (a4Series ℂ).coeff n) a4an
  exact QSeriesGen_a4

lemma QPower_a6 : QPower (a6Series ℂ) a6an := by
  change QSeriesGen (fun n => (a6Series ℂ).coeff n) a6an
  exact QSeriesGen_a6

lemma QPower.eq_of_same {p q : PowerSeries ℂ} {f : ℍ → ℂ}
    (hp : QPower p f) (hq : QPower q f) : p = q := by
  ext n
  have hcoeff := ModularCurve.qParam_coeff_unique 1 one_pos f
    (fun k => p.coeff k) (fun k => q.coeff k)
    (fun τ => (hp τ).1) (fun τ => (hq τ).1)
  have hval := congrFun hcoeff n
  simpa using hval

lemma complex_sum_QPower {c d : ℂ} (hc : c ∈ arc1) (hd : d ∈ arc2) :
    let pLeft : PowerSeries ℂ :=
      ((XSeries ℂ (c * d) + XSeries ℂ (c * d⁻¹)) *
        (XSeries ℂ c - XSeries ℂ d)) * (XSeries ℂ c - XSeries ℂ d)
    let pRight : PowerSeries ℂ :=
      (PowerSeries.C 2 * (XSeries ℂ c * XSeries ℂ d)) * (XSeries ℂ c + XSeries ℂ d) +
        XSeries ℂ c * XSeries ℂ d +
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c + XSeries ℂ d) +
        PowerSeries.C 4 * a6Series ℂ
    pLeft = pRight := by
  intro pLeft pRight
  obtain ⟨r, hr0, hr1, hcr⟩ := exists_param_of_arc1 hc
  obtain ⟨s, hs0, hs1, hds⟩ := exists_param_of_arc2 hd
  set z : ℂ := (r : ℂ)
  set w : ℂ := (s : ℂ)
  have hz_im : z.im = 0 := by simp [z]
  have hw_im : w.im = 0 := by simp [w]
  have hz_mem : z ∈ Complex.integerComplement :=
    realCast_mem_integerComplement (by linarith) (by linarith) hr0.ne'
  have hw_mem : w ∈ Complex.integerComplement :=
    realCast_mem_integerComplement (by linarith) (by linarith) (by linarith)
  have hzw_eq : z + w = ((r + s : ℝ) : ℂ) := by
    simp [z, w]
  have hzmw_eq : z - w = ((r - s : ℝ) : ℂ) := by
    simp [z, w]
  have hzw_im : (z + w).im = 0 := by rw [hzw_eq]; simp
  have hzmw_im : (z - w).im = 0 := by rw [hzmw_eq]; simp
  have hzw_mem : z + w ∈ Complex.integerComplement := by
    rw [hzw_eq]
    exact realCast_mem_integerComplement (by linarith) (by linarith) (by linarith)
  have hzmw_mem : z - w ∈ Complex.integerComplement := by
    rw [hzmw_eq]
    exact realCast_mem_integerComplement (by linarith) (by linarith) (by nlinarith)
  have he_eq : Complex.exp (2 * Real.pi * Complex.I * z) = c := hcr.symm
  have he2_eq : Complex.exp (2 * Real.pi * Complex.I * w) = d := hds.symm
  have huw_eq : Complex.exp (2 * Real.pi * Complex.I * (z + w)) = c * d := by
    rw [mul_add, Complex.exp_add, he_eq, he2_eq]
  have hzmw_exp : Complex.exp (2 * Real.pi * Complex.I * (z - w)) = c * d⁻¹ := by
    rw [mul_sub, Complex.exp_sub, he_eq, he2_eq, div_eq_mul_inv]
  have hXc : QPower (XSeries ℂ c) (xAtFun z) := by
    rw [← he_eq]; exact QPower_XSeries hz_im hz_mem
  have hXd : QPower (XSeries ℂ d) (xAtFun w) := by
    rw [← he2_eq]; exact QPower_XSeries hw_im hw_mem
  have hXzw : QPower (XSeries ℂ (c * d)) (xAtFun (z + w)) := by
    rw [← huw_eq]; exact QPower_XSeries hzw_im hzw_mem
  have hXzmw : QPower (XSeries ℂ (c * d⁻¹)) (xAtFun (z - w)) := by
    rw [← hzmw_exp]; exact QPower_XSeries hzmw_im hzmw_mem
  have hA4 : QPower (a4Series ℂ) a4an := QPower_a4
  have hA6 : QPower (a6Series ℂ) a6an := QPower_a6
  let LeftFun : ℍ → ℂ :=
    ((xAtFun (z + w) + xAtFun (z - w)) * (xAtFun z - xAtFun w)) *
      (xAtFun z - xAtFun w)
  let RightFun : ℍ → ℂ :=
    (fun τ => 2 * xAtFun z τ * xAtFun w τ * (xAtFun z τ + xAtFun w τ)) +
      xAtFun z * xAtFun w +
      (fun τ => 2 * a4an τ * (xAtFun z τ + xAtFun w τ)) +
      fun τ => 4 * a6an τ
  have hLeft : QPower pLeft LeftFun := by
    change QPower (((XSeries ℂ (c * d) + XSeries ℂ (c * d⁻¹)) *
        (XSeries ℂ c - XSeries ℂ d)) * (XSeries ℂ c - XSeries ℂ d))
      ((((xAtFun (z + w) + xAtFun (z - w)) * (xAtFun z - xAtFun w)) *
        (xAtFun z - xAtFun w)))
    exact QPower.mul (QPower.mul (QPower.add hXzw hXzmw) (QPower.sub hXc hXd))
      (QPower.sub hXc hXd)
  have hterm1 : QPower ((PowerSeries.C 2 * (XSeries ℂ c * XSeries ℂ d)) *
      (XSeries ℂ c + XSeries ℂ d))
      (fun τ => 2 * xAtFun z τ * xAtFun w τ * (xAtFun z τ + xAtFun w τ)) := by
    have h := QPower.mul (QPower.const_mul 2 (QPower.mul hXc hXd)) (QPower.add hXc hXd)
    have hfun_eq : ((fun τ => 2 * (xAtFun z * xAtFun w) τ) * (xAtFun z + xAtFun w)) =
        (fun τ => 2 * xAtFun z τ * xAtFun w τ * (xAtFun z τ + xAtFun w τ)) := by
      funext τ
      simp only [Pi.mul_apply, Pi.add_apply]
      ring
    rwa [hfun_eq] at h
  have hterm2 : QPower (XSeries ℂ c * XSeries ℂ d) (xAtFun z * xAtFun w) :=
    QPower.mul hXc hXd
  have hterm3 : QPower ((PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c + XSeries ℂ d))
      (fun τ => 2 * a4an τ * (xAtFun z τ + xAtFun w τ)) := by
    have h := QPower.mul (QPower.const_mul 2 hA4) (QPower.add hXc hXd)
    have hfun_eq : ((fun τ => 2 * a4an τ) * (xAtFun z + xAtFun w)) =
        (fun τ => 2 * a4an τ * (xAtFun z τ + xAtFun w τ)) := by
      funext τ
      simp only [Pi.mul_apply, Pi.add_apply]
    rwa [hfun_eq] at h
  have hterm4 : QPower (PowerSeries.C 4 * a6Series ℂ) (fun τ => 4 * a6an τ) :=
    QPower.const_mul 4 hA6
  have hRight : QPower pRight RightFun := by
    change QPower (((PowerSeries.C 2 * (XSeries ℂ c * XSeries ℂ d)) *
        (XSeries ℂ c + XSeries ℂ d) + XSeries ℂ c * XSeries ℂ d) +
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c + XSeries ℂ d) +
        PowerSeries.C 4 * a6Series ℂ)
      ((fun τ => 2 * xAtFun z τ * xAtFun w τ * (xAtFun z τ + xAtFun w τ)) +
        xAtFun z * xAtFun w +
        (fun τ => 2 * a4an τ * (xAtFun z τ + xAtFun w τ)) +
        fun τ => 4 * a6an τ)
    exact QPower.add (QPower.add (QPower.add hterm1 hterm2) hterm3) hterm4
  have hfun : LeftFun = RightFun := by
    funext τ
    have hz_lat : z ∉ (periodPairOfTau τ).lattice :=
      real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) hr0.ne' n hn)
    have hw_lat : w ∉ (periodPairOfTau τ).lattice :=
      real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by linarith) n hn)
    have hzw_lat : z + w ∉ (periodPairOfTau τ).lattice := by
      rw [hzw_eq]
      exact real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by linarith) n hn)
    have hzmw_lat : z - w ∉ (periodPairOfTau τ).lattice := by
      rw [hzmw_eq]
      exact real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by nlinarith) n hn)
    have hne : (periodPairOfTau τ).weierstrassP z ≠ (periodPairOfTau τ).weierstrassP w := by
      intro hP
      rcases PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq
        (periodPairOfTau τ) hz_lat hw_lat hP with h | h
      · exact hzmw_lat h
      · exact hzw_lat h
    have h := analytic_x_sum τ hz_lat hw_lat hzw_lat hzmw_lat hne
    simpa [LeftFun, RightFun, xAtFun, pow_two, Pi.mul_apply, Pi.add_apply, mul_assoc] using h
  have hLeft' : QPower pLeft RightFun := by
    change QPower pLeft LeftFun at hLeft
    rwa [hfun] at hLeft
  exact QPower.eq_of_same hLeft' hRight

lemma complex_prod_QPower {c d : ℂ} (hc : c ∈ arc1) (hd : d ∈ arc2) :
    let pLeft : PowerSeries ℂ :=
      ((XSeries ℂ (c * d) * XSeries ℂ (c * d⁻¹)) *
        (XSeries ℂ c - XSeries ℂ d)) * (XSeries ℂ c - XSeries ℂ d)
    let pRight : PowerSeries ℂ :=
      (((XSeries ℂ c * XSeries ℂ d) * (XSeries ℂ c * XSeries ℂ d) -
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ d)) -
        (PowerSeries.C 4 * a6Series ℂ) * (XSeries ℂ c + XSeries ℂ d)) -
        a6Series ℂ + a4Series ℂ * a4Series ℂ
    pLeft = pRight := by
  intro pLeft pRight
  obtain ⟨r, hr0, hr1, hcr⟩ := exists_param_of_arc1 hc
  obtain ⟨s, hs0, hs1, hds⟩ := exists_param_of_arc2 hd
  set z : ℂ := (r : ℂ)
  set w : ℂ := (s : ℂ)
  have hz_im : z.im = 0 := by simp [z]
  have hw_im : w.im = 0 := by simp [w]
  have hz_mem : z ∈ Complex.integerComplement :=
    realCast_mem_integerComplement (by linarith) (by linarith) hr0.ne'
  have hw_mem : w ∈ Complex.integerComplement :=
    realCast_mem_integerComplement (by linarith) (by linarith) (by linarith)
  have hzw_eq : z + w = ((r + s : ℝ) : ℂ) := by simp [z, w]
  have hzmw_eq : z - w = ((r - s : ℝ) : ℂ) := by simp [z, w]
  have hzw_im : (z + w).im = 0 := by rw [hzw_eq]; simp
  have hzmw_im : (z - w).im = 0 := by rw [hzmw_eq]; simp
  have hzw_mem : z + w ∈ Complex.integerComplement := by
    rw [hzw_eq]
    exact realCast_mem_integerComplement (by linarith) (by linarith) (by linarith)
  have hzmw_mem : z - w ∈ Complex.integerComplement := by
    rw [hzmw_eq]
    exact realCast_mem_integerComplement (by linarith) (by linarith) (by nlinarith)
  have he_eq : Complex.exp (2 * Real.pi * Complex.I * z) = c := hcr.symm
  have he2_eq : Complex.exp (2 * Real.pi * Complex.I * w) = d := hds.symm
  have huw_eq : Complex.exp (2 * Real.pi * Complex.I * (z + w)) = c * d := by
    rw [mul_add, Complex.exp_add, he_eq, he2_eq]
  have hzmw_exp : Complex.exp (2 * Real.pi * Complex.I * (z - w)) = c * d⁻¹ := by
    rw [mul_sub, Complex.exp_sub, he_eq, he2_eq, div_eq_mul_inv]
  have hXc : QPower (XSeries ℂ c) (xAtFun z) := by
    rw [← he_eq]; exact QPower_XSeries hz_im hz_mem
  have hXd : QPower (XSeries ℂ d) (xAtFun w) := by
    rw [← he2_eq]; exact QPower_XSeries hw_im hw_mem
  have hXzw : QPower (XSeries ℂ (c * d)) (xAtFun (z + w)) := by
    rw [← huw_eq]; exact QPower_XSeries hzw_im hzw_mem
  have hXzmw : QPower (XSeries ℂ (c * d⁻¹)) (xAtFun (z - w)) := by
    rw [← hzmw_exp]; exact QPower_XSeries hzmw_im hzmw_mem
  have hA4 : QPower (a4Series ℂ) a4an := QPower_a4
  have hA6 : QPower (a6Series ℂ) a6an := QPower_a6
  let LeftFun : ℍ → ℂ :=
    ((xAtFun (z + w) * xAtFun (z - w)) * (xAtFun z - xAtFun w)) *
      (xAtFun z - xAtFun w)
  let RightFun : ℍ → ℂ :=
    ((((xAtFun z * xAtFun w) * (xAtFun z * xAtFun w) -
        (fun τ => 2 * a4an τ) * (xAtFun z * xAtFun w)) -
        (fun τ => 4 * a6an τ) * (xAtFun z + xAtFun w)) -
        a6an) + a4an * a4an
  have hdiff : QPower (XSeries ℂ c - XSeries ℂ d) (xAtFun z - xAtFun w) :=
    QPower.sub hXc hXd
  have hLeft : QPower pLeft LeftFun := by
    change QPower (((XSeries ℂ (c * d) * XSeries ℂ (c * d⁻¹)) *
        (XSeries ℂ c - XSeries ℂ d)) * (XSeries ℂ c - XSeries ℂ d))
      (((xAtFun (z + w) * xAtFun (z - w)) * (xAtFun z - xAtFun w)) *
        (xAtFun z - xAtFun w))
    exact QPower.mul (QPower.mul (QPower.mul hXzw hXzmw) hdiff) hdiff
  have htermA : QPower ((XSeries ℂ c * XSeries ℂ d) * (XSeries ℂ c * XSeries ℂ d))
      ((xAtFun z * xAtFun w) * (xAtFun z * xAtFun w)) :=
    QPower.mul (QPower.mul hXc hXd) (QPower.mul hXc hXd)
  have htermB : QPower ((PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ d))
      ((fun τ => 2 * a4an τ) * (xAtFun z * xAtFun w)) :=
    QPower.mul (QPower.const_mul 2 hA4) (QPower.mul hXc hXd)
  have htermC : QPower ((PowerSeries.C 4 * a6Series ℂ) * (XSeries ℂ c + XSeries ℂ d))
      ((fun τ => 4 * a6an τ) * (xAtFun z + xAtFun w)) :=
    QPower.mul (QPower.const_mul 4 hA6) (QPower.add hXc hXd)
  have htermD : QPower (a4Series ℂ * a4Series ℂ) (a4an * a4an) :=
    QPower.mul hA4 hA4
  have hRight : QPower pRight RightFun := by
    change QPower ((((XSeries ℂ c * XSeries ℂ d) * (XSeries ℂ c * XSeries ℂ d) -
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ d)) -
        (PowerSeries.C 4 * a6Series ℂ) * (XSeries ℂ c + XSeries ℂ d)) -
        a6Series ℂ + a4Series ℂ * a4Series ℂ)
      ((((xAtFun z * xAtFun w) * (xAtFun z * xAtFun w) -
        (fun τ => 2 * a4an τ) * (xAtFun z * xAtFun w)) -
        (fun τ => 4 * a6an τ) * (xAtFun z + xAtFun w)) -
        a6an + a4an * a4an)
    exact QPower.add (QPower.sub (QPower.sub (QPower.sub htermA htermB) htermC)
      hA6) htermD
  have hfun : LeftFun = RightFun := by
    funext τ
    have hz_lat : z ∉ (periodPairOfTau τ).lattice :=
      real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) hr0.ne' n hn)
    have hw_lat : w ∉ (periodPairOfTau τ).lattice :=
      real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by linarith) n hn)
    have hzw_lat : z + w ∉ (periodPairOfTau τ).lattice := by
      rw [hzw_eq]
      exact real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by linarith) n hn)
    have hzmw_lat : z - w ∉ (periodPairOfTau τ).lattice := by
      rw [hzmw_eq]
      exact real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by nlinarith) n hn)
    have hne : (periodPairOfTau τ).weierstrassP z ≠ (periodPairOfTau τ).weierstrassP w := by
      intro hP
      rcases PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq
        (periodPairOfTau τ) hz_lat hw_lat hP with h | h
      · exact hzmw_lat h
      · exact hzw_lat h
    have h := analytic_x_prod τ hz_lat hw_lat hzw_lat hzmw_lat hne
    simpa [LeftFun, RightFun, xAtFun, pow_two, Pi.mul_apply, Pi.add_apply,
      Pi.sub_apply, mul_assoc] using h
  have hLeft' : QPower pLeft RightFun := by
    change QPower pLeft LeftFun at hLeft
    rwa [hfun] at hLeft
  exact QPower.eq_of_same hLeft' hRight

section UniversalSumProd

open ModularCurve.TateXBridge

/-- Evaluation of the intrinsic universal ring at a pair from the two arcs. -/
noncomputable def evalArc0 (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) : URing0 →+* ℂ := by
  have h := arc_denom_conditions hc hd
  exact evalL0 ℂ c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1

lemma arc_denom0_conditions {c d : ℂ} (hc : c ∈ arc1) (hd : d ∈ arc2) :
    c ≠ 0 ∧ d ≠ 0 ∧ c ≠ 1 ∧ d ≠ 1 ∧ c * d ≠ 1 ∧ d - c ≠ 0 := by
  have h := arc_denom_conditions hc hd
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

@[simp] lemma evalArc0_cU (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    evalArc0 c d hc hd cU = c := by
  have h := arc_denom0_conditions hc hd
  unfold evalArc0 cU
  exact evalL0_cU ℂ c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

@[simp] lemma evalArc0_dU (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    evalArc0 c d hc hd dU = d := by
  have h := arc_denom0_conditions hc hd
  unfold evalArc0 dU
  exact evalL0_dU ℂ c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

lemma evalArc0_dUinv (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    evalArc0 c d hc hd dUinv = d⁻¹ := by
  have hmul := congrArg (evalArc0 c d hc hd) dU_mul_dUinv
  rw [map_mul, map_one, evalArc0_dU] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

lemma evalArc0_cUinv (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    evalArc0 c d hc hd cUinv = c⁻¹ := by
  have hmul := congrArg (evalArc0 c d hc hd) cU_mul_cUinv
  rw [map_mul, map_one, evalArc0_cU] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

lemma map_XSeries_evalArc0_cU (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) (XSeries URing0 cU) = XSeries ℂ c := by
  have h := map_XSeries (f := evalArc0 c d hc hd) (u := cU) cU_isUnit isUnit_one_sub_cU
  simpa using h

lemma map_XSeries_evalArc0_dU (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) (XSeries URing0 dU) = XSeries ℂ d := by
  have h := map_XSeries (f := evalArc0 c d hc hd) (u := dU) dU_isUnit isUnit_one_sub_dU
  simpa using h

lemma map_XSeries_evalArc0_cUdU (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) (XSeries URing0 (cU * dU)) =
      XSeries ℂ (c * d) := by
  have h := map_XSeries (f := evalArc0 c d hc hd) (u := cU * dU)
    (cU_isUnit.mul dU_isUnit) isUnit_one_sub_cUdU
  simpa [map_mul] using h

lemma map_XSeries_evalArc0_cUdUinv (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) (XSeries URing0 (cU * dUinv)) =
      XSeries ℂ (c * d⁻¹) := by
  have h := map_XSeries (f := evalArc0 c d hc hd) (u := cU * dUinv)
    isUnit_cU_dUinv isUnit_one_sub_cU_dUinv
  simpa [map_mul, evalArc0_dUinv] using h

noncomputable def USumLeft : PowerSeries URing0 :=
  ((XSeries URing0 (cU * dU) + XSeries URing0 (cU * dUinv)) *
    (XSeries URing0 cU - XSeries URing0 dU)) *
    (XSeries URing0 cU - XSeries URing0 dU)

noncomputable def USumRight : PowerSeries URing0 :=
  (PowerSeries.C 2 * (XSeries URing0 cU * XSeries URing0 dU)) *
      (XSeries URing0 cU + XSeries URing0 dU) +
    XSeries URing0 cU * XSeries URing0 dU +
    (PowerSeries.C 2 * a4Series URing0) * (XSeries URing0 cU + XSeries URing0 dU) +
    PowerSeries.C 4 * a6Series URing0

lemma map_USumLeft (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) USumLeft =
      ((XSeries ℂ (c * d) + XSeries ℂ (c * d⁻¹)) *
        (XSeries ℂ c - XSeries ℂ d)) * (XSeries ℂ c - XSeries ℂ d) := by
  simp only [USumLeft, map_add, map_mul, map_sub, map_XSeries_evalArc0_cUdU,
    map_XSeries_evalArc0_cUdUinv, map_XSeries_evalArc0_cU, map_XSeries_evalArc0_dU]

lemma map_USumRight (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) USumRight =
      (PowerSeries.C 2 * (XSeries ℂ c * XSeries ℂ d)) *
          (XSeries ℂ c + XSeries ℂ d) +
        XSeries ℂ c * XSeries ℂ d +
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c + XSeries ℂ d) +
        PowerSeries.C 4 * a6Series ℂ := by
  simp only [USumRight, map_add, map_mul, map_XSeries_evalArc0_cU,
    map_XSeries_evalArc0_dU, map_a4Series, map_a6Series]
  simp [map_ofNat]


lemma arc1_ne_one {c : ℂ} (hc : c ∈ arc1) : c ≠ 1 := by
  obtain ⟨θ, h0, h1, rfl⟩ := hc
  exact exp_mul_I_ne_one_of_bounds (k := 0)
    (by simp only [Int.cast_zero, zero_mul]; linarith)
    (by simp only [Int.cast_zero, zero_add, one_mul]; nlinarith [Real.pi_pos])

lemma arc2_ne_one {c : ℂ} (hc : c ∈ arc2) : c ≠ 1 := by
  obtain ⟨θ, h0, h1, rfl⟩ := hc
  refine exp_mul_I_ne_one_of_bounds (k := 0) ?_ ?_
  · simp only [Int.cast_zero, zero_mul]; linarith [Real.pi_pos]
  · simp only [Int.cast_zero, zero_add, one_mul]
    nlinarith [Real.pi_pos]

lemma USumLeft_eq_USumRight : USumLeft = USumRight := by
  ext n
  rw [← sub_eq_zero, ← map_sub]
  apply URing0_eq_zero_of_eval_eq_zero (F := ℂ)
    (S1 := arc1) (S2 := arc2) arc1_infinite arc2_infinite
    (fun x hx => arc1_ne_zero hx) (fun x hx => arc2_ne_zero hx)
    (fun x hx => arc1_ne_one hx) (fun x hx => arc2_ne_one hx)
    (fun x hx y hy => (arc_denom0_conditions hx hy).2.2.2.2.1)
    (fun x hx y hy => (arc_denom0_conditions hx hy).2.2.2.2.2)
  intro c hc d hd
  have hmap : PowerSeries.map (evalArc0 c d hc hd) (USumLeft - USumRight) = 0 := by
    rw [map_sub, map_USumLeft, map_USumRight]
    have hceq := complex_sum_QPower hc hd
    simpa using sub_eq_zero.mpr hceq
  have hcoef := congrArg (fun p : PowerSeries ℂ => p.coeff n) hmap
  rw [PowerSeries.coeff_map] at hcoef
  simpa [evalArc0] using hcoef


noncomputable def UProdLeft : PowerSeries URing0 :=
  ((XSeries URing0 (cU * dU) * XSeries URing0 (cU * dUinv)) *
    (XSeries URing0 cU - XSeries URing0 dU)) *
    (XSeries URing0 cU - XSeries URing0 dU)

noncomputable def UProdRight : PowerSeries URing0 :=
  ((((XSeries URing0 cU * XSeries URing0 dU) * (XSeries URing0 cU * XSeries URing0 dU) -
      (PowerSeries.C 2 * a4Series URing0) * (XSeries URing0 cU * XSeries URing0 dU)) -
      (PowerSeries.C 4 * a6Series URing0) * (XSeries URing0 cU + XSeries URing0 dU)) -
      a6Series URing0) + a4Series URing0 * a4Series URing0

lemma map_UProdLeft (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) UProdLeft =
      ((XSeries ℂ (c * d) * XSeries ℂ (c * d⁻¹)) *
        (XSeries ℂ c - XSeries ℂ d)) * (XSeries ℂ c - XSeries ℂ d) := by
  simp only [UProdLeft, map_mul, map_sub, map_XSeries_evalArc0_cUdU,
    map_XSeries_evalArc0_cUdUinv, map_XSeries_evalArc0_cU, map_XSeries_evalArc0_dU]

lemma map_UProdRight (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArc0 c d hc hd) UProdRight =
      ((((XSeries ℂ c * XSeries ℂ d) * (XSeries ℂ c * XSeries ℂ d) -
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ d)) -
        (PowerSeries.C 4 * a6Series ℂ) * (XSeries ℂ c + XSeries ℂ d)) -
        a6Series ℂ) + a4Series ℂ * a4Series ℂ := by
  simp only [UProdRight, map_add, map_mul, map_sub, map_XSeries_evalArc0_cU,
    map_XSeries_evalArc0_dU, map_a4Series, map_a6Series]
  simp [map_ofNat]

lemma UProdLeft_eq_UProdRight : UProdLeft = UProdRight := by
  ext n
  rw [← sub_eq_zero, ← map_sub]
  apply URing0_eq_zero_of_eval_eq_zero (F := ℂ)
    (S1 := arc1) (S2 := arc2) arc1_infinite arc2_infinite
    (fun x hx => arc1_ne_zero hx) (fun x hx => arc2_ne_zero hx)
    (fun x hx => arc1_ne_one hx) (fun x hx => arc2_ne_one hx)
    (fun x hx y hy => (arc_denom0_conditions hx hy).2.2.2.2.1)
    (fun x hx y hy => (arc_denom0_conditions hx hy).2.2.2.2.2)
  intro c hc d hd
  have hmap : PowerSeries.map (evalArc0 c d hc hd) (UProdLeft - UProdRight) = 0 := by
    rw [map_sub, map_UProdLeft, map_UProdRight]
    have hceq := complex_prod_QPower hc hd
    simpa using sub_eq_zero.mpr hceq
  have hcoef := congrArg (fun p : PowerSeries ℂ => p.coeff n) hmap
  rw [PowerSeries.coeff_map] at hcoef
  simpa [evalArc0] using hcoef


section CurveEquation

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma xSeriesCoeff_eq_xCoeffFull (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (n : ℕ) :
    xSeriesCoeff c n = TateCurve.xCoeffFull c n := by
  cases n with
  | zero =>
      simp only [xSeriesCoeff, ↓reduceIte, TateCurve.xCoeffFull_zero]
      unfold xfunU TateCurve.xfun
      rw [Ring.inverse_eq_inv']
      have h1 : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      field_simp [h1]
  | succ n =>
      simp only [xSeriesCoeff, Nat.succ_ne_zero, ↓reduceIte, TateCurve.xCoeffFull_succ]
      unfold xCoeffU TateCurve.xCoeff
      refine Finset.sum_congr rfl fun d hd => ?_
      unfold TateCurve.xDivTerm
      rw [Ring.inverse_eq_inv']

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma ySeriesCoeff_eq_yCoeffFull (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (n : ℕ) :
    ySeriesCoeff c n = TateCurve.yCoeffFull c n := by
  cases n with
  | zero =>
      simp only [ySeriesCoeff, ↓reduceIte, TateCurve.yCoeffFull_zero]
      unfold yfunU TateCurve.yfun
      rw [Ring.inverse_eq_inv']
      have h1 : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      field_simp [h1]
  | succ n =>
      simp only [ySeriesCoeff, Nat.succ_ne_zero, ↓reduceIte, TateCurve.yCoeffFull_succ]
      unfold yCoeffU TateCurve.yCoeff
      refine Finset.sum_congr rfl fun d hd => ?_
      unfold TateCurve.yDivTerm
      rw [Ring.inverse_eq_inv']

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma a4Series_coeff_eq_a4Coeff (n : ℕ) :
    (a4Series K).coeff n = TateCurve.a₄Coeff (K := K) n := by
  cases n with
  | zero =>
      simp only [a4Series, PowerSeries.coeff_map, ModularCurve.coeff_zero_tateA4,
        map_zero, TateCurve.a₄Coeff_zero]
  | succ n =>
      rw [a4Series, PowerSeries.coeff_map, ModularCurve.coeff_tateA4,
        TateCurve.a₄Coeff_succ]
      simp only [map_neg, map_sum, map_mul, map_pow, map_natCast, map_ofNat]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      push_cast
      ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma intCast_tateB_eq_b (d : ℕ) :
    ((ModularCurve.tateB d : ℤ) : K) = ((TateCurve.b d : ℕ) : K) := by
  have h1 : (12 : ℤ) * ModularCurve.tateB d = 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 :=
    ModularCurve.twelve_mul_tateB d
  have h2 : (12 : ℤ) * (TateCurve.b d : ℤ) = 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
    rw [mul_comm]
    exact_mod_cast TateCurve.b_mul_twelve d
  have h12 : (12 : ℤ) ≠ 0 := by norm_num
  have heq : ModularCurve.tateB d = (TateCurve.b d : ℤ) :=
    mul_left_cancel₀ h12 (h1.trans h2.symm)
  rw [heq]
  simp

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma a6Series_coeff_eq_a6Coeff (n : ℕ) :
    (a6Series K).coeff n = TateCurve.a₆Coeff (K := K) n := by
  cases n with
  | zero =>
      simp only [a6Series, PowerSeries.coeff_map, ModularCurve.coeff_zero_tateA6,
        map_zero, TateCurve.a₆Coeff_zero]
  | succ n =>
      rw [a6Series, PowerSeries.coeff_map, ModularCurve.coeff_tateA6,
        TateCurve.a₆Coeff_succ]
      simp only [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      exact intCast_tateB_eq_b K d

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma cauchyMul_coeff_mul_gen (p q : PowerSeries K) (n : ℕ) :
    TateCurve.cauchyMul (fun k => p.coeff k) (fun k => q.coeff k) n = (p * q).coeff n := by
  rw [PowerSeries.coeff_mul]
  simp [TateCurve.cauchyMul]



omit [IsUltrametricDist K] [CompleteSpace K] in
lemma curveSeries_coeff_eq_defectCoeff (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (n : ℕ) :
    (YSeries K c * YSeries K c + XSeries K c * YSeries K c -
        (XSeries K c * (XSeries K c * XSeries K c) +
          a4Series K * XSeries K c + a6Series K)).coeff n
      = TateCurve.defectCoeff c n := by
  have hx : (fun k => (XSeries K c).coeff k) = TateCurve.xCoeffFull c := by
    funext k; simpa [XSeries] using xSeriesCoeff_eq_xCoeffFull K c hc0 hc1 k
  have hy : (fun k => (YSeries K c).coeff k) = TateCurve.yCoeffFull c := by
    funext k; simpa [YSeries] using ySeriesCoeff_eq_yCoeffFull K c hc0 hc1 k
  have ha4 : (fun k => (a4Series K).coeff k) = TateCurve.a₄Coeff (K := K) := by
    funext k; exact a4Series_coeff_eq_a4Coeff K k
  have ha6 : (fun k => (a6Series K).coeff k) = TateCurve.a₆Coeff (K := K) := by
    funext k; exact a6Series_coeff_eq_a6Coeff K k
  have hXX : (fun k => (XSeries K c * XSeries K c).coeff k) =
      TateCurve.cauchyMul (TateCurve.xCoeffFull c) (TateCurve.xCoeffFull c) := by
    funext k
    rw [← cauchyMul_coeff_mul_gen K (XSeries K c) (XSeries K c), hx]
  unfold TateCurve.defectCoeff
  rw [show (YSeries K c * YSeries K c + XSeries K c * YSeries K c -
        (XSeries K c * (XSeries K c * XSeries K c) +
          a4Series K * XSeries K c + a6Series K)).coeff n =
      (YSeries K c * YSeries K c).coeff n + (XSeries K c * YSeries K c).coeff n -
        ((XSeries K c * (XSeries K c * XSeries K c)).coeff n +
          (a4Series K * XSeries K c).coeff n + (a6Series K).coeff n) by
    simp]
  rw [← cauchyMul_coeff_mul_gen K (YSeries K c) (YSeries K c),
    ← cauchyMul_coeff_mul_gen K (XSeries K c) (YSeries K c),
    ← cauchyMul_coeff_mul_gen K (XSeries K c) (XSeries K c * XSeries K c),
    ← cauchyMul_coeff_mul_gen K (a4Series K) (XSeries K c)]
  rw [hx, hy, ha4, hXX]
  rw [show (PowerSeries.coeff n) (a6Series K) = TateCurve.a₆Coeff (K := K) n from
    congrFun ha6 n]


omit [IsUltrametricDist K] [CompleteSpace K] in
lemma defectCoeff_zero_of_ne (c : K) (_hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    TateCurve.defectCoeff c 0 = 0 := by
  unfold TateCurve.defectCoeff
  simp only [TateCurve.cauchyMul_zero, TateCurve.xCoeffFull_zero,
    TateCurve.yCoeffFull_zero, TateCurve.a₄Coeff_zero, TateCurve.a₆Coeff_zero]
  unfold TateCurve.xfun TateCurve.yfun
  have h1 : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  field_simp [h1]
  ring

end CurveEquation

end UniversalSumProd


lemma complex_dbl_QPower {c : ℂ} (hc : c ∈ arc1) :
    let pLeft : PowerSeries ℂ :=
      XSeries ℂ (c * c) *
        (PowerSeries.C 4 * ((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) +
          XSeries ℂ c * XSeries ℂ c +
          (PowerSeries.C 4 * a4Series ℂ) * XSeries ℂ c +
          PowerSeries.C 4 * a6Series ℂ)
    let pRight : PowerSeries ℂ :=
      ((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) * XSeries ℂ c -
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ c) -
        (PowerSeries.C 8 * a6Series ℂ) * XSeries ℂ c -
        (a6Series ℂ - a4Series ℂ * a4Series ℂ)
    pLeft = pRight := by
  intro pLeft pRight
  obtain ⟨r, hr0, hr1, hcr⟩ := exists_param_of_arc1 hc
  set z : ℂ := (r : ℂ)
  have hz_im : z.im = 0 := by simp [z]
  have h2z_im : (2 * z).im = 0 := by simp [z]
  have hz_mem : z ∈ Complex.integerComplement :=
    realCast_mem_integerComplement (by linarith) (by linarith) hr0.ne'
  have h2z_mem : 2 * z ∈ Complex.integerComplement := by
    have h2z : 2 * z = ((2 * r : ℝ) : ℂ) := by simp [z]
    rw [h2z]
    exact realCast_mem_integerComplement (by linarith) (by linarith) (by linarith)
  have he_eq : Complex.exp (2 * Real.pi * Complex.I * z) = c := hcr.symm
  have h2e_eq : Complex.exp (2 * Real.pi * Complex.I * (2 * z)) = c * c := by
    rw [show 2 * z = z + z by ring, mul_add, Complex.exp_add, he_eq]
  have hXc : QPower (XSeries ℂ c) (xAtFun z) := by
    rw [← he_eq]; exact QPower_XSeries hz_im hz_mem
  have hX2 : QPower (XSeries ℂ (c * c)) (xAtFun (2 * z)) := by
    rw [← h2e_eq]; exact QPower_XSeries h2z_im h2z_mem
  have hA4 : QPower (a4Series ℂ) a4an := QPower_a4
  have hA6 : QPower (a6Series ℂ) a6an := QPower_a6
  let cube : ℍ → ℂ := (xAtFun z * xAtFun z) * xAtFun z
  let sqX : ℍ → ℂ := xAtFun z * xAtFun z
  let InnerFun : ℍ → ℂ :=
    (((fun τ => 4 * cube τ) + sqX) + ((fun τ => 4 * a4an τ) * xAtFun z)) +
      fun τ => 4 * a6an τ
  let LeftFun : ℍ → ℂ := xAtFun (2 * z) * InnerFun
  let RightFun : ℍ → ℂ :=
    (((cube * xAtFun z) -
        ((fun τ => 2 * a4an τ) * sqX)) -
        ((fun τ => 8 * a6an τ) * xAtFun z)) -
      (a6an - a4an * a4an)
  have hcube : QPower ((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) cube :=
    QPower.mul (QPower.mul hXc hXc) hXc
  have hsqX : QPower (XSeries ℂ c * XSeries ℂ c) sqX :=
    QPower.mul hXc hXc
  have h4cube : QPower (PowerSeries.C 4 * ((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c))
      (fun τ => 4 * cube τ) :=
    QPower.const_mul 4 hcube
  have h4a4X : QPower ((PowerSeries.C 4 * a4Series ℂ) * XSeries ℂ c)
      ((fun τ => 4 * a4an τ) * xAtFun z) :=
    QPower.mul (QPower.const_mul 4 hA4) hXc
  have h4a6 : QPower (PowerSeries.C 4 * a6Series ℂ) (fun τ => 4 * a6an τ) :=
    QPower.const_mul 4 hA6
  have hInner : QPower (PowerSeries.C 4 * ((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) +
      XSeries ℂ c * XSeries ℂ c + (PowerSeries.C 4 * a4Series ℂ) * XSeries ℂ c +
      PowerSeries.C 4 * a6Series ℂ) InnerFun :=
    QPower.add (QPower.add (QPower.add h4cube hsqX) h4a4X) h4a6
  have hLeft : QPower pLeft LeftFun := QPower.mul hX2 hInner
  have h4x : QPower (((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) * XSeries ℂ c)
      (cube * xAtFun z) :=
    QPower.mul hcube hXc
  have h2a4sq : QPower ((PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ c))
      ((fun τ => 2 * a4an τ) * sqX) :=
    QPower.mul (QPower.const_mul 2 hA4) hsqX
  have h8a6X : QPower ((PowerSeries.C 8 * a6Series ℂ) * XSeries ℂ c)
      ((fun τ => 8 * a6an τ) * xAtFun z) :=
    QPower.mul (QPower.const_mul 8 hA6) hXc
  have ha4sq : QPower (a4Series ℂ * a4Series ℂ) (a4an * a4an) :=
    QPower.mul hA4 hA4
  have hRight : QPower pRight RightFun :=
    QPower.sub (QPower.sub (QPower.sub h4x h2a4sq) h8a6X) (QPower.sub hA6 ha4sq)
  have hfun : LeftFun = RightFun := by
    funext τ
    have hz_lat : z ∉ (periodPairOfTau τ).lattice :=
      real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) hr0.ne' n hn)
    have h2z_lat : 2 * z ∉ (periodPairOfTau τ).lattice := by
      have h2z : 2 * z = ((2 * r : ℝ) : ℂ) := by simp [z]
      rw [h2z]
      exact real_not_mem_lattice τ (by
        intro n hn
        exact not_intCast_of_bounds (by linarith) (by linarith) (by linarith) n hn)
    have h := analytic_x_dbl τ hz_lat h2z_lat
    simp only [LeftFun, RightFun, InnerFun, cube, sqX, xAtFun, Pi.mul_apply, Pi.add_apply,
      Pi.sub_apply]
    convert h using 1 <;> ring
  have hLeft' : QPower pLeft RightFun := by
    change QPower pLeft LeftFun at hLeft
    rwa [hfun] at hLeft
  exact QPower.eq_of_same hLeft' hRight


end ComplexSeriesAlgebra


section UniversalCurve

noncomputable def UCurveDefect : PowerSeries URing0 :=
  YSeries URing0 cU * YSeries URing0 cU + XSeries URing0 cU * YSeries URing0 cU -
    (XSeries URing0 cU * (XSeries URing0 cU * XSeries URing0 cU) +
      a4Series URing0 * XSeries URing0 cU + a6Series URing0)

lemma map_UCurveDefect_evalL0 (F : Type*) [Field F] [CharZero F]
    (c d : F) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) UCurveDefect =
      YSeries F c * YSeries F c + XSeries F c * YSeries F c -
        (XSeries F c * (XSeries F c * XSeries F c) +
          a4Series F * XSeries F c + a6Series F) := by
  set f : URing0 →+* F := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc with hf
  have hc_eq : f cU = c := evalL0_cU F c d hc0 hd0 hc1 hd1 hcd hdc
  have hY : PowerSeries.map f (YSeries URing0 cU) = YSeries F c := by
    have h := map_YSeries (f := f) (u := cU) cU_isUnit isUnit_one_sub_cU
    simpa [hc_eq] using h
  have hX : PowerSeries.map f (XSeries URing0 cU) = XSeries F c := by
    have h := map_XSeries (f := f) (u := cU) cU_isUnit isUnit_one_sub_cU
    simpa [hc_eq] using h
  have hA4 : PowerSeries.map f (a4Series URing0) = a4Series F :=
    map_a4Series f
  have hA6 : PowerSeries.map f (a6Series URing0) = a6Series F :=
    map_a6Series f
  simp only [UCurveDefect, map_add, map_mul, map_sub, hX, hY, hA4, hA6]

private lemma natCast_eq_of_cast_eq {K : Type*} [Field K] [CharZero K] {a b : ℕ}
    (h : (a : K) = (b : K)) : a = b :=
  Nat.cast_injective h

lemma UCurveDefect_eq_zero : UCurveDefect = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S1 : Set ℚ_[2] := Set.range fun n : ℕ => ((2 * (n + 2) : ℕ) : ℚ_[2])
  let S2 : Set ℚ_[2] := Set.range fun n : ℕ => ((2 * (n + 2) + 1 : ℕ) : ℚ_[2])
  have hS1 : S1.Infinite := by
    apply Set.infinite_range_of_injective
    intro n m h
    have h' : (2 * (n + 2) : ℕ) = (2 * (m + 2) : ℕ) := natCast_eq_of_cast_eq h
    omega
  have hS2 : S2.Infinite := by
    apply Set.infinite_range_of_injective
    intro n m h
    have h' : (2 * (n + 2) + 1 : ℕ) = (2 * (m + 2) + 1 : ℕ) := natCast_eq_of_cast_eq h
    omega
  ext n
  apply URing0_eq_zero_of_eval_eq_zero (F := ℚ_[2]) (S1 := S1) (S2 := S2)
    hS1 hS2
    (by
      rintro x ⟨k, rfl⟩
      exact Nat.cast_ne_zero.mpr (by omega))
    (by
      rintro x ⟨k, rfl⟩
      exact Nat.cast_ne_zero.mpr (by omega))
    (by
      rintro x ⟨k, rfl⟩ h
      have h' : (2 * (k + 2) : ℕ) = 1 :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa using h)
      omega)
    (by
      rintro x ⟨k, rfl⟩ h
      have h' : (2 * (k + 2) + 1 : ℕ) = 1 :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa using h)
      omega)
    (by
      rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩ h
      have h' : (2 * (k + 2)) * (2 * (l + 2) + 1) = 1 :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [Nat.cast_mul] using h)
      have hk : 4 ≤ 2 * (k + 2) := by omega
      have hl : 5 ≤ 2 * (l + 2) + 1 := by omega
      have hge : 20 ≤ (2 * (k + 2)) * (2 * (l + 2) + 1) :=
        le_trans (by norm_num : 20 ≤ 4 * 5) (Nat.mul_le_mul hk hl)
      omega)
    (by
      rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩ h
      have h2 : ((2 * (l + 2) + 1 : ℕ) : ℚ_[2]) = ((2 * (k + 2) : ℕ) : ℚ_[2]) := by
        have hsub : ((2 * (l + 2) + 1 : ℕ) : ℚ_[2]) - ((2 * (k + 2) : ℕ) : ℚ_[2]) = 0 := h
        exact sub_eq_zero.mp hsub
      have h' : (2 * (l + 2) + 1 : ℕ) = (2 * (k + 2) : ℕ) :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) h2
      omega)
  intro c hc d hd
  rcases hc with ⟨a, rfl⟩
  rcases hd with ⟨b, rfl⟩
  set c' : ℚ_[2] := ((2 * (a + 2) : ℕ) : ℚ_[2])
  set d' : ℚ_[2] := ((2 * (b + 2) + 1 : ℕ) : ℚ_[2])
  have hc0 : c' ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : d' ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : c' ≠ 1 := by
    intro h
    have h' : (2 * (a + 2) : ℕ) = 1 :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [c'] using h)
    omega
  have hd1 : d' ≠ 1 := by
    intro h
    have h' : (2 * (b + 2) + 1 : ℕ) = 1 :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [d'] using h)
    omega
  have hcd : c' * d' ≠ 1 := by
    intro h
    have h' : (2 * (a + 2)) * (2 * (b + 2) + 1) = 1 :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [c', d', Nat.cast_mul] using h)
    have ha : 4 ≤ 2 * (a + 2) := by omega
    have hb : 5 ≤ 2 * (b + 2) + 1 := by omega
    have hge : 20 ≤ (2 * (a + 2)) * (2 * (b + 2) + 1) :=
      le_trans (by norm_num : 20 ≤ 4 * 5) (Nat.mul_le_mul ha hb)
    omega
  have hdc : d' - c' ≠ 0 := by
    intro h
    have h2 : ((2 * (b + 2) + 1 : ℕ) : ℚ_[2]) = ((2 * (a + 2) : ℕ) : ℚ_[2]) := by
      have hsub : ((2 * (b + 2) + 1 : ℕ) : ℚ_[2]) - ((2 * (a + 2) : ℕ) : ℚ_[2]) = 0 := h
      exact sub_eq_zero.mp hsub
    have h' : (2 * (b + 2) + 1 : ℕ) = (2 * (a + 2) : ℕ) :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) h2
    omega
  set f : URing0 →+* ℚ_[2] := evalL0 ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc with hf
  have hmap := map_UCurveDefect_evalL0 ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc
  have hcoef : f (UCurveDefect.coeff n) =
      (YSeries ℚ_[2] c' * YSeries ℚ_[2] c' + XSeries ℚ_[2] c' * YSeries ℚ_[2] c' -
        (XSeries ℚ_[2] c' * (XSeries ℚ_[2] c' * XSeries ℚ_[2] c') +
          a4Series ℚ_[2] * XSeries ℚ_[2] c' + a6Series ℚ_[2])).coeff n := by
    have h := congrArg (fun p : PowerSeries ℚ_[2] => p.coeff n) hmap
    rwa [PowerSeries.coeff_map] at h
  change evalL0 ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc (UCurveDefect.coeff n) = 0
  rw [hcoef, curveSeries_coeff_eq_defectCoeff ℚ_[2] c' hc0 hc1 n]
  cases n with
  | zero => exact defectCoeff_zero_of_ne ℚ_[2] c' hc0 hc1
  | succ n =>
      exact TateCurve.defectCoeff_eq_zero (K := ℚ_[2]) hc0 hc1 (Nat.succ_pos n)


noncomputable def UCurveDefectAt (u : URing0) : PowerSeries URing0 :=
  YSeries URing0 u * YSeries URing0 u + XSeries URing0 u * YSeries URing0 u -
    (XSeries URing0 u * (XSeries URing0 u * XSeries URing0 u) +
      a4Series URing0 * XSeries URing0 u + a6Series URing0)

lemma map_UCurveDefectAt_evalL0 (F : Type*) [Field F] [CharZero F]
    (c d : F) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) (u : URing0)
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (UCurveDefectAt u) =
      YSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) *
          YSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) +
        XSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) *
          YSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) -
        (XSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) *
            (XSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) *
              XSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u)) +
          a4Series F * XSeries F (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc u) + a6Series F) := by
  set f : URing0 →+* F := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc with hf
  have hY : PowerSeries.map f (YSeries URing0 u) = YSeries F (f u) :=
    map_YSeries (f := f) (u := u) hu hu1
  have hX : PowerSeries.map f (XSeries URing0 u) = XSeries F (f u) :=
    map_XSeries (f := f) (u := u) hu hu1
  have hA4 : PowerSeries.map f (a4Series URing0) = a4Series F := map_a4Series f
  have hA6 : PowerSeries.map f (a6Series URing0) = a6Series F := map_a6Series f
  simp only [UCurveDefectAt, map_add, map_mul, map_sub, hX, hY, hA4, hA6]

lemma UCurveDefectD_eq_zero : UCurveDefectAt dU = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S1 : Set ℚ_[2] := Set.range fun n : ℕ => ((2 * (n + 2) : ℕ) : ℚ_[2])
  let S2 : Set ℚ_[2] := Set.range fun n : ℕ => ((2 * (n + 2) + 1 : ℕ) : ℚ_[2])
  have hS1 : S1.Infinite := by
    apply Set.infinite_range_of_injective
    intro n m h
    have h' : (2 * (n + 2) : ℕ) = (2 * (m + 2) : ℕ) := natCast_eq_of_cast_eq h
    omega
  have hS2 : S2.Infinite := by
    apply Set.infinite_range_of_injective
    intro n m h
    have h' : (2 * (n + 2) + 1 : ℕ) = (2 * (m + 2) + 1 : ℕ) := natCast_eq_of_cast_eq h
    omega
  ext n
  apply URing0_eq_zero_of_eval_eq_zero (F := ℚ_[2]) (S1 := S1) (S2 := S2)
    hS1 hS2
    (by rintro x ⟨k, rfl⟩; exact Nat.cast_ne_zero.mpr (by omega))
    (by rintro x ⟨k, rfl⟩; exact Nat.cast_ne_zero.mpr (by omega))
    (by
      rintro x ⟨k, rfl⟩ h
      have h' : (2 * (k + 2) : ℕ) = 1 :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa using h)
      omega)
    (by
      rintro x ⟨k, rfl⟩ h
      have h' : (2 * (k + 2) + 1 : ℕ) = 1 :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa using h)
      omega)
    (by
      rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩ h
      have h' : (2 * (k + 2)) * (2 * (l + 2) + 1) = 1 :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [Nat.cast_mul] using h)
      have hk : 4 ≤ 2 * (k + 2) := by omega
      have hl : 5 ≤ 2 * (l + 2) + 1 := by omega
      have hge : 20 ≤ (2 * (k + 2)) * (2 * (l + 2) + 1) :=
        le_trans (by norm_num : 20 ≤ 4 * 5) (Nat.mul_le_mul hk hl)
      omega)
    (by
      rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩ h
      have h2 : ((2 * (l + 2) + 1 : ℕ) : ℚ_[2]) = ((2 * (k + 2) : ℕ) : ℚ_[2]) := by
        have hsub : ((2 * (l + 2) + 1 : ℕ) : ℚ_[2]) - ((2 * (k + 2) : ℕ) : ℚ_[2]) = 0 := h
        exact sub_eq_zero.mp hsub
      have h' : (2 * (l + 2) + 1 : ℕ) = (2 * (k + 2) : ℕ) :=
        natCast_eq_of_cast_eq (K := ℚ_[2]) h2
      omega)
  intro c hc d hd
  rcases hc with ⟨a, rfl⟩
  rcases hd with ⟨b, rfl⟩
  set c' : ℚ_[2] := ((2 * (a + 2) : ℕ) : ℚ_[2])
  set d' : ℚ_[2] := ((2 * (b + 2) + 1 : ℕ) : ℚ_[2])
  have hc0 : c' ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : d' ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : c' ≠ 1 := by
    intro h
    have h' : (2 * (a + 2) : ℕ) = 1 :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [c'] using h)
    omega
  have hd1 : d' ≠ 1 := by
    intro h
    have h' : (2 * (b + 2) + 1 : ℕ) = 1 :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [d'] using h)
    omega
  have hcd : c' * d' ≠ 1 := by
    intro h
    have h' : (2 * (a + 2)) * (2 * (b + 2) + 1) = 1 :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) (by simpa [c', d', Nat.cast_mul] using h)
    have ha : 4 ≤ 2 * (a + 2) := by omega
    have hb : 5 ≤ 2 * (b + 2) + 1 := by omega
    have hge : 20 ≤ (2 * (a + 2)) * (2 * (b + 2) + 1) :=
      le_trans (by norm_num : 20 ≤ 4 * 5) (Nat.mul_le_mul ha hb)
    omega
  have hdc : d' - c' ≠ 0 := by
    intro h
    have h2 : ((2 * (b + 2) + 1 : ℕ) : ℚ_[2]) = ((2 * (a + 2) : ℕ) : ℚ_[2]) := by
      have hsub : ((2 * (b + 2) + 1 : ℕ) : ℚ_[2]) - ((2 * (a + 2) : ℕ) : ℚ_[2]) = 0 := h
      exact sub_eq_zero.mp hsub
    have h' : (2 * (b + 2) + 1 : ℕ) = (2 * (a + 2) : ℕ) :=
      natCast_eq_of_cast_eq (K := ℚ_[2]) h2
    omega
  set f : URing0 →+* ℚ_[2] := evalL0 ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc with hf
  have hfd : f dU = d' := evalL0_dU ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc
  have hmap := map_UCurveDefectAt_evalL0 ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc dU
    dU_isUnit isUnit_one_sub_dU
  rw [hfd] at hmap
  have hcoef : f ((UCurveDefectAt dU).coeff n) =
      (YSeries ℚ_[2] d' * YSeries ℚ_[2] d' + XSeries ℚ_[2] d' * YSeries ℚ_[2] d' -
        (XSeries ℚ_[2] d' * (XSeries ℚ_[2] d' * XSeries ℚ_[2] d') +
          a4Series ℚ_[2] * XSeries ℚ_[2] d' + a6Series ℚ_[2])).coeff n := by
    have h := congrArg (fun p : PowerSeries ℚ_[2] => p.coeff n) hmap
    rwa [PowerSeries.coeff_map] at h
  change evalL0 ℚ_[2] c' d' hc0 hd0 hc1 hd1 hcd hdc ((UCurveDefectAt dU).coeff n) = 0
  rw [hcoef, curveSeries_coeff_eq_defectCoeff ℚ_[2] d' hd0 hd1 n]
  cases n with
  | zero => exact defectCoeff_zero_of_ne ℚ_[2] d' hd0 hd1
  | succ n =>
      exact TateCurve.defectCoeff_eq_zero (K := ℚ_[2]) hd0 hd1 (Nat.succ_pos n)



section UniversalDiffHyp

lemma denom0_ne_zero : denom0 ≠ 0 := by
  intro h
  have hne := evalR_denom0_ne_zero ℚ 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h] at hne
  simp at hne

lemma URing0_isDomain : IsDomain URing0 := by
  haveI hLP1 : IsDomain (LaurentPolynomial ℤ) := by
    haveI : IsDomain (Polynomial ℤ) := inferInstance
    exact IsLocalization.Away.isDomain (S := LaurentPolynomial ℤ)
      (x := (Polynomial.X : Polynomial ℤ)) (Polynomial.X_ne_zero)
  haveI hLP2 : IsDomain LPoly2 := by
    haveI : IsDomain (Polynomial (LaurentPolynomial ℤ)) := inferInstance
    exact IsLocalization.Away.isDomain (S := LPoly2)
      (x := (Polynomial.X : Polynomial (LaurentPolynomial ℤ))) (Polynomial.X_ne_zero)
  exact IsLocalization.Away.isDomain (S := URing0) (x := denom0) denom0_ne_zero

lemma diff_sq_identity {R : Type*} [CommRing R]
    (x1 x2 x3 x4 y1 y2 a4 a6 : R)
    (hsum : (x3 + x4) * (x1 - x2) * (x1 - x2) =
      2 * (x1 * x2) * (x1 + x2) + x1 * x2 + 2 * a4 * (x1 + x2) + 4 * a6)
    (hprod : x3 * x4 * (x1 - x2) * (x1 - x2) =
      (x1 * x2) * (x1 * x2) - 2 * a4 * (x1 * x2) - 4 * a6 * (x1 + x2) - a6 + a4 * a4)
    (heq1 : y1 * y1 + x1 * y1 = x1 * (x1 * x1) + a4 * x1 + a6)
    (heq2 : y2 * y2 + x2 * y2 = x2 * (x2 * x2) + a4 * x2 + a6) :
    ((x3 - x4) * (x1 - x2) * (x1 - x2)) * ((x3 - x4) * (x1 - x2) * (x1 - x2)) =
      (-((2 * y1 + x1) * (2 * y2 + x2))) * (-((2 * y1 + x1) * (2 * y2 + x2))) := by
  have hT1 : (2 * y1 + x1) * (2 * y1 + x1) =
      4 * (x1 * (x1 * x1)) + x1 * x1 + 4 * a4 * x1 + 4 * a6 := by
    linear_combination 4 * heq1
  have hT2 : (2 * y2 + x2) * (2 * y2 + x2) =
      4 * (x2 * (x2 * x2)) + x2 * x2 + 4 * a4 * x2 + 4 * a6 := by
    linear_combination 4 * heq2
  calc ((x3 - x4) * (x1 - x2) * (x1 - x2)) * ((x3 - x4) * (x1 - x2) * (x1 - x2))
      = ((x3 + x4) * (x1 - x2) * (x1 - x2)) * ((x3 + x4) * (x1 - x2) * (x1 - x2)) -
          4 * (x3 * x4 * (x1 - x2) * (x1 - x2)) * (x1 - x2) * (x1 - x2) := by ring
    _ = (2 * (x1 * x2) * (x1 + x2) + x1 * x2 + 2 * a4 * (x1 + x2) + 4 * a6) *
          (2 * (x1 * x2) * (x1 + x2) + x1 * x2 + 2 * a4 * (x1 + x2) + 4 * a6) -
          4 * ((x1 * x2) * (x1 * x2) - 2 * a4 * (x1 * x2) - 4 * a6 * (x1 + x2) - a6 + a4 * a4) *
            (x1 - x2) * (x1 - x2) := by rw [hsum, hprod]
    _ = ((2 * y1 + x1) * (2 * y1 + x1)) * ((2 * y2 + x2) * (2 * y2 + x2)) := by
        rw [hT1, hT2]; ring
    _ = (-((2 * y1 + x1) * (2 * y2 + x2))) * (-((2 * y1 + x1) * (2 * y2 + x2))) := by ring



lemma nodal_xfunU_diff (F : Type*) [Field F] (u v : F)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (huv1 : u * v ≠ 1) (huvd1 : u * v⁻¹ ≠ 1) :
    (xfunU (u * v) - xfunU (u * v⁻¹)) *
        ((xfunU u - xfunU v) * (xfunU u - xfunU v)) =
      -((2 * yfunU u + xfunU u) * (2 * yfunU v + xfunU v)) := by
  have h1u : (1 : F) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have h1v : (1 : F) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have h1uv : (1 : F) - u * v ≠ 0 := sub_ne_zero.mpr (Ne.symm huv1)
  have h1uvd : (1 : F) - u * v⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm huvd1)
  have hv' : v⁻¹ ≠ 1 := by
    intro h
    apply hv1
    rw [← inv_inv v, h, inv_one]
  have h1vinv : (1 : F) - v⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv')
  have huv : u - v ≠ 0 := by
    intro h
    apply huvd1
    have huv' : u = v := sub_eq_zero.mp h
    rw [huv', mul_inv_cancel₀ hv0]
  have hvu : v - u ≠ 0 := by
    intro h; exact huv (by linear_combination -h)
  have huv2 : u ^ 2 - 2 * u * v + v ^ 2 ≠ 0 := by
    have : u ^ 2 - 2 * u * v + v ^ 2 = (u - v) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 huv
  have hvu2 : v ^ 2 - 2 * u * v + u ^ 2 ≠ 0 := by
    have : v ^ 2 - 2 * u * v + u ^ 2 = (u - v) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 huv
  have hsq : (-(u * v * 2) + u ^ 2 + v ^ 2) ≠ 0 := by
    have : (-(u * v * 2) + u ^ 2 + v ^ 2) = (u - v) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 huv
  simp only [xfunU, yfunU, Ring.inverse_eq_inv']
  field_simp [hu0, hv0, h1u, h1v, h1uv, h1uvd, h1vinv, huv, hvu, hsq, huv2, hvu2]
  ring



noncomputable def UDiffLeft : PowerSeries URing0 :=
  ((XSeries URing0 (cU * dU) - XSeries URing0 (cU * dUinv)) *
      (XSeries URing0 cU - XSeries URing0 dU)) *
    (XSeries URing0 cU - XSeries URing0 dU)

noncomputable def UDiffRight : PowerSeries URing0 :=
  -(((2 : PowerSeries URing0) * YSeries URing0 cU + XSeries URing0 cU) *
    ((2 : PowerSeries URing0) * YSeries URing0 dU + XSeries URing0 dU))

lemma UDiffLeft_coeff_zero :
    UDiffLeft.coeff 0 =
      (xfunU (cU * dU) - xfunU (cU * dUinv)) *
        ((xfunU cU - xfunU dU) * (xfunU cU - xfunU dU)) := by
  unfold UDiffLeft
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [XSeries, xSeriesCoeff, map_mul, map_sub]
  rw [mul_assoc]

lemma UDiffRight_coeff_zero :
    UDiffRight.coeff 0 =
      -(((2 : URing0) * yfunU cU + xfunU cU) *
        ((2 : URing0) * yfunU dU + xfunU dU)) := by
  unfold UDiffRight
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [YSeries, XSeries, xSeriesCoeff, ySeriesCoeff, map_mul, map_add, map_neg, map_ofNat]

lemma UDiffLeft_coeff_zero_eq_right :
    UDiffLeft.coeff 0 = UDiffRight.coeff 0 := by
  rw [UDiffLeft_coeff_zero, UDiffRight_coeff_zero, ← sub_eq_zero]
  apply URing0_eq_zero_of_eval_eq_zero (F := ℂ)
    (S1 := arc1) (S2 := arc2) arc1_infinite arc2_infinite
    (fun x hx => arc1_ne_zero hx) (fun x hx => arc2_ne_zero hx)
    (fun x hx => arc1_ne_one hx) (fun x hx => arc2_ne_one hx)
    (fun x hx y hy => (arc_denom0_conditions hx hy).2.2.2.2.1)
    (fun x hx y hy => (arc_denom0_conditions hx hy).2.2.2.2.2)
  intro c hc d hd
  have hcond := arc_denom0_conditions hc hd
  obtain ⟨hc0, hd0, hc1, hd1, hcd1, hdc⟩ := hcond
  have hcdinv1 : c * d⁻¹ ≠ 1 := by
    intro h
    have hd_eq : c = d := by
      have h2 : c * d⁻¹ * d = 1 * d := by rw [h]
      rwa [mul_assoc, inv_mul_cancel₀ hd0, mul_one, one_mul] at h2
    exact hdc (by rw [hd_eq]; ring)
  set f : URing0 →+* ℂ := evalArc0 c d hc hd with hf
  have hmC : f cU = c := evalArc0_cU c d hc hd
  have hmD : f dU = d := evalArc0_dU c d hc hd
  have hmDi : f dUinv = d⁻¹ := evalArc0_dUinv c d hc hd
  have hx1 : f (xfunU (cU * dU)) = xfunU (c * d) := by
    have h := map_xfunU f (w := cU * dU) isUnit_one_sub_cUdU
    simpa [hf, map_mul, evalArc0_cU, evalArc0_dU] using h
  have hx2 : f (xfunU (cU * dUinv)) = xfunU (c * d⁻¹) := by
    have h := map_xfunU f (w := cU * dUinv) isUnit_one_sub_cU_dUinv
    simpa [hf, map_mul, evalArc0_cU, evalArc0_dUinv] using h
  have hx3 : f (xfunU cU) = xfunU c := by
    have h := map_xfunU f (w := cU) isUnit_one_sub_cU
    simpa [hmC] using h
  have hx4 : f (xfunU dU) = xfunU d := by
    have h := map_xfunU f (w := dU) isUnit_one_sub_dU
    simpa [hmD] using h
  have hy1 : f (yfunU cU) = yfunU c := by
    have h := map_yfunU f (w := cU) isUnit_one_sub_cU
    simpa [hmC] using h
  have hy2 : f (yfunU dU) = yfunU d := by
    have h := map_yfunU f (w := dU) isUnit_one_sub_dU
    simpa [hmD] using h
  change f (((xfunU (cU * dU) - xfunU (cU * dUinv)) *
      ((xfunU cU - xfunU dU) * (xfunU cU - xfunU dU))) -
      -(((2 : URing0) * yfunU cU + xfunU cU) *
        ((2 : URing0) * yfunU dU + xfunU dU))) = 0
  simp only [map_sub, map_mul, map_add, map_neg, map_ofNat, hx1, hx2, hx3, hx4,
    hy1, hy2]
  rw [nodal_xfunU_diff ℂ c d hc0 hd0 hc1 hd1 hcd1 hcdinv1]
  ring

lemma UDiff_eq : UDiffLeft = UDiffRight := by
  have hsumU : (XSeries URing0 (cU * dU) + XSeries URing0 (cU * dUinv)) *
      (XSeries URing0 cU - XSeries URing0 dU) *
      (XSeries URing0 cU - XSeries URing0 dU) =
      2 * (XSeries URing0 cU * XSeries URing0 dU) *
          (XSeries URing0 cU + XSeries URing0 dU) +
        XSeries URing0 cU * XSeries URing0 dU +
        2 * a4Series URing0 * (XSeries URing0 cU + XSeries URing0 dU) +
        4 * a6Series URing0 := by
    have h := USumLeft_eq_USumRight
    simpa [USumLeft, USumRight, map_ofNat, mul_assoc] using h
  have hprodU : XSeries URing0 (cU * dU) * XSeries URing0 (cU * dUinv) *
      (XSeries URing0 cU - XSeries URing0 dU) *
      (XSeries URing0 cU - XSeries URing0 dU) =
      (XSeries URing0 cU * XSeries URing0 dU) *
          (XSeries URing0 cU * XSeries URing0 dU) -
        2 * a4Series URing0 * (XSeries URing0 cU * XSeries URing0 dU) -
        4 * a6Series URing0 * (XSeries URing0 cU + XSeries URing0 dU) -
        a6Series URing0 + a4Series URing0 * a4Series URing0 := by
    have h := UProdLeft_eq_UProdRight
    simpa [UProdLeft, UProdRight, map_ofNat, mul_assoc] using h
  have heqC : YSeries URing0 cU * YSeries URing0 cU +
      XSeries URing0 cU * YSeries URing0 cU =
      XSeries URing0 cU * (XSeries URing0 cU * XSeries URing0 cU) +
        a4Series URing0 * XSeries URing0 cU + a6Series URing0 := by
    have h := UCurveDefect_eq_zero
    unfold UCurveDefect at h
    linear_combination h
  have heqD : YSeries URing0 dU * YSeries URing0 dU +
      XSeries URing0 dU * YSeries URing0 dU =
      XSeries URing0 dU * (XSeries URing0 dU * XSeries URing0 dU) +
        a4Series URing0 * XSeries URing0 dU + a6Series URing0 := by
    have h := UCurveDefectD_eq_zero
    unfold UCurveDefectAt at h
    linear_combination h
  have hsq : UDiffLeft * UDiffLeft = UDiffRight * UDiffRight := by
    have h := diff_sq_identity (R := PowerSeries URing0)
      (XSeries URing0 cU) (XSeries URing0 dU) (XSeries URing0 (cU * dU))
      (XSeries URing0 (cU * dUinv)) (YSeries URing0 cU) (YSeries URing0 dU)
      (a4Series URing0) (a6Series URing0) hsumU hprodU heqC heqD
    simpa [UDiffLeft, UDiffRight, mul_assoc] using h
  haveI : IsDomain URing0 := URing0_isDomain
  haveI : IsDomain (PowerSeries URing0) := inferInstance
  have hsq' : UDiffLeft ^ 2 = UDiffRight ^ 2 := by
    rw [pow_two, pow_two]
    exact hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
  · exact h
  · exfalso
    have hneg := congrArg (fun p : PowerSeries URing0 => p.coeff 0) h
    simp at hneg
    have hA0 := UDiffLeft_coeff_zero_eq_right
    have hneg0 : (PowerSeries.coeff 0) UDiffLeft = -((PowerSeries.coeff 0) UDiffRight) := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hneg
    have h2B0 : (2 : URing0) * UDiffRight.coeff 0 = 0 := by
      linear_combination hneg0 - hA0
    have hB0_ne : UDiffRight.coeff 0 ≠ 0 := by
      intro h0
      let f : URing0 →+* ℚ := evalL0 ℚ 2 3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have h0' := congrArg f h0
      rw [map_zero] at h0'
      rw [UDiffRight_coeff_zero] at h0'
      have hmC : f cU = 2 := evalL0_cU ℚ 2 3 _ _ _ _ _ _
      have hmD : f dU = 3 := evalL0_dU ℚ 2 3 _ _ _ _ _ _
      have hx1 : f (xfunU cU) = (2 : ℚ) := by
        have h := map_xfunU f (w := cU) isUnit_one_sub_cU
        rw [hmC] at h
        exact h.trans (by norm_num [xfunU, Ring.inverse_eq_inv'])
      have hx2 : f (xfunU dU) = (3 / 4 : ℚ) := by
        have h := map_xfunU f (w := dU) isUnit_one_sub_dU
        rw [hmD] at h
        exact h.trans (by norm_num [xfunU, Ring.inverse_eq_inv'])
      have hy1 : f (yfunU cU) = (-4 : ℚ) := by
        have h := map_yfunU f (w := cU) isUnit_one_sub_cU
        rw [hmC] at h
        exact h.trans (by norm_num [yfunU, Ring.inverse_eq_inv'])
      have hy2 : f (yfunU dU) = (-9 / 8 : ℚ) := by
        have h := map_yfunU f (w := dU) isUnit_one_sub_dU
        rw [hmD] at h
        exact h.trans (by norm_num [yfunU, Ring.inverse_eq_inv'])
      simp only [map_neg, map_mul, map_add, map_ofNat, hx1, hx2, hy1, hy2] at h0'
      norm_num at h0'
    have h2ne : (2 : URing0) ≠ 0 := by
      intro h2
      let g : URing0 →+* ℚ := evalL0 ℚ 2 3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have hthis := congrArg g h2
      rw [map_zero] at hthis
      have hg2 : g (2 : URing0) = (2 : ℚ) := by
        change g ((2 : ℕ) : URing0) = ((2 : ℕ) : ℚ)
        rw [map_natCast]
      rw [hg2] at hthis
      norm_num at hthis
    exact hB0_ne ((mul_eq_zero.mp h2B0).resolve_left h2ne)

end UniversalDiffHyp

end UniversalCurve


section UniversalDbl

/-- The one-variable denominator for the universal doubling identity. -/
def denomSq : LPoly2 := varC * (1 - varC) * (1 - varC ^ 2)

abbrev URingSq : Type := Localization.Away denomSq

lemma evalR_denomSq_ne_zero (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    evalR F c d hc0 hd0 denomSq ≠ 0 := by
  have h1c : (1 : F) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  simp only [denomSq, map_mul, evalR_varC, map_sub, map_one, map_pow]
  exact mul_ne_zero (mul_ne_zero hc0 h1c) hc2

def evalLSq (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    URingSq →+* F :=
  IsLocalization.Away.lift denomSq
    (isUnit_iff_ne_zero.mpr
      (evalR_denomSq_ne_zero F c d hc0 hd0 hc1 hc2))

@[simp] lemma evalLSq_varC (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    evalLSq F c d hc0 hd0 hc1 hc2 (algebraMap LPoly2 URingSq varC) = c := by
  rw [evalLSq, IsLocalization.Away.lift_eq]
  simp

lemma evalLSq_algebraMap (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) (a : LPoly2) :
    evalLSq F c d hc0 hd0 hc1 hc2 (algebraMap LPoly2 URingSq a) = evalR F c d hc0 hd0 a := by
  rw [evalLSq, IsLocalization.Away.lift_eq]

variable {F : Type*} [Field F] [CharZero F]

lemma URingSq_eq_zero_of_eval_eq_zero {S1 S2 : Set F}
    (hS1 : S1.Infinite) (hS2 : S2.Infinite)
    (h01 : ∀ x ∈ S1, x ≠ 0) (h02 : ∀ x ∈ S2, x ≠ 0)
    (h11 : ∀ x ∈ S1, x ≠ 1) (hc2 : ∀ x ∈ S1, 1 - x ^ 2 ≠ 0)
    {x : URingSq}
    (h : ∀ c (hc : c ∈ S1), ∀ d (hd : d ∈ S2),
      evalLSq F c d (h01 c hc) (h02 d hd) (h11 c hc) (hc2 c hc) x = 0) : x = 0 := by
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj denomSq x
  have ha : a = 0 := by
    apply laurent2_eval_eq_zero_of_infinite_field a hS1 hS2 h01 h02
    intro c hc d hd
    have hx' := congrArg (evalLSq F c d (h01 c hc) (h02 d hd) (h11 c hc) (hc2 c hc)) hx
    rw [map_mul, map_pow, h c hc d hd, zero_mul] at hx'
    rw [evalLSq_algebraMap] at hx'
    exact hx'.symm
  rw [ha, map_zero] at hx
  have hu : IsUnit ((algebraMap LPoly2 URingSq denomSq) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit denomSq).pow n
  rcases hu with ⟨u, hu⟩
  have hx' := congrArg (fun y : URingSq => y * (u⁻¹ : URingSqˣ)) hx
  rw [← hu] at hx'
  simpa [mul_assoc] using hx'

omit [CharZero F] in
lemma map_ring_inverse_of_isUnit_Sq (f : URingSq →+* F) {x : URingSq} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  have hmul : f x * f (Ring.inverse x) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]
  calc f (Ring.inverse x) = (f x)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    _ = Ring.inverse (f x) := by rw [Ring.inverse_eq_inv]

omit [CharZero F] in
lemma map_xfunU_Sq (f : URingSq →+* F) {w : URingSq} (hw : IsUnit (1 - w)) :
    f (xfunU w) = xfunU (f w) := by
  change f (w * Ring.inverse (1 - w) ^ 2) = f w * Ring.inverse (1 - f w) ^ 2
  simp only [map_mul, map_pow]
  rw [map_ring_inverse_of_isUnit_Sq f hw, map_sub, map_one]

omit [CharZero F] in
lemma map_xCoeffU_Sq (f : URingSq →+* F) {u : URingSq} (hu : IsUnit u) (n : ℕ) :
    f (xCoeffU u n) = xCoeffU (f u) n := by
  change f (∑ d ∈ n.divisors, (d : URingSq) * (u ^ d + (Ring.inverse u) ^ d - 2)) =
    ∑ d ∈ n.divisors, (d : F) * ((f u) ^ d + (Ring.inverse (f u)) ^ d - 2)
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [map_mul, map_pow, map_sub, map_add, map_natCast, map_ofNat]
  rw [map_ring_inverse_of_isUnit_Sq f hu]

omit [CharZero F] in
lemma map_xSeriesCoeff_Sq (f : URingSq →+* F) {u : URingSq}
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) (n : ℕ) :
    f (xSeriesCoeff u n) = xSeriesCoeff (f u) n := by
  cases n with
  | zero => simp only [xSeriesCoeff, ↓reduceIte, map_xfunU_Sq f hu1]
  | succ n => simp only [xSeriesCoeff, Nat.succ_ne_zero, ↓reduceIte, map_xCoeffU_Sq f hu]

omit [CharZero F] in
lemma map_XSeries_Sq (f : URingSq →+* F) {u : URingSq}
    (hu : IsUnit u) (hu1 : IsUnit (1 - u)) :
    PowerSeries.map f (XSeries URingSq u) = XSeries F (f u) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [XSeries, PowerSeries.coeff_mk]
  exact map_xSeriesCoeff_Sq f hu hu1 n

omit [CharZero F] in
lemma map_a4Series_coeff_Sq (f : URingSq →+* F) (n : ℕ) :
    f ((a4Series URingSq).coeff n) = (a4Series F).coeff n := by
  change f ((PowerSeries.map (Int.castRingHom URingSq) ModularCurve.tateA4).coeff n) =
    (PowerSeries.map (Int.castRingHom F) ModularCurve.tateA4).coeff n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  have h : f.comp (Int.castRingHom URingSq) = Int.castRingHom F := RingHom.ext_int _ _
  exact RingHom.congr_fun h _

omit [CharZero F] in
lemma map_a6Series_coeff_Sq (f : URingSq →+* F) (n : ℕ) :
    f ((a6Series URingSq).coeff n) = (a6Series F).coeff n := by
  change f ((PowerSeries.map (Int.castRingHom URingSq) ModularCurve.tateA6).coeff n) =
    (PowerSeries.map (Int.castRingHom F) ModularCurve.tateA6).coeff n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  have h : f.comp (Int.castRingHom URingSq) = Int.castRingHom F := RingHom.ext_int _ _
  exact RingHom.congr_fun h _

omit [CharZero F] in
lemma map_a4Series_Sq (f : URingSq →+* F) :
    PowerSeries.map f (a4Series URingSq) = a4Series F := by
  ext n
  rw [PowerSeries.coeff_map]
  exact map_a4Series_coeff_Sq f n

omit [CharZero F] in
lemma map_a6Series_Sq (f : URingSq →+* F) :
    PowerSeries.map f (a6Series URingSq) = a6Series F := by
  ext n
  rw [PowerSeries.coeff_map]
  exact map_a6Series_coeff_Sq f n

noncomputable def cSq : URingSq := algebraMap LPoly2 URingSq varC

lemma isUnit_algebraMap_of_mul_eq_denomSq (a b : LPoly2)
    (h : denomSq = a * b) : IsUnit (algebraMap LPoly2 URingSq a) := by
  have hd : IsUnit (algebraMap LPoly2 URingSq denomSq) :=
    IsLocalization.Away.algebraMap_isUnit denomSq
  have hd' : IsUnit (algebraMap LPoly2 URingSq (a * b)) := by
    rw [← h]; exact hd
  rw [map_mul] at hd'
  exact isUnit_of_mul_isUnit_left hd'

lemma cSq_isUnit : IsUnit cSq :=
  isUnit_algebraMap_of_mul_eq_denomSq varC ((1 - varC) * (1 - varC ^ 2))
    (by rw [denomSq]; ring)

lemma isUnit_one_sub_cSq : IsUnit (1 - cSq) := by
  have h := isUnit_algebraMap_of_mul_eq_denomSq (1 - varC)
    (varC * (1 - varC ^ 2)) (by rw [denomSq]; ring)
  simpa [cSq] using h

lemma isUnit_one_sub_cSq_sq : IsUnit (1 - cSq * cSq) := by
  have h := isUnit_algebraMap_of_mul_eq_denomSq (1 - varC ^ 2)
    (varC * (1 - varC)) (by rw [denomSq]; ring)
  simpa [cSq, map_pow, pow_two] using h

noncomputable def evalArcSq (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) : URingSq →+* ℂ := by
  have h := arc_denom_conditions hc hd
  exact evalLSq ℂ c d h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.1

@[simp] lemma evalArcSq_cSq (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    evalArcSq c d hc hd cSq = c := by
  have h := arc_denom_conditions hc hd
  unfold evalArcSq cSq
  exact evalLSq_varC ℂ c d h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.1

noncomputable def UDblLeft : PowerSeries URingSq :=
  XSeries URingSq (cSq * cSq) *
    (PowerSeries.C 4 * ((XSeries URingSq cSq * XSeries URingSq cSq) * XSeries URingSq cSq) +
      XSeries URingSq cSq * XSeries URingSq cSq +
      (PowerSeries.C 4 * a4Series URingSq) * XSeries URingSq cSq +
      PowerSeries.C 4 * a6Series URingSq)

noncomputable def UDblRight : PowerSeries URingSq :=
  (((XSeries URingSq cSq * XSeries URingSq cSq) * XSeries URingSq cSq) * XSeries URingSq cSq -
    (PowerSeries.C 2 * a4Series URingSq) * (XSeries URingSq cSq * XSeries URingSq cSq) -
    (PowerSeries.C 8 * a6Series URingSq) * XSeries URingSq cSq -
    (a6Series URingSq - a4Series URingSq * a4Series URingSq))

lemma map_UDblLeft (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArcSq c d hc hd) UDblLeft =
      XSeries ℂ (c * c) *
        (PowerSeries.C 4 * ((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) +
          XSeries ℂ c * XSeries ℂ c +
          (PowerSeries.C 4 * a4Series ℂ) * XSeries ℂ c +
          PowerSeries.C 4 * a6Series ℂ) := by
  have h1 := map_XSeries_Sq (f := evalArcSq c d hc hd) (u := cSq)
    cSq_isUnit isUnit_one_sub_cSq
  have h2 := map_XSeries_Sq (f := evalArcSq c d hc hd) (u := cSq * cSq)
    (cSq_isUnit.mul cSq_isUnit) isUnit_one_sub_cSq_sq
  simp only [UDblLeft, map_add, map_mul, evalArcSq_cSq, h1, h2,
    map_a4Series_Sq, map_a6Series_Sq, map_ofNat]

lemma map_UDblRight (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) :
    PowerSeries.map (evalArcSq c d hc hd) UDblRight =
      (((XSeries ℂ c * XSeries ℂ c) * XSeries ℂ c) * XSeries ℂ c -
        (PowerSeries.C 2 * a4Series ℂ) * (XSeries ℂ c * XSeries ℂ c) -
        (PowerSeries.C 8 * a6Series ℂ) * XSeries ℂ c -
        (a6Series ℂ - a4Series ℂ * a4Series ℂ)) := by
  have h1 := map_XSeries_Sq (f := evalArcSq c d hc hd) (u := cSq)
    cSq_isUnit isUnit_one_sub_cSq
  simp only [UDblRight, map_mul, map_sub, evalArcSq_cSq, h1,
    map_a4Series_Sq, map_a6Series_Sq, map_ofNat]



lemma exists_mem_arc2 : ∃ d : ℂ, d ∈ arc2 := by
  refine ⟨Complex.exp (((Real.pi + Real.pi / 4 : ℝ) : ℂ) * Complex.I), ?_⟩
  refine ⟨Real.pi + Real.pi / 4, by linarith [Real.pi_pos], ?_, rfl⟩
  nlinarith [Real.pi_pos]

lemma arc1_one_sub_sq_ne_zero {c : ℂ} (hc : c ∈ arc1) : 1 - c ^ 2 ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_mem_arc2
  exact (arc_denom_conditions hc hd).2.2.2.2.2.2.1

lemma UDbl_eq : UDblLeft = UDblRight := by
  ext n
  rw [← sub_eq_zero, ← map_sub]
  apply URingSq_eq_zero_of_eval_eq_zero (F := ℂ)
    (S1 := arc1) (S2 := arc2) arc1_infinite arc2_infinite
    (fun x hx => arc1_ne_zero hx) (fun x hx => arc2_ne_zero hx)
    (fun x hx => arc1_ne_one hx) (fun x hx => arc1_one_sub_sq_ne_zero hx)
  intro c hc d hd
  have hmap : PowerSeries.map (evalArcSq c d hc hd) (UDblLeft - UDblRight) = 0 := by
    rw [map_sub, map_UDblLeft, map_UDblRight]
    have hceq := complex_dbl_QPower hc
    simpa using sub_eq_zero.mpr hceq
  have hcoef := congrArg (fun p : PowerSeries ℂ => p.coeff n) hmap
  rw [PowerSeries.coeff_map] at hcoef
  simpa [evalArcSq] using hcoef


end UniversalDbl

end AnalyticCertificate

end ModularCurve.TateX

end

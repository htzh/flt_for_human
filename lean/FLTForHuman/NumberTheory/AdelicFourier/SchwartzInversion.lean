/-
The adèlic Schwartz inversion: `𝓕 (𝓕 f) = c · f (-·)` for `f` in the Bruhat–Schwartz space.

This is the Fourier node's inversion theorem on `schwartzBruhat`: for a global additive
character `ψ` and an additive Haar measure `μ` on the adeles,

`fourierIntegral ψ μ (fourierIntegral ψ μ f) x = ((μ (adelicBox F)).toReal : ℂ) ^ 2 * f (-x)`.

It is proved in three stages, in the pin's order:

1. the pure-tensor case, for a character whose archimedean component is the trace character
   (`…_of_mem_pureTensorSet_of_apply_eq_fourierChar_trace`), where the archimedean and
   finite-adele inversions are multiplied;
2. the pure-tensor case for an arbitrary global character (`…_of_mem_pureTensorSet`), by
   twisting `ψ` by a scalar so that its archimedean component becomes the trace character and
   transporting along `fourierIntegral_comp_mul_left`;
3. the general case (`fourierIntegral_fourierIntegral_eq`), by `schwartzBruhat_induction`.

## The seam

The three headlines are public and stated exactly as the pin states them.  There is no other
declaration in the module.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq.lean>

spec-pin: Theorems/Thm_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet_of_apply_eq_fourierChar_trace.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet_of_apply_eq_fourierChar_trace.lean
spec-pin: Theorems/Thm_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet.lean
spec-pin: Theorems/Thm_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_fourierIntegral_fourierIntegral_eq.lean
-/
module

public import FLTForHuman.NumberTheory.AdelicFourier
public import FLTForHuman.NumberTheory.AdelicFourier.SchwartzClosure
public import FLTForHuman.NumberTheory.AdelicFourier.FourierInversion
public import FLTForHuman.NumberTheory.AdelicFourier.Transform
public import FLTForHuman.NumberTheory.AdelicFourier.Space
public import FLTForHuman.NumberTheory.AdelicFourier.NonzeroTrace
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicModulus
public import FLTForHuman.NumberTheory.NumberField.GlobalAddChar.Circle
public import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
public import FLTForHuman.Analysis.Fourier.VectorIntegralFlip
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

open NumberField NumberField.AdelicFourier NumberField.AdelicBox AutomorphicForm IsDedekindDomain
  MeasureTheory
open scoped Classical FourierTransform nonZeroDivisors

noncomputable section

namespace NumberField.AdelicFourier

theorem fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet_of_apply_eq_fourierChar_trace
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    (hψ_inf : ∀ x : InfiniteAdeleRing F,
        ψ (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ))
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ pureTensorSet F) (x : AdeleRing (𝓞 F) F) :
    fourierIntegral ψ μ (fourierIntegral ψ μ f) x
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ) ^ 2 * f (-x) := by
  classical
  obtain ⟨g, h, hlc, hcs, rfl⟩ := hf
  let : MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _
  have : BorelSpace (FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  let ν : MeasureTheory.Measure (FiniteAdeleRing (𝓞 F) F) := MeasureTheory.Measure.addHaar
  have : ν.IsAddHaarMeasure := inferInstance
  have hψu : ∀ y, ‖ψ y‖ = 1 := norm_apply_eq_one_of_isGlobalAddChar F hψ

  let V := mixedEmbedding.mixedSpace F
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let Bt : LinearMap.BilinForm ℝ V := Algebra.traceForm ℝ V
  have hBt : Bt.Nondegenerate := mixedEmbedding.traceForm_mixedSpace_nondegenerate F
  have hflip : Bt.flip = Bt := by
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    show Algebra.trace ℝ V (w * v) = Algebra.trace ℝ V (v * w)
    rw [mul_comm]

  let ψf : AddChar (FiniteAdeleRing (𝓞 F) F) ℂ :=
    ψ.compAddMonoidHom (AddMonoidHom.inr (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  let ψV : AddChar V ℂ :=
    ψ.compAddMonoidHom ((AddMonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).comp
      e.symm.toAddMonoidHom)
  have hψV_apply : ∀ v : V, ψV v = ψ (e.symm v, 0) := fun v => rfl

  have hglue : ∀ (g' : SchwartzMap V ℂ) (w' : V),
      fourierIntegral ψV MeasureTheory.volume (g' : V → ℂ) w'
        = VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume Bt g' w' := by
    intro g' w'
    rw [fourierIntegral_def]
    show _ = ∫ v, 𝐞 (-(Bt v w')) • g' v
    congr 1; funext v
    rw [Circle.smul_def, smul_eq_mul, hψV_apply, hψ_inf, RingEquiv.apply_symm_apply, map_neg]
    rfl

  obtain ⟨g₁, hg₁⟩ := SchwartzMap.exists_coe_eq_vectorFourierIntegral
    (MeasureTheory.volume : MeasureTheory.Measure V) Bt hBt g
  have hh₁ := isLocallyConstant_and_hasCompactSupport_fourierIntegral_finiteAdeleRing F ν hψ hψ_inf hlc hcs

  have hν0 : ν (integralFiniteAdeles (𝓞 F) F) ≠ 0 :=
    (isOpen_integralFiniteAdeles F).measure_ne_zero ν ⟨0, fun v => (v.adicCompletionIntegers F).zero_mem⟩
  have hνtop : ν (integralFiniteAdeles (𝓞 F) F) ≠ ⊤ := (isCompact_integralFiniteAdeles F).measure_lt_top.ne
  have hνreal : (ν (integralFiniteAdeles (𝓞 F) F)).toReal ≠ 0 := (ENNReal.toReal_pos hν0 hνtop).ne'
  have hcovΛ : 0 < ZLattice.covolume (mixedEmbedding.integerLattice F) MeasureTheory.volume :=
    ZLattice.covolume_pos _ _

  have hFD : MeasureTheory.volume.real (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F))
      = ZLattice.covolume (mixedEmbedding.integerLattice F) MeasureTheory.volume :=
    (ZLattice.covolume_eq_measure_fundamentalDomain _ _ (mixedEmbedding.fundamentalDomain_integerLattice F)).symm
  have hdet : (Matrix.of fun i j => Bt (mixedEmbedding.latticeBasis F i) (mixedEmbedding.latticeBasis F j)).det
      = (NumberField.discr F : ℝ) := by
    have hM : (Matrix.of fun i j => Bt (mixedEmbedding.latticeBasis F i) (mixedEmbedding.latticeBasis F j))
        = (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ (integralBasis F)) := by
      ext i j
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, mixedEmbedding.latticeBasis_apply, eq_ratCast]
      show Algebra.trace ℝ V (mixedEmbedding F _ * mixedEmbedding F _) = _
      rw [← map_mul, mixedEmbedding.trace_mixedEmbedding]
    rw [hM, ← RingHom.map_det, ← Algebra.discr_def, ← NumberField.coe_discr, eq_ratCast]
    push_cast
    rfl
  have hdiff : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℝ) = |(NumberField.discr F : ℝ)| := by
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
  have hdisc : (NumberField.discr F : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero F

  have harch : ∀ v : V, VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume Bt
        (VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume Bt g) v
      = ((ZLattice.covolume (mixedEmbedding.integerLattice F) MeasureTheory.volume ^ 2
          / (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℝ) : ℝ) : ℂ) * g (-v) := by
    intro v
    have := VectorFourier.fourierIntegral_flip_fourierIntegral_eq
      (MeasureTheory.volume : MeasureTheory.Measure V) Bt hBt (mixedEmbedding.latticeBasis F) g v
    rw [hflip, hFD, hdet, ← hdiff] at this
    exact this

  have hfin : ∀ y, fourierIntegral ψf ν (fourierIntegral ψf ν h) y
      = ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * ((ν (integralFiniteAdeles (𝓞 F) F)).toReal : ℂ) ^ 2)
        * h (-y) :=
    fun y => fourierIntegral_fourierIntegral_finiteAdeleRing_eq F ν hψ hψ_inf hlc hcs y

  let C : ℂ := ((μ (adelicBox F)).toReal : ℂ) /
      ((ZLattice.covolume (mixedEmbedding.integerLattice F) MeasureTheory.volume : ℂ)
        * ((ν (integralFiniteAdeles (𝓞 F) F)).toReal : ℂ))
  have hinner : fourierIntegral ψ μ (fun x => g (e x.1) * h x.2)
      = C • fun w => g₁ (e w.1) * fourierIntegral ψf ν h w.2 := by
    funext w
    rw [fourierIntegral_pureTensor_eq F μ ν ψ g h w, Pi.smul_apply, smul_eq_mul,
      hglue g, ← hg₁]
    simp only [C]
    ring

  have hpt₂ := fourierIntegral_pureTensor_eq F μ ν ψ g₁ (fourierIntegral ψf ν h) x
  simp only [e, ψf, ψV] at hpt₂ hinner hglue harch hfin hψV_apply ⊢
  rw [hinner, fourierIntegral_smul, Pi.smul_apply, smul_eq_mul, hpt₂, hglue g₁, hg₁, harch, hfin]

  rw [show ((-x : AdeleRing (𝓞 F) F)).1 = -x.1 from rfl,
    show ((-x : AdeleRing (𝓞 F) F)).2 = -x.2 from rfl,
    map_neg (InfiniteAdeleRing.ringEquiv_mixedSpace F)]

  have hN : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) ≠ 0 := by
    have : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℝ) ≠ 0 := by rw [hdiff]; exact abs_ne_zero.mpr hdisc
    exact_mod_cast this
  have hcovC : (ZLattice.covolume (mixedEmbedding.integerLattice F) MeasureTheory.volume : ℂ) ≠ 0 := by
    exact_mod_cast hcovΛ.ne'
  have hνC : ((ν (integralFiniteAdeles (𝓞 F) F)).toReal : ℂ) ≠ 0 := by exact_mod_cast hνreal
  simp only [C]
  push_cast
  field_simp
  try ring

theorem fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ pureTensorSet F) (x : AdeleRing (𝓞 F) F) :
    fourierIntegral ψ μ (fourierIntegral ψ μ f) x
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ) ^ 2 * f (-x) := by
  obtain ⟨a, ha0, ha⟩ :=
    exists_ne_zero_apply_eq_fourierChar_trace_of_isGlobalAddChar F hψ
  let ψ' : AddChar (AdeleRing (𝓞 F) F) ℂ :=
    ψ.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap F (AdeleRing (𝓞 F) F) a))
  have hψ'_apply : ∀ y, ψ' y = ψ (algebraMap F (AdeleRing (𝓞 F) F) a * y) := fun y => rfl
  have hψ' : IsGlobalAddChar F ψ' := by
    refine ⟨?_, ?_, ?_⟩
    · intro ξ
      show ψ (algebraMap F (AdeleRing (𝓞 F) F) a * algebraMap F (AdeleRing (𝓞 F) F) ξ) = 1
      rw [← map_mul]
      exact hψ.principalInvariant (a * ξ)
    · show Continuous fun y => ψ (algebraMap F (AdeleRing (𝓞 F) F) a * y)
      exact hψ.continuous.comp (continuous_const.mul continuous_id)
    · intro h1
      apply hψ.nontrivial
      ext z
      have hz := DFunLike.congr_fun h1 (algebraMap F (AdeleRing (𝓞 F) F) a⁻¹ * z)
      rw [hψ'_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul] at hz
      rw [hz, AddChar.one_apply, AddChar.one_apply]
  have hψ'_inf : ∀ y : InfiniteAdeleRing F,
      ψ' (y, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y)) : ℂ) := by
    intro y
    -- `AdeleRing` is a `def` to a product, so a bare tuple is *not* adele-typed under
    -- instance-transparency; `mkInf` pins the type (same device as `SchwartzClosure.lean:271`).
    let mkInf : InfiniteAdeleRing F → AdeleRing (𝓞 F) F := fun z => (z, 0)
    have harg : (algebraMap F (AdeleRing (𝓞 F) F) a) * mkInf y
        = mkInf (algebraMap F (InfiniteAdeleRing F) a * y) := Prod.ext rfl (mul_zero _)
    calc ψ' (y, 0)
        = ψ ((algebraMap F (AdeleRing (𝓞 F) F) a) * mkInf y) := rfl
      _ = ψ (mkInf (algebraMap F (InfiniteAdeleRing F) a * y)) := by rw [harg]
      _ = _ := ha y

  have hI := fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet_of_apply_eq_fourierChar_trace
    F μ hψ' hψ'_inf hf x

  have hFI : ∀ (H : AdeleRing (𝓞 F) F → ℂ) (w : AdeleRing (𝓞 F) F),
      fourierIntegral ψ' μ H w = fourierIntegral ψ μ H (algebraMap F (AdeleRing (𝓞 F) F) a * w) := by
    intro H w
    simp only [fourierIntegral_def, hψ'_apply]
    congr 1 with v
    congr 2
    ring
  have hFI' : fourierIntegral ψ' μ f = fun v => fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) a * v) :=
    funext (hFI f)

  let u : (AdeleRing (𝓞 F) F)ˣ := Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom (Units.mk0 a ha0)
  have hu : (u : AdeleRing (𝓞 F) F) = algebraMap F (AdeleRing (𝓞 F) F) a := rfl
  have hPF : MeasureTheory.distribHaarChar (AdeleRing (𝓞 F) F) u = 1 :=
    NumberField.AdeleRing.distribHaarChar_algebraMap F (Units.mk0 a ha0)
  have hdil := fourierIntegral_comp_mul_left F μ ψ (fourierIntegral ψ μ f) u
    ((u : AdeleRing (𝓞 F) F) * x)
  rw [hFI, hFI', ← hu, hdil, hPF, ← mul_assoc, Units.inv_mul, one_mul] at hI
  simpa using hI

namespace SchwartzInversion

/-- The pin's `fourierIntegral_fourierIntegral_eq`: inversion for the Bruhat–Schwartz space.

FR-0356 note: the port's `NumberField.AdelicFourier.fourierIntegral_fourierIntegral_eq`
(`NumberTheory/AdelicFourier/FourierInversion.lean:417`) is a *different theorem* — inversion for a
locally constant compactly supported function on the finite adeles — so the pin's theorem cannot be
declared at that unqualified name and lives in this namespace. -/
theorem fourierIntegral_fourierIntegral_eq (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F) (x : AdeleRing (𝓞 F) F) :
    fourierIntegral ψ μ (fourierIntegral ψ μ f) x
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ) ^ 2 * f (-x) := by
  have hψu : ∀ y, ‖ψ y‖ = 1 := norm_apply_eq_one_of_isGlobalAddChar F hψ
  have hInt : ∀ {g : AdeleRing (𝓞 F) F → ℂ} (_ : g ∈ schwartzBruhat F) (w : AdeleRing (𝓞 F) F),
      MeasureTheory.Integrable (fun v => ψ (-(v * w)) * g v) μ := by
    intro g hg w
    have h1 : MeasureTheory.Integrable g μ := integrable_of_mem_schwartzBruhat F μ hg
    refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((hψ.continuous.comp ((continuous_id.mul continuous_const).neg)).aestronglyMeasurable).mul
        h1.aestronglyMeasurable
    · rw [norm_mul, hψu, one_mul]

  have hadd : ∀ {g₁ g₂ : AdeleRing (𝓞 F) F → ℂ}, g₁ ∈ schwartzBruhat F → g₂ ∈ schwartzBruhat F →
      fourierIntegral ψ μ (g₁ + g₂) = fourierIntegral ψ μ g₁ + fourierIntegral ψ μ g₂ := by
    intro g₁ g₂ h₁ h₂
    funext w
    rw [Pi.add_apply, fourierIntegral_add ψ μ w (hInt h₁ w) (hInt h₂ w)]

  revert x
  refine schwartzBruhat_induction (p := fun g _ => ∀ x, fourierIntegral ψ μ (fourierIntegral ψ μ g) x
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ) ^ 2 * g (-x)) ?_ ?_ ?_ ?_ hf
  ·
    intro g hg x
    exact fourierIntegral_fourierIntegral_eq_of_mem_pureTensorSet F μ hψ hg x
  ·
    intro x
    rw [fourierIntegral_zero, fourierIntegral_zero]
    simp
  ·
    intro g₁ g₂ h₁ h₂ ih₁ ih₂ x
    have h₁' := fourierIntegral_mem_schwartzBruhat F μ hψ h₁
    have h₂' := fourierIntegral_mem_schwartzBruhat F μ hψ h₂
    rw [hadd h₁ h₂, hadd h₁' h₂', Pi.add_apply, ih₁ x, ih₂ x, Pi.add_apply]
    ring
  ·
    intro c g hg ih x
    rw [fourierIntegral_smul, fourierIntegral_smul, Pi.smul_apply, ih x, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

end SchwartzInversion

end NumberField.AdelicFourier

end

/-
Growth of the right convolution, and the Whittaker coefficient at `diagOne`.

Two rows. The first is the polynomial growth bound the whole automorphic side uses: for a cuspidal
automorphic function `φ` and a factorizable test function `f`, the right convolution grows at most
like a fixed power of `max (‖det g‖) (‖det g‖⁻¹)`. The second is its Whittaker consumer: along a
maximal compact element `k` and a diagonal `diagOne a` with `a` having trivial finite part, the
Whittaker coefficient of `rightConv φ f` at `diagOne a * k` is bounded by a constant times
`‖a‖ ^ (w₀ / 2)` times the inverse `w`-th power of the archimedean component `a w` at any one
infinite place, for every `w` and every `m` — the decay in the archimedean direction that the
Euler-product argument needs.

## The rows

* `AutomorphicForm.exists_norm_rightConv_le_mul_max_ideleNorm_det_pow` — 227 pin `S_` lines.
* `AutomorphicForm.exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg` — 1,396 pin `S_` lines.

The second row is the last big analytic row of the automorphic side. Its proof rewrites the
Whittaker coefficient as a full derivative expansion along the unipotent subgroup (`Lop`, `fT`,
`coeff`, `xs`), bounds the expansion term by term, and reads off the decay at one infinite place.
Its engine repeats the `diagOne` and archimedean-factor decompositions already developed for the
Whittaker coefficient at `diagOne`, and the first row is its growth input.

## Port deltas

The engine is the two pin `S_` files' own, at the pin's names. The pin's root namespaces
`ArchLarge`, `Ws20` (rectified to `RightConvGrowth`, with `MG0` → `Invariance`) are homed under
`AutomorphicForm`, as the port homes `KUNIFPlace`/`KUNIFAdelic` (`Adelic/WhittakerDiagOne.lean`).
`EvalCoords`, `KUNIFPlace`, `KUNIFAdelic` and the five `KUNIFCut` helpers of that module are
imported, not restated, as are `AutomorphicForm.{MS,eA,rightConv_…}`, `eA_symm_apply_of_isReal`/
`_of_isComplex` (`WhittakerNormBound.lean`), `UnipotentPoint.unipotentGL2_algebraMap_eq_globalPoints`
(`WhittakerSystem.lean`), `globalPoints_scalar` and `NumberField.TateGlobal.exists_arch_norm_eq`.
The pin's `set_option linter.unusedSectionVars false` is replaced by declaration-scoped
`omit [NumberField K] in` on the three `vR`/`vC` lemmas that do not use it; `include` is kept where
the pin's proof consumes a hypothesis its statement does not mention (`perplace`).

Three pieces of API drift against the pin: `Finset.prod_le_prod` in v4.34 takes no nonnegativity
side condition and `ℝ` is not `MulLeftMono`, so the normwise product bound is
`Finset.prod_le_prod₀` (`norm_coeff_le`); `AdeleRing` is a `def` here rather than a reducible
`abbrev`, so `orbit_identity` supplies `unipotentGL2_comm`'s `X` with an explicit
`show AdeleRing … from (…, 0)` ascription (the pin rewrites bare); and `unipotentGL2`'s implicit
`R` needs the pin's `(R := AdeleRing (𝓞 K) K)` at each mixed-space argument.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_norm_rightConv_le_mul_max_ideleNorm_det_pow.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg.lean>

spec-pin: Theorems/Thm_AutomorphicForm_exists_norm_rightConv_le_mul_max_ideleNorm_det_pow.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_norm_rightConv_le_mul_max_ideleNorm_det_pow.lean
spec-pin: Theorems/Thm_AutomorphicForm_exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvDerivatives
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOne
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerNormBound
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerSystem
public import FLTForHuman.NumberTheory.NumberField.StandardAddCharTrace
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.IdeleNormValues
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.NormExponent
public import FLTForHuman.NumberTheory.NumberField.TateGlobalNormSection
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal NumberField.AdelicVolume
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

noncomputable section

namespace AutomorphicForm

namespace RightConvGrowth
namespace CentralHalf

variable {F : Type} [Field F] [NumberField F]

theorem det_centralScalar_mul (z : (AdeleRing (𝓞 F) F)ˣ) (g : AdelicGL2 (𝓞 F) F) :
    Matrix.GeneralLinearGroup.det (centralScalar (𝓞 F) F z * g) = z * z * Matrix.GeneralLinearGroup.det g := by
  rw [map_mul]
  congr 1
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, centralScalar_apply_eq,
    centralScalar_apply_eq, centralScalar_apply_ne (F := F) z (show (0 : Fin 2) ≠ 1 by decide), Units.val_mul]
  ring

theorem rpow_le_max_pow_ceil {a : ℝ} (ha : 0 < a) (y : ℝ) :
    a ^ y ≤ max a a⁻¹ ^ ⌈|y|⌉₊ := by
  have hm1 : 1 ≤ max a a⁻¹ := by
    rcases le_or_gt 1 a with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ ha).mpr h.le).trans (le_max_right _ _)
  have h1 : a ^ y ≤ max a a⁻¹ ^ |y| := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      exact Real.rpow_le_rpow ha.le (le_max_left _ _) hy
    · rw [abs_of_neg hy]
      have : a ^ y = a⁻¹ ^ (-y) := by rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      rw [this]
      exact Real.rpow_le_rpow (inv_nonneg.mpr ha.le) (le_max_right _ _) (neg_nonneg.mpr hy.le)
  calc a ^ y ≤ max a a⁻¹ ^ |y| := h1
    _ ≤ max a a⁻¹ ^ ((⌈|y|⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil _)
    _ = max a a⁻¹ ^ ⌈|y|⌉₊ := Real.rpow_natCast _ _

end CentralHalf

theorem norm_le_mul_max_pow_of_central (F : Type) [Field F] [NumberField F]
    (G : AdelicGL2 (𝓞 F) F → ℂ) (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (t : ℝ)
    (hχ : ∀ z : (AdeleRing (𝓞 F) F)ˣ, ‖((χ z : ℂˣ) : ℂ)‖ = ideleNorm F z ^ t)
    (hG : ∀ (z : (AdeleRing (𝓞 F) F)ˣ) (g : AdelicGL2 (𝓞 F) F),
      G (centralScalar (𝓞 F) F z * g) = ((χ z : ℂˣ) : ℂ) * G g)
    (Mb : ℝ)
    (hMb : ∀ g : AdelicGL2 (𝓞 F) F,
      ideleNorm F (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc (1 : ℝ) 1 → ‖G g‖ ≤ Mb) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ g : AdelicGL2 (𝓞 F) F,
      ‖G g‖ ≤ C * max (ideleNorm F (Matrix.GeneralLinearGroup.det g))
        (ideleNorm F (Matrix.GeneralLinearGroup.det g))⁻¹ ^ M := by
  obtain ⟨s, -, hs, -⟩ := NumberField.TateGlobal.exists_continuous_monoidHom_ideleNorm_apply_eq F
  refine ⟨max Mb 0, ⌈|t / 2|⌉₊, fun g => ?_⟩
  set a : ℝ := ideleNorm F (Matrix.GeneralLinearGroup.det g) with ha_def
  have ha : 0 < a := ideleNorm_pos _

  set ρ : ℝ := a ^ (-(1 / 2 : ℝ)) with hρ_def
  have hρ : 0 < ρ := Real.rpow_pos_of_pos ha _
  set r : ℝ≥0ˣ := Units.mk0 (⟨ρ, hρ.le⟩ : ℝ≥0)
    (NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨ρ, hρ.le⟩ : ℝ≥0) : ℝ) from hρ)).ne' with hr_def
  have hr : ((r : ℝ≥0) : ℝ) = ρ := rfl
  set z : (AdeleRing (𝓞 F) F)ˣ := s r with hz_def
  have hz : ideleNorm F z = ρ := by rw [hz_def, hs, hr]
  have hρρ : ρ * ρ * a = 1 := by
    rw [hρ_def, ← Real.rpow_add ha, ← Real.rpow_add_one ha.ne']
    norm_num

  have hdet : ideleNorm F (Matrix.GeneralLinearGroup.det (centralScalar (𝓞 F) F z * g)) = 1 := by
    rw [CentralHalf.det_centralScalar_mul, ideleNorm_mul, ideleNorm_mul, hz, ← ha_def, hρρ]
  have hb : ‖G (centralScalar (𝓞 F) F z * g)‖ ≤ Mb := hMb _ ⟨hdet.symm.le, hdet.le⟩

  have hρt : 0 < ρ ^ t := Real.rpow_pos_of_pos hρ t
  have hGg : ‖G g‖ ≤ Mb * a ^ (t / 2) := by
    have e : ‖G (centralScalar (𝓞 F) F z * g)‖ = ρ ^ t * ‖G g‖ := by rw [hG, norm_mul, hχ, hz]
    have h1 : ‖G g‖ ≤ Mb / ρ ^ t := by rw [le_div_iff₀ hρt, mul_comm, ← e]; exact hb
    have h2 : (ρ ^ t)⁻¹ = a ^ (t / 2) := by
      rw [← Real.rpow_neg hρ.le, hρ_def, ← Real.rpow_mul ha.le]
      congr 1; ring
    rwa [div_eq_mul_inv, h2] at h1

  have hmax : a ^ (t / 2) ≤ max a a⁻¹ ^ ⌈|t / 2|⌉₊ := CentralHalf.rpow_le_max_pow_ceil ha _
  have hpow_nonneg : 0 ≤ max a a⁻¹ ^ ⌈|t / 2|⌉₊ := pow_nonneg (ha.le.trans (le_max_left _ _)) _
  calc ‖G g‖ ≤ Mb * a ^ (t / 2) := hGg
    _ ≤ max Mb 0 * a ^ (t / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.le _)
    _ ≤ max Mb 0 * max a a⁻¹ ^ ⌈|t / 2|⌉₊ := mul_le_mul_of_nonneg_left hmax (le_max_right _ _)

namespace Invariance

variable (F : Type) [Field F] [NumberField F]

theorem rightConv_const_mul (c : ℂ) (φ f : AdelicGL2 (𝓞 F) F → ℂ) (g : AdelicGL2 (𝓞 F) F) :
    rightConv F (fun x => c * φ x) f g = c * rightConv F φ f g := by
  simp only [rightConv]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem det_centralScalar (z : (AdeleRing (𝓞 F) F)ˣ) :
    Matrix.GeneralLinearGroup.det (centralScalar (𝓞 F) F z) = z * z := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, centralScalar_apply_eq,
    centralScalar_apply_eq, centralScalar_apply_ne (F := F) z (show (0 : Fin 2) ≠ 1 by decide), Units.val_mul]
  ring

theorem continuous_centralScalar :
    Continuous (fun z : (AdeleRing (𝓞 F) F)ˣ => centralScalar (𝓞 F) F z) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_pi fun _ : Fin 2 => Units.continuous_val).matrix_diagonal).congr
      fun z => (centralScalar_val (F := F) z).symm
  · refine ((continuous_pi fun _ : Fin 2 => Units.continuous_coe_inv).matrix_diagonal).congr fun z => ?_
    show Matrix.diagonal (fun _ : Fin 2 => ((z⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F))
      = (((centralScalar (𝓞 F) F z)⁻¹ : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F))
    rw [← map_inv, centralScalar_val]

theorem centralScalar_unitsMap_algebraMap (u : Fˣ) :
    centralScalar (𝓞 F) F (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F) u)
      = globalPoints (𝓞 F) F (Matrix.GeneralLinearGroup.scalar (Fin 2) u) :=
  (globalPoints_scalar F u).symm

end Invariance

theorem solution
    (F : Type) [Field F] [NumberField F]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : IsCuspAutomorphicFnAt F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ g : AdelicGL2 (𝓞 F) F,
      ‖rightConv F φ f g‖ ≤ C * max (ideleNorm F (Matrix.GeneralLinearGroup.det g))
        (ideleNorm F (Matrix.GeneralLinearGroup.det g))⁻¹ ^ M := by
  classical
  have hφ' := hφ
  obtain ⟨⟨⟨hleft, hcentral⟩, -⟩, -⟩ := hφ'
  have hZ : ∀ x : (AdeleRing (𝓞 F) F)ˣ, x ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z := fun x => by
    rw [productionPinsOf_Z]; exact Subgroup.mem_top x

  have hGleft : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) F) (g : AdelicGL2 (𝓞 F) F),
      rightConv F φ f (globalPoints (𝓞 F) F γ * g) = rightConv F φ f g := by
    intro γ g
    rw [← rightConv_comp_mul_left]
    have h1 : (fun x => φ (globalPoints (𝓞 F) F γ * x)) = φ := funext fun x => hleft γ x
    rw [h1]
  let ι : (AdeleRing (𝓞 F) F)ˣ →* ↥((productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z) :=
    { toFun := fun z => ⟨z, hZ z⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ := ξ.comp ι
  have hGcent : ∀ (z : (AdeleRing (𝓞 F) F)ˣ) (g : AdelicGL2 (𝓞 F) F),
      rightConv F φ f (centralScalar (𝓞 F) F z * g) = ((χ z : ℂˣ) : ℂ) * rightConv F φ f g := by
    intro z g
    rw [← rightConv_comp_mul_left]
    have h1 : (fun x => φ (centralScalar (𝓞 F) F z * x)) = fun x => ((χ z : ℂˣ) : ℂ) * φ x :=
      funext fun x => hcentral ⟨z, hZ z⟩ x
    rw [h1, Invariance.rightConv_const_mul]

  by_cases h0 : ∀ g : AdelicGL2 (𝓞 F) F, rightConv F φ f g = 0
  · exact ⟨0, 0, fun g => by simp [h0 g]⟩
  push Not at h0
  obtain ⟨g₁, hg₁⟩ := h0

  have hGcont : Continuous (rightConv F φ f) :=
    (AutomorphicForm.continuous_rightConv_and_contDiff_of_isFactorizableTestFn F φ hcont f hf).1
  have hχval : ∀ z : (AdeleRing (𝓞 F) F)ˣ,
      ((χ z : ℂˣ) : ℂ) = rightConv F φ f (centralScalar (𝓞 F) F z * g₁) * (rightConv F φ f g₁)⁻¹ := by
    intro z
    rw [hGcent z g₁, mul_inv_cancel_right₀ hg₁]
  have hc1 : Continuous fun z : (AdeleRing (𝓞 F) F)ˣ => ((χ z : ℂˣ) : ℂ) := by
    have h2 : (fun z : (AdeleRing (𝓞 F) F)ˣ => ((χ z : ℂˣ) : ℂ)) =
        fun z => rightConv F φ f (centralScalar (𝓞 F) F z * g₁) * (rightConv F φ f g₁)⁻¹ := funext hχval
    rw [h2]
    exact (hGcont.comp ((Invariance.continuous_centralScalar F).mul continuous_const)).mul continuous_const
  have hχc : Continuous χ := by
    refine Units.continuous_iff.2 ⟨hc1, ?_⟩
    have h3 : (fun z : (AdeleRing (𝓞 F) F)ˣ => (((χ z)⁻¹ : ℂˣ) : ℂ)) = fun z => ((χ z : ℂˣ) : ℂ)⁻¹ :=
      funext fun z => Units.val_inv_eq_inv_val _
    rw [h3]
    exact hc1.inv₀ fun z => (χ z).ne_zero

  have hχ1 : IsIdeleClassChar (𝓞 F) F χ := by
    intro v
    have h := hGcent (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F) v) g₁
    rw [Invariance.centralScalar_unitsMap_algebraMap F, hGleft] at h
    have h2 : ((χ (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F) v) : ℂˣ) : ℂ) = 1 := by
      have h4 := h.symm
      rw [mul_comm] at h4
      exact (mul_right_inj' hg₁).mp (h4.trans (mul_one _).symm)
    exact Units.val_eq_one.mp h2
  obtain ⟨t, ht⟩ := NumberField.TateGlobal.exists_norm_apply_eq_ideleNorm_rpow F χ hχ1 hχc
  obtain ⟨Mb, hMb⟩ := AutomorphicForm.exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc
    F c u d₁ d₂ T hd hcov ξ φ hφ hcont f hf 1 1 one_pos
  exact norm_le_mul_max_pow_of_central F (rightConv F φ f) χ t ht hGcent Mb hMb

end RightConvGrowth

end AutomorphicForm

-- AutomorphicForm_exists_norm_rightConv_le_mul_max_ideleNorm_det_pow
theorem AutomorphicForm.exists_norm_rightConv_le_mul_max_ideleNorm_det_pow
    (F : Type) [Field F] [NumberField F]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : IsCuspAutomorphicFnAt F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ g : AdelicGL2 (𝓞 F) F,
      ‖rightConv F φ f g‖ ≤ C * max (ideleNorm F (Matrix.GeneralLinearGroup.det g))
        (ideleNorm F (Matrix.GeneralLinearGroup.det g))⁻¹ ^ M := by
  exact RightConvGrowth.solution F c u d₁ d₂ T hd hcov ξ φ hφ hcont f hf

namespace AutomorphicForm

namespace ArchLarge

open scoped Classical
open NumberField NumberField.InfinitePlace NumberField.AdelicLevel IsDedekindDomain AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.CuspidalConstituent MeasureTheory Set Filter Topology

variable (K : Type) [Field K] [NumberField K]

abbrev G := AdelicGL2 (𝓞 K) K

def Harch : Set (G K) := {h | glFin (𝓞 K) K h = 1 ∧ ∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K h))}

theorem one_mem_Harch : (1 : G K) ∈ Harch K :=
  ⟨map_one _, fun w => by rw [map_one, map_one]; exact isRowIsometry_one⟩

theorem mul_mem_Harch {a b : G K} (ha : a ∈ Harch K) (hb : b ∈ Harch K) : a * b ∈ Harch K :=
  ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun w => by rw [map_mul, map_mul]; exact (ha.2 w).mul (hb.2 w)⟩

theorem rowIsometryInclAt₀_mem_Harch (w : InfinitePlace K) (k : rowIsometrySubgroup₀ w.Completion) :
    rowIsometryInclAt₀ K w k ∈ Harch K := by
  rw [rowIsometryInclAt₀_apply]
  refine ⟨glFin_adelicArchGLIncl K _, fun v => ?_⟩
  rw [adelicArchGLInclAt, MonoidHom.comp_apply, glArch_adelicArchGLIncl]
  by_cases hvw : v = w
  · subst hvw
    rw [archComponent_archGLIncl_self]
    exact ((mem_rowIsometrySubgroup₀_iff _).mp k.2).2
  · rw [archComponent_archGLIncl_of_ne K hvw]
    exact isRowIsometry_one

theorem Harch_subset_adelicMaximalCompact : Harch K ⊆ (adelicMaximalCompact K : Set (G K)) := fun h hh =>
  mem_adelicMaximalCompact_iff.mpr ⟨by rw [hh.1]; exact Subgroup.one_mem _, hh.2⟩

def trSpan (x : G K → ℂ) : Submodule ℂ (G K → ℂ) :=
  Submodule.span ℂ ((fun h => rightTranslate K h x) '' Harch K)

theorem mem_trSpan_self (x : G K → ℂ) : x ∈ trSpan K x := by
  refine Submodule.subset_span ⟨1, one_mem_Harch K, ?_⟩
  funext y; simp [rightTranslate]

theorem map_trSpan_le (x : G K → ℂ) {a : G K} (ha : a ∈ Harch K) : (trSpan K x).map (rightRegular K a) ≤ trSpan K x := by
  rw [trSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨a * h, mul_mem_Harch K ha hh, ?_⟩
  show rightTranslate K (a * h) x = rightRegular K a (rightTranslate K h x)
  rw [rightRegular_apply, rightTranslate_rightTranslate]

theorem exists_hull (C : Submodule ℂ (G K → ℂ))
    (hC_stab : ∀ (w : InfinitePlace K) (k : rowIsometrySubgroup₀ w.Completion), ∀ φ ∈ C,
      rightTranslate K (rowIsometryInclAt₀ K w k) φ ∈ C)
    (hC_fd : ∀ φ ∈ C, ∀ w : InfinitePlace K, ∃ W : Submodule ℂ (G K → ℂ), FiniteDimensional ℂ W ∧
      ∀ k : rowIsometrySubgroup₀ w.Completion, rightTranslate K (rowIsometryInclAt₀ K w k) φ ∈ W)
    {x : G K → ℂ} (hx : x ∈ C) :
    ∃ E : Submodule ℂ (G K → ℂ), FiniteDimensional ℂ E ∧ E ≤ C ∧ x ∈ E ∧ E ≤ trSpan K x ∧
      ∀ (w : InfinitePlace K) (k : rowIsometrySubgroup₀ w.Completion), ∀ φ ∈ E,
        rightTranslate K (rowIsometryInclAt₀ K w k) φ ∈ E := by
  suffices H : ∀ P : Finset (InfinitePlace K), ∃ E : Submodule ℂ (G K → ℂ),
      FiniteDimensional ℂ E ∧ E ≤ C ∧ x ∈ E ∧ E ≤ trSpan K x ∧
      ∀ w ∈ P, ∀ (k : rowIsometrySubgroup₀ w.Completion), ∀ φ ∈ E, rightTranslate K (rowIsometryInclAt₀ K w k) φ ∈ E by
    obtain ⟨E, h1, h2, h3, h4, h5⟩ := H Finset.univ
    exact ⟨E, h1, h2, h3, h4, fun w k φ hφ => h5 w (Finset.mem_univ w) k φ hφ⟩
  intro P
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨ℂ ∙ x, inferInstance, (Submodule.span_singleton_le_iff_mem _ _).mpr hx, Submodule.mem_span_singleton_self x,
      (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_trSpan_self K x), fun w hw => absurd hw (Finset.notMem_empty w)⟩
  | insert w P hwP ih =>
    obtain ⟨E, hEfd, hEC, hxE, hEtr, hEstab⟩ := ih
    haveI := hEfd
    let R : rowIsometrySubgroup₀ w.Completion → (G K → ℂ) →ₗ[ℂ] (G K → ℂ) :=
      fun k => rightRegular K (rowIsometryInclAt₀ K w k)
    let E' : Submodule ℂ (G K → ℂ) := ⨆ k, E.map (R k)
    have hEE' : E ≤ E' := by
      have h1 : E.map (R 1) = E := by
        simp only [R, map_one, Module.End.one_eq_id, Submodule.map_id]
      calc E = E.map (R 1) := h1.symm
        _ ≤ E' := le_iSup (fun k => E.map (R k)) 1
    obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional E).mpr hEfd
    have hSE : ∀ s ∈ S, (s : G K → ℂ) ∈ E := fun s hs => hS ▸ Submodule.subset_span hs
    choose W hWfd hW using fun s : S => hC_fd s (hEC (hSE s s.2)) w
    haveI : ∀ s : S, FiniteDimensional ℂ (W s) := hWfd
    have hE'le : E' ≤ ⨆ s : S, W s := by
      refine iSup_le fun k => ?_
      rw [← hS, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact Submodule.mem_iSup_of_mem ⟨s, hs⟩ (hW ⟨s, hs⟩ k)
    refine ⟨E', Submodule.finiteDimensional_of_le hE'le, ?_, hEE' hxE, ?_, ?_⟩
    · exact iSup_le fun k => Submodule.map_le_iff_le_comap.mpr fun φ hφ => hC_stab w k φ (hEC hφ)
    · exact iSup_le fun k => (Submodule.map_mono hEtr).trans (map_trSpan_le K x (rowIsometryInclAt₀_mem_Harch K w k))
    · intro v hv k φ hφ
      rcases Finset.mem_insert.mp hv with rfl | hvP
      · have hle : E'.map (R k) ≤ E' := by
          rw [Submodule.map_iSup]
          refine iSup_le fun k' => ?_
          rw [show (E.map (R k')).map (R k) = E.map (R (k * k')) by
            simp only [R, KUNIFCut.map_map_rightRegular, ← map_mul]]
          exact le_iSup (fun k => E.map (R k)) (k * k')
        exact hle (Submodule.mem_map_of_mem hφ)
      · have hvw : v ≠ w := fun h => hwP (h ▸ hvP)
        have hle : E'.map (rightRegular K (rowIsometryInclAt₀ K v k)) ≤ E' := by
          rw [Submodule.map_iSup]
          refine iSup_le fun k' => ?_
          have hcomm : rowIsometryInclAt₀ K v k * rowIsometryInclAt₀ K w k' =
              rowIsometryInclAt₀ K w k' * rowIsometryInclAt₀ K v k := by
            rw [rowIsometryInclAt₀_apply, rowIsometryInclAt₀_apply]
            exact (commute_adelicArchGLInclAt_of_ne K hvw _ _).eq
          rw [show (E.map (R k')).map (rightRegular K (rowIsometryInclAt₀ K v k)) =
              (E.map (rightRegular K (rowIsometryInclAt₀ K v k))).map (R k') by
            simp only [R, KUNIFCut.map_map_rightRegular, hcomm]]
          refine (Submodule.map_mono ?_).trans (le_iSup (fun k => E.map (R k)) k')
          exact Submodule.map_le_iff_le_comap.mpr fun ψ hψ => hEstab v hvP k ψ hψ
        exact hle (Submodule.mem_map_of_mem hφ)

section Translates

variable {K}
variable {φ f : G K → ℂ}

theorem isFactorizableTestFn_comp_mul (hf : IsFactorizableTestFn K f) {h : G K} (hh : glFin (𝓞 K) K h = 1) :
    IsFactorizableTestFn K (fun y => f (h⁻¹ * y)) := by
  obtain ⟨fa, ff, ⟨⟨Φ, hΦ, hfa⟩, hsupp⟩, hff, hfeq⟩ := hf
  set A : GL (Fin 2) (InfiniteAdeleRing K) := glArch (𝓞 K) K h⁻¹ with hA

  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let MLin : (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) →ₗ[ℝ] (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) :=
    { toFun := fun m i j => ∑ k, e ((A : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) i k) * m k j
      map_add' := fun m m' => by funext i j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c m => by funext i j; simp }
  let ML := LinearMap.toContinuousLinearMap MLin
  have hML : ∀ z : GL (Fin 2) (InfiniteAdeleRing K), archEntries K (A * z) = ML (archEntries K z) := by
    intro z
    funext i j
    show e (((A * z : GL (Fin 2) (InfiniteAdeleRing K)) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) i j) =
      ∑ k, e ((A : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) i k) * e ((z : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) k j)
    rw [Units.val_mul, Matrix.mul_apply, map_sum]
    simp only [map_mul]
  refine ⟨fun z => fa (A * z), ff, ⟨⟨Φ ∘ ML, hΦ.comp ML.contDiff, fun z => ?_⟩, ?_⟩, hff, fun y => ?_⟩
  · show fa (A * z) = Φ (ML (archEntries K z))
    rw [hfa, hML]
  · exact hsupp.comp_homeomorph (Homeomorph.mulLeft A)
  · show f (h⁻¹ * y) = fa (A * glArch (𝓞 K) K y) * ff (glFin (𝓞 K) K y)
    rw [hfeq, map_mul, map_mul, map_inv (glFin (𝓞 K) K), hh, inv_one, one_mul]

theorem rightTranslate_rightConv (φ f : G K → ℂ) (h : G K) :
    rightTranslate K h (rightConv K φ f) = rightConv K φ (fun y => f (h⁻¹ * y)) := by
  funext g
  exact AutomorphicForm.rightConv_apply_mul_eq_rightConv_comp_inv_mul_apply K φ f g h

theorem continuous_rightConv_of (hcont : Continuous φ) (hf : IsFactorizableTestFn K f) : Continuous (rightConv K φ f) :=
  (AutomorphicForm.continuous_rightConv_and_contDiff_of_isFactorizableTestFn K φ hcont f hf).1

theorem rightConv_centralScalar {pins : CarrierPins K} {ξ : pins.Z →* ℂˣ} (hφ : IsCuspAutomorphicFnAt K pins ξ φ)
    (z : pins.Z) (g : G K) :
    rightConv K φ f (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g) = ((ξ z : ℂˣ) : ℂ) * rightConv K φ f g := by
  letI := pins.mS
  have hls := ((lsXiMemberAt_iff (𝓞 K) K pins.μ pins.Z ξ pins.D φ).mp hφ.1).1
  rw [rightConv_apply, rightConv_apply]
  letI := AdelicHaar.glBorel (Fin 2) (𝓞 K) K
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show φ (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g * y) * f y = _
  rw [mul_assoc, hls.central_transform z (g * y), mul_assoc]

theorem trSpan_props {pins : CarrierPins K} {ξ : pins.Z →* ℂˣ} (hφ : IsCuspAutomorphicFnAt K pins ξ φ)
    (hcont : Continuous φ) (hf : IsFactorizableTestFn K f) {y : G K → ℂ} (hy : y ∈ trSpan K (rightConv K φ f)) :
    Continuous y ∧ ∀ (z : pins.Z) (g : G K), y (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g) = ((ξ z : ℂˣ) : ℂ) * y g := by
  refine Submodule.span_induction (p := fun y _ => Continuous y ∧
    ∀ (z : pins.Z) (g : G K), y (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g) = ((ξ z : ℂˣ) : ℂ) * y g) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨continuous_rightTranslate K (continuous_rightConv_of hcont hf) h, fun z g => ?_⟩
    show rightConv K φ f (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g * h) = _
    rw [mul_assoc, rightConv_centralScalar hφ]
    rfl
  · exact ⟨continuous_const, fun z g => by simp⟩
  · rintro u v - - ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨hu.add hv, fun z g => by simp only [Pi.add_apply, hu', hv', mul_add]⟩
  · rintro c u - ⟨hu, hu'⟩
    exact ⟨hu.const_smul c, fun z g => by simp only [Pi.smul_apply, hu', smul_eq_mul]; ring⟩

theorem exists_repr_of_mem_trSpan (φ f : G K → ℂ) {y : G K → ℂ} (hy : y ∈ trSpan K (rightConv K φ f)) :
    ∃ (n : ℕ) (cs : Fin n → ℂ) (hs : Fin n → G K), (∀ l, hs l ∈ Harch K) ∧
      y = fun g => ∑ l, cs l * rightConv K φ (fun y' => f ((hs l)⁻¹ * y')) g := by
  obtain ⟨n, c, gens, hsum⟩ := Submodule.mem_span_set'.mp hy
  refine ⟨n, c, fun l => (gens l).2.choose, fun l => (gens l).2.choose_spec.1, ?_⟩
  funext g
  rw [← hsum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  have h := (gens l).2.choose_spec.2

  rw [← h]
  show rightTranslate K _ (rightConv K φ f) g = _
  rw [rightTranslate_rightConv]

end Translates

theorem kred (D : Set (G K)) (U : Ideal (𝓞 K) → Subgroup (G K)) (gen : HeightOneSpectrum (𝓞 K) → G K)
    (χ : (productionPinsOf K D U gen (adelicBox K)).Z →* ℂˣ)
    {φ f : G K → ℂ} (hφ : IsCuspAutomorphicFnAt K (productionPinsOf K D U gen (adelicBox K)) χ φ)
    (hcont : Continuous φ) (hf : IsFactorizableTestFn K f)
    (tys : ArchTypeFamily K) (hxt : rightConv K φ f ∈ archCutSubmodule K tys)
    (w₀ : ℝ) (hχ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀) :
    ∃ (n : ℕ) (hs : Fin n → G K) (_ : ∀ l, glFin (𝓞 K) K (hs l) = 1) (Bc : ℝ),
      ∀ k ∈ Harch K, ∃ (cs : Fin n → ℂ) (ε : (AdeleRing (𝓞 K) K)ˣ),
        ((ε : AdeleRing (𝓞 K) K)).2 = 1 ∧ NumberField.TateGlobal.ideleNorm K ε = 1 ∧
        (∀ w : InfinitePlace K, ‖((ε : AdeleRing (𝓞 K) K)).1 w‖ = 1) ∧ (∀ l, ‖cs l‖ ≤ Bc) ∧
        ∀ g : G K,
          whittakerCoefficient K (productionPinsOf K D U gen (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K)
              (rightConv K φ f) 1 (g * k) =
            ∑ l, cs l * whittakerCoefficient K (productionPinsOf K D U gen (adelicBox K))
              (NumberField.StandardAddChar.stdAddChar K) (rightConv K φ (fun y => f ((hs l)⁻¹ * y))) 1 (g * diagOne ε) := by
  set x := rightConv K φ f with hxdef
  set C : Submodule ℂ (G K → ℂ) := archCutSubmodule K tys with hC
  have hC_stab : ∀ (w : InfinitePlace K) (k : rowIsometrySubgroup₀ w.Completion), ∀ φ' ∈ C,
      rightTranslate K (rowIsometryInclAt₀ K w k) φ' ∈ C := fun w k φ' hφ' =>
    rightTranslate_rowIsometryInclAt₀_mem_archCutSubmodule K tys hφ' w k
  have hC_fd := fun φ' (hφ' : φ' ∈ C) w => KUNIFCut.exists_finiteDimensional_of_mem_archCutSubmodule K tys hφ' w
  obtain ⟨E, hEfd, hEC, hxE, hEtr, hEstab⟩ := exists_hull K C hC_stab hC_fd hxt
  haveI := hEfd
  obtain ⟨S, b, hb, hcoord⟩ := CuspidalConstituent.EvalCoords.exists_eval_coords E

  have hrep : ∀ g' : G K, ∃ (n : ℕ) (cs : Fin n → ℂ) (hs : Fin n → G K), (∀ l, hs l ∈ Harch K) ∧
      b g' = fun g => ∑ l, cs l * rightConv K φ (fun y' => f ((hs l)⁻¹ * y')) g := fun g' =>
    exists_repr_of_mem_trSpan φ f (hEtr (hb g'))
  choose nrep crep hrepH hrepmem hrepeq using hrep

  let N : ℕ := Fintype.card (Σ g' : S, Fin (nrep g'))
  let eι : (Σ g' : S, Fin (nrep g')) ≃ Fin N := Fintype.equivFin _
  let pt : Fin N → G K := fun i => ((eι.symm i).1 : G K)
  let hsF : Fin N → G K := fun i => hrepH (pt i) (eι.symm i).2
  let dF : Fin N → ℂ := fun i => crep (pt i) (eι.symm i).2

  have hxcont : Continuous x := continuous_rightConv_of hcont hf
  choose B hB0 hB using fun g : G K => KUNIFCut.exists_bound K hxcont g
  refine ⟨N, hsF, fun i => (hrepmem _ _).1, ∑ i, B (pt i) * ‖dF i‖, fun k hk => ?_⟩

  obtain ⟨s, ζ, κ', hs, hζ, hfac⟩ := KUNIFAdelic.exists_factor K k hk.1 hk.2
  set ε := KUNIFAdelic.archIdele K s with hε
  set z := KUNIFAdelic.archIdele K ζ with hz
  set k₁ := KUNIFAdelic.archProd K (fun w => (κ' w : GL (Fin 2) w.Completion)) with hk₁
  have hk₁K : k₁ ∈ adelicMaximalCompact K :=
    KUNIFAdelic.archProd_mem_adelicMaximalCompact K _ fun w => ((mem_rowIsometrySubgroup₀_iff _).mp (κ' w).2).2
  have hk₁E : ∀ φ' ∈ E, rightTranslate K k₁ φ' ∈ E := by
    refine KUNIFAdelic.archProd_induction K _ (fun h => ∀ φ' ∈ E, rightTranslate K h φ' ∈ E) ?_ ?_ ?_
    · intro φ' hφ'
      have : rightTranslate K 1 φ' = φ' := by funext y; simp [rightTranslate]
      rw [this]; exact hφ'
    · intro a a' ha ha' φ' hφ'
      rw [← rightTranslate_rightTranslate]
      exact ha _ (ha' φ' hφ')
    · intro w φ' hφ'
      exact hEstab w (κ' w) φ' hφ'

  have hξz : ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = 1 := by
    rw [hχ, KUNIFAdelic.ideleNorm_archIdele_eq_one K ζ hζ, Real.one_rpow]
  let cs : Fin N → ℂ := fun i => ((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x (pt i * k₁) * dF i
  refine ⟨cs, ε, KUNIFAdelic.archIdele_snd K s, KUNIFAdelic.ideleNorm_archIdele_eq_one K s hs, fun w => ?_, fun i => ?_,
    fun g => ?_⟩
  · rw [KUNIFAdelic.archIdele_fst]; exact hs w
  · calc ‖cs i‖ = ‖x (pt i * k₁)‖ * ‖dF i‖ := by
          show ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x (pt i * k₁) * dF i‖ = _
          rw [norm_mul, norm_mul, hξz, one_mul]
      _ ≤ B (pt i) * ‖dF i‖ := mul_le_mul_of_nonneg_right (hB _ k₁ hk₁K) (norm_nonneg _)
      _ ≤ ∑ j, B (pt j) * ‖dF j‖ :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hB0 _) (norm_nonneg _)) (Finset.mem_univ i)
  ·
    have hcentral : ∀ y, x (centralScalar (𝓞 K) K z * y) = ((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x y :=
      fun y => (trSpan_props hφ hcont hf (mem_trSpan_self K x)).2 ⟨z, Subgroup.mem_top z⟩ y
    have hpt : ∀ y, x (y * k) = ∑ i, cs i * rightConv K φ (fun y' => f ((hsF i)⁻¹ * y')) (y * diagOne ε) := by
      intro y
      have e1 : x (y * k) = ((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x (y * diagOne ε * k₁) := by
        rw [hfac, ← mul_assoc, ← mul_assoc, KUNIFAdelic.mul_centralScalar_comm, hcentral]
      have e2 : x (y * diagOne ε * k₁) = ∑ g' ∈ S, x (g' * k₁) * b g' (y * diagOne ε) := by
        have h := congrFun (hcoord _ (hk₁E x hxE)) (y * diagOne ε)
        simpa only [rightTranslate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      have e3 : ∀ g' : S, b g' (y * diagOne ε) =
          ∑ l : Fin (nrep g'), crep g' l * rightConv K φ (fun y' => f ((hrepH g' l)⁻¹ * y')) (y * diagOne ε) := by
        intro g'
        have := congrFun (hrepeq g') (y * diagOne ε)
        exact this
      rw [e1, e2, Finset.mul_sum, ← Finset.sum_coe_sort S]
      simp_rw [e3, Finset.mul_sum]
      rw [← Equiv.sum_comp eι, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
      have hsa : eι.symm (eι ⟨a, l⟩) = ⟨a, l⟩ := Equiv.symm_apply_apply _ _
      simp only [cs, pt, hsF, dF]
      rw [hsa]
      ring
    have hfun : rightTranslate K k x = fun y => ∑ i, cs i *
        rightTranslate K (diagOne ε) (rightConv K φ (fun y' => f ((hsF i)⁻¹ * y'))) y := by
      funext y; exact hpt y
    have hcont_i : ∀ i, Continuous (rightTranslate K (diagOne ε) (rightConv K φ (fun y' => f ((hsF i)⁻¹ * y')))) :=
      fun i => continuous_rightTranslate K (continuous_rightConv_of hcont (isFactorizableTestFn_comp_mul hf (hrepmem _ _).1)) _
    have hψ : Continuous (NumberField.StandardAddChar.stdAddChar K) :=
      (NumberField.StandardAddChar.adelicTraceData K).continuous_psiK
    rw [KUNIFCut.whittakerCoefficient_mul, show rightTranslate K k (rightConv K φ f) = rightTranslate K k x from rfl, hfun,
      AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K D U gen (NumberField.StandardAddChar.stdAddChar K) hψ N
        _ hcont_i cs 1 g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [KUNIFCut.whittakerCoefficient_mul]

theorem det_unipotentGL2 {R : Type*} [CommRing R] (u : R) :
    Matrix.GeneralLinearGroup.det (unipotentGL2 u) = 1 := by
  apply Units.ext
  show ((unipotentGL2 u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det = 1
  rw [unipotentGL2_coe, Matrix.det_fin_two_of]
  ring

theorem det_diagOne' {R : Type*} [CommRing R] (a : Rˣ) : Matrix.GeneralLinearGroup.det (diagOne a) = a := by
  apply Units.ext
  show (Matrix.diagonal ![(a : R), 1]).det = a
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp

section Pins

variable {K}
variable {pins : CarrierPins K} {ξ : pins.Z →* ℂˣ} {φ : G K → ℂ}

theorem rightConv_globalUnipotent_mul (hφ : IsCuspAutomorphicFnAt K pins ξ φ) (f' : G K → ℂ) (β : K) (h : G K) :
    rightConv K φ f' (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * h) = rightConv K φ f' h := by
  letI := pins.mS
  have hls := ((lsXiMemberAt_iff (𝓞 K) K pins.μ pins.Z ξ pins.D φ).mp hφ.1).1
  rw [rightConv_apply, rightConv_apply]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show φ (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * h * y) * f' y = φ (h * y) * f' y
  rw [UnipotentPoint.unipotentGL2_algebraMap_eq_globalPoints, mul_assoc, hls.left_invariant]

end Pins

theorem rightConv_lincomb {φ : G K → ℂ} (hcont : Continuous φ) {g₁ g₂ : G K → ℂ}
    (h₁ : Continuous g₁) (h₁s : HasCompactSupport g₁) (h₂ : Continuous g₂) (h₂s : HasCompactSupport g₂) (a b : ℂ) (g : G K) :
    rightConv K φ (fun y => a * g₁ y + b * g₂ y) g = a * rightConv K φ g₁ g + b * rightConv K φ g₂ g := by
  letI := AdelicHaar.glBorel (Fin 2) (𝓞 K) K
  haveI := AdelicHaar.borelSpace_glBorel (Fin 2) (𝓞 K) K
  haveI := AdelicHaar.isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 K) K
  rw [rightConv_apply, rightConv_apply, rightConv_apply, ← integral_const_mul, ← integral_const_mul]
  have hint : ∀ {g' : G K → ℂ}, Continuous g' → HasCompactSupport g' →
      Integrable (fun y => φ (g * y) * g' y) (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K) := fun hc hs =>
    ((hcont.comp (continuous_const.mul continuous_id)).mul hc).integrable_of_hasCompactSupport hs.mul_left
  rw [← integral_add ((hint h₁ h₁s).const_mul a) ((hint h₂ h₂s).const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show φ (g * y) * (a * g₁ y + b * g₂ y) = a * (φ (g * y) * g₁ y) + b * (φ (g * y) * g₂ y)
  ring

theorem ubnd (c u d₁ d₂ : ℝ) (T : Finset (G K)) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (χ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    {φ : G K → ℂ}
    (hφ : IsCuspAutomorphicFnAt K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) χ φ)
    (hcont : Continuous φ) {f' : G K → ℂ} (hf' : IsFactorizableTestFn K f')
    (w₀ : ℝ) (hχ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ g : G K,
      ‖rightConv K φ f' g‖ ≤ C' * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2) := by
  obtain ⟨C, M, hCM⟩ := AutomorphicForm.exists_norm_rightConv_le_mul_max_ideleNorm_det_pow K c u d₁ d₂ T hd hcov χ φ hφ
    hcont f' hf'
  refine ⟨max C 0, le_max_right _ _, fun g => ?_⟩
  set Nd : ℝ := NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) with hNd
  have hNpos : 0 < Nd := NumberField.TateGlobal.ideleNorm_pos _
  set dK : ℕ := Module.finrank ℚ K with hdK
  have hdpos : 0 < (dK : ℝ) := by exact_mod_cast Module.finrank_pos

  set r : ℝ := Nd ^ (-(1 / (2 * (dK : ℝ)))) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hNpos _
  obtain ⟨t, ht⟩ := NumberField.TateGlobal.exists_arch_norm_eq K r hrpos
  set z := KUNIFAdelic.archIdele K t with hz
  have hznorm : NumberField.TateGlobal.ideleNorm K z = r ^ dK := by
    rw [NumberField.TateGlobal.ideleNorm_eq_prod_norm_infinitePlace_pow_mult_of_snd_eq_one K _ (KUNIFAdelic.archIdele_snd K t)]
    simp_rw [KUNIFAdelic.archIdele_fst, ht]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hzsq : NumberField.TateGlobal.ideleNorm K z ^ 2 * Nd = 1 := by
    rw [hznorm, ← pow_mul, hr, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have : -(1 / (2 * (dK : ℝ))) * ((dK * 2 : ℕ) : ℝ) = -1 := by
      push_cast; field_simp
    rw [this, Real.rpow_neg_one, inv_mul_cancel₀ hNpos.ne']

  have hhom : rightConv K φ f' (centralScalar (𝓞 K) K z * g) = ((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * rightConv K φ f' g :=
    rightConv_centralScalar hφ ⟨z, Subgroup.mem_top z⟩ g
  have hχz : ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = r ^ ((dK : ℝ) * w₀) := by
    rw [hχ, hznorm, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]

  have hdet1 : NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K z * g)) = 1 := by
    rw [map_mul, RightConvGrowth.Invariance.det_centralScalar, NumberField.TateGlobal.ideleNorm_mul, NumberField.TateGlobal.ideleNorm_mul, ← hzsq, hNd]
    ring
  have hzg := hCM (centralScalar (𝓞 K) K z * g)
  rw [hdet1, inv_one, max_self, one_pow, mul_one, hhom, norm_mul, hχz] at hzg

  have hχpos : 0 < r ^ ((dK : ℝ) * w₀) := Real.rpow_pos_of_pos hrpos _
  have h1 : ‖rightConv K φ f' g‖ ≤ C * (r ^ ((dK : ℝ) * w₀))⁻¹ := by
    rw [le_mul_inv_iff₀ hχpos, mul_comm]; exact hzg
  have h2 : (r ^ ((dK : ℝ) * w₀))⁻¹ = Nd ^ (w₀ / 2) := by
    rw [hr, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le]
    congr 1
    field_simp
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _))

def vR (w : {w : InfinitePlace K // w.IsReal}) : MS K := (Pi.single w 1, 0)

def vC (w : {w : InfinitePlace K // w.IsComplex}) : MS K := (0, Pi.single w 1)
def vCI (w : {w : InfinitePlace K // w.IsComplex}) : MS K := (0, Pi.single w Complex.I)

omit [NumberField K] in
theorem smul_vR (w : {w : InfinitePlace K // w.IsReal}) (c : ℝ) : c • vR K w = (Pi.single w c, 0) := by
  refine Prod.ext ?_ ?_
  · show c • (Pi.single w (1 : ℝ) : {w : InfinitePlace K // w.IsReal} → ℝ) = Pi.single w c
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  · show c • (0 : {w : InfinitePlace K // w.IsComplex} → ℂ) = 0; rw [smul_zero]

omit [NumberField K] in
theorem mul_vR (ρ : MS K) (w : {w : InfinitePlace K // w.IsReal}) : ρ * vR K w = (ρ.1 w) • vR K w := by
  rw [smul_vR]
  refine Prod.ext ?_ ?_
  · show ρ.1 * Pi.single w (1 : ℝ) = Pi.single w (ρ.1 w)
    funext v
    rw [Pi.mul_apply]
    by_cases hv : v = w
    · subst hv; simp
    · simp [Pi.single_eq_of_ne hv]
  · show ρ.2 * 0 = 0; rw [mul_zero]

omit [NumberField K] in
theorem mul_vC (ρ : MS K) (w : {w : InfinitePlace K // w.IsComplex}) :
    ρ * vC K w = (ρ.2 w).re • vC K w + (ρ.2 w).im • vCI K w := by
  have h2 : ρ.2 * (Pi.single w (1 : ℂ) : {w : InfinitePlace K // w.IsComplex} → ℂ) =
      (ρ.2 w).re • (Pi.single w (1 : ℂ) : {w : InfinitePlace K // w.IsComplex} → ℂ) +
        (ρ.2 w).im • (Pi.single w Complex.I : {w : InfinitePlace K // w.IsComplex} → ℂ) := by
    funext v
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    by_cases hv : v = w
    · subst hv
      simp only [Pi.single_eq_same, mul_one]
      conv_lhs => rw [← Complex.re_add_im (ρ.2 v)]
    · simp [Pi.single_eq_of_ne hv]
  refine Prod.ext ?_ ?_
  · show ρ.1 * 0 = (ρ.2 w).re • (0 : {w : InfinitePlace K // w.IsReal} → ℝ) + (ρ.2 w).im • (0 : {w : InfinitePlace K // w.IsReal} → ℝ)
    rw [mul_zero, smul_zero, smul_zero, add_zero]
  · exact h2

theorem unipotentGL2_mul_diagOne {R : Type*} [CommRing R] (X : R) (a : Rˣ) :
    unipotentGL2 X * diagOne a = diagOne a * unipotentGL2 (((a⁻¹ : Rˣ) : R) * X) := by
  apply Units.ext
  show !![(1 : R), X; 0, 1] * Matrix.diagonal ![(a : R), 1] = Matrix.diagonal ![(a : R), 1] * !![(1 : R), ((a⁻¹ : Rˣ) : R) * X; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc, Units.mul_inv]

theorem unipotentGL2_comm {R : Type*} [CommRing R] (X Y : R) :
    unipotentGL2 X * unipotentGL2 Y = unipotentGL2 Y * unipotentGL2 X := by
  rw [← unipotentGL2_add, ← unipotentGL2_add, add_comm]

def ρA (a : (AdeleRing (𝓞 K) K)ˣ) : MS K := eA K (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1

theorem inv_mul_arch (a : (AdeleRing (𝓞 K) K)ˣ) (s : MS K) :
    ((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K) * (show AdeleRing (𝓞 K) K from ((eA K).symm s, 0)) =
      (show AdeleRing (𝓞 K) K from ((eA K).symm (ρA K a * s), 0)) := by
  refine Prod.ext ?_ ?_
  · show (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 * (eA K).symm s = (eA K).symm (ρA K a * s)
    rw [ρA, map_mul, RingEquiv.symm_apply_apply]
  · show (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 * 0 = 0; rw [mul_zero]

theorem orbit_identity (a : (AdeleRing (𝓞 K) K)ˣ) (u : AdeleRing (𝓞 K) K) (v : MS K) (t : ℝ) :
    unipotentGL2 (R := AdeleRing (𝓞 K) K) ((eA K).symm (t • v), 0) * (unipotentGL2 u * diagOne a) =
      unipotentGL2 u * diagOne a * unipotentGL2 (R := AdeleRing (𝓞 K) K) ((eA K).symm (t • (ρA K a * v)), 0) := by
  rw [← mul_assoc,
    unipotentGL2_comm (X := (show AdeleRing (𝓞 K) K from ((eA K).symm (t • v), 0))),
    mul_assoc, unipotentGL2_mul_diagOne, inv_mul_arch, mul_smul_comm, ← mul_assoc]

theorem norm_inv_arch_mul (a : (AdeleRing (𝓞 K) K)ˣ) (w : InfinitePlace K) :
    ‖(((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w‖ * ‖((a : AdeleRing (𝓞 K) K)).1 w‖ = 1 := by
  have h : (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w * ((a : AdeleRing (𝓞 K) K)).1 w = 1 := by
    have := congrArg (fun x : AdeleRing (𝓞 K) K => x.1 w) a.inv_mul
    exact this
  rw [← norm_mul, h, norm_one]

theorem ρA_fst (a : (AdeleRing (𝓞 K) K)ˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    |(ρA K a).1 w| = ‖(((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w.1‖ := by
  show |InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 ((((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w.1)| = _
  rw [← Real.norm_eq_abs]
  exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).norm_map_of_map_zero (map_zero _) _

theorem ρA_snd (a : (AdeleRing (𝓞 K) K)ˣ) (w : {w : InfinitePlace K // w.IsComplex}) :
    ‖(ρA K a).2 w‖ = ‖(((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w.1‖ := by
  show ‖InfinitePlace.Completion.extensionEmbedding w.1 ((((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w.1)‖ = _
  exact (InfinitePlace.Completion.isometry_extensionEmbedding w.1).norm_map_of_map_zero (map_zero _) _

theorem eA_symm_smul_vR (w : {w : InfinitePlace K // w.IsReal}) (t : ℝ) :
    (eA K).symm (t • vR K w) = Pi.single w.1 ((InfinitePlace.Completion.ringEquivRealOfIsReal w.2).symm t) := by
  rw [smul_vR]
  funext v
  by_cases hv : v.IsReal
  · rw [eA_symm_apply_of_isReal K _ hv]
    by_cases hvw : v = w.1
    · subst hvw
      show (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm
        ((Pi.single w t : {w : InfinitePlace K // w.IsReal} → ℝ) ⟨w.1, hv⟩) = _
      rw [show (⟨w.1, hv⟩ : {w : InfinitePlace K // w.IsReal}) = w from rfl, Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · show (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm
        ((Pi.single w t : {w : InfinitePlace K // w.IsReal} → ℝ) ⟨v, hv⟩) = _
      rw [Pi.single_eq_of_ne (fun h => hvw (congrArg Subtype.val h)), Pi.single_eq_of_ne hvw]
      exact map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm
  · have hv' : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    rw [eA_symm_apply_of_isComplex K _ hv']
    have hvw : v ≠ w.1 := fun h => hv (h ▸ w.2)
    show (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm ((0 : {w : InfinitePlace K // w.IsComplex} → ℂ) ⟨v, hv'⟩) = _
    rw [Pi.zero_apply, Pi.single_eq_of_ne hvw]
    exact map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv').symm

theorem hv_real (w : {w : InfinitePlace K // w.IsReal}) :
    ∃ t : ℝ, NumberField.StandardAddChar.stdAddChar K ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • vR K w), 0) ≠ 1 := by
  refine ⟨1 / 2, ?_⟩
  rw [show (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm ((1 / 2 : ℝ) • vR K w) = _ from eA_symm_smul_vR K w (1 / 2)]
  rw [NumberField.StandardAddChar.stdAddChar_single_infinitePlace_of_isReal K w.1 w.2 (1 / 2)]
  rw [show (2 * Real.pi * Complex.I * (1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  norm_num

theorem trace_vC (w : {w : InfinitePlace K // w.IsComplex}) : Algebra.trace ℝ (MS K) (vC K w) = 2 := by
  rw [vC, Algebra.trace_prod_apply, map_zero, zero_add, Algebra.trace_apply]

  set P : ({w : InfinitePlace K // w.IsComplex} → ℂ) →ₗ[ℝ] ({w : InfinitePlace K // w.IsComplex} → ℂ) :=
    Algebra.lmul ℝ _ (Pi.single w (1 : ℂ)) with hP
  have hPapply : ∀ y, P y = Pi.single w (y w) := by
    intro y
    show Pi.single w (1 : ℂ) * y = Pi.single w (y w)
    funext v
    rw [Pi.mul_apply]
    by_cases hv : v = w
    · subst hv; simp
    · simp [Pi.single_eq_of_ne hv]
  let p : Submodule ℝ ({w : InfinitePlace K // w.IsComplex} → ℂ) := LinearMap.range (LinearMap.single ℝ (fun _ => ℂ) w)
  have hproj : LinearMap.IsProj p P := by
    refine ⟨fun y => ⟨y w, ?_⟩, fun y hy => ?_⟩
    · rw [hPapply]; rfl
    · obtain ⟨c, rfl⟩ := hy
      rw [hPapply]
      show (Pi.single w ((Pi.single w c : {w : InfinitePlace K // w.IsComplex} → ℂ) w) : {w : InfinitePlace K // w.IsComplex} → ℂ) =
        (Pi.single w c : {w : InfinitePlace K // w.IsComplex} → ℂ)
      rw [Pi.single_eq_same]
  rw [hproj.trace]
  have hfin : Module.finrank ℝ p = 2 := by
    rw [LinearMap.finrank_range_of_inj (fun x y h => Pi.single_injective w h : Function.Injective (LinearMap.single ℝ (fun _ => ℂ) w)),
      Complex.finrank_real_complex]
  rw [hfin]
  norm_num

theorem hv_complex (w : {w : InfinitePlace K // w.IsComplex}) :
    ∃ t : ℝ, NumberField.StandardAddChar.stdAddChar K ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • vC K w), 0) ≠ 1 := by
  refine ⟨1 / 4, ?_⟩
  rw [NumberField.StandardAddChar.stdAddChar_apply_mk_zero_eq_fourierChar_trace K, RingEquiv.apply_symm_apply, map_smul,
    trace_vC, Real.fourierChar_apply]
  rw [show ((2 * Real.pi * ((1 / 4 : ℝ) • (2 : ℝ)) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
    simp only [smul_eq_mul]; push_cast; ring]
  rw [Complex.exp_pi_mul_I]
  norm_num

section Chain

variable {K}

def Lop (v : MS K) (g : G K → ℂ) : G K → ℂ :=
  fun y => deriv (fun t : ℝ => g (unipotentGL2 (R := AdeleRing (𝓞 K) K) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (-(t • v)), 0) * y)) 0

variable (vb : Bool → MS K) (f' : G K → ℂ)

def fT : (j : ℕ) → (Fin j → Bool) → (G K → ℂ)
  | 0, _ => f'
  | j + 1, ws => Lop (vb (ws 0)) (fT j (Fin.tail ws))

theorem fT_succ (j : ℕ) (b : Bool) (ws : Fin j → Bool) : fT vb f' (j + 1) (Fin.cons b ws) = Lop (vb b) (fT vb f' j ws) := by
  show Lop (vb ((Fin.cons b ws : Fin (j + 1) → Bool) 0)) (fT vb f' j (Fin.tail (Fin.cons b ws : Fin (j + 1) → Bool))) = _
  rw [Fin.cons_zero, Fin.tail_cons]

variable (γb : Bool → ℝ)

def coeff (j : ℕ) (ws : Fin j → Bool) : ℂ := ∏ i, (γb (ws i) : ℂ)

theorem coeff_succ (j : ℕ) (b : Bool) (ws : Fin j → Bool) : coeff γb (j + 1) (Fin.cons b ws) = γb b * coeff γb j ws := by
  simp only [coeff, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem norm_coeff_le (j : ℕ) (ws : Fin j → Bool) {Γ : ℝ} (hΓ : ∀ b, |γb b| ≤ Γ) : ‖coeff γb j ws‖ ≤ Γ ^ j := by
  rw [coeff, norm_prod]
  calc ∏ i, ‖(γb (ws i) : ℂ)‖ ≤ ∏ _i : Fin j, Γ :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hΓ _
    _ = Γ ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable (φ : G K → ℂ)

def xs (j : ℕ) (h : G K) : ℂ := ∑ ws : Fin j → Bool, coeff γb j ws * rightConv K φ (fT vb f' j ws) h

theorem xs_zero : xs vb f' γb φ 0 = rightConv K φ f' := by
  funext h
  rw [xs, Fintype.sum_unique]
  show (∏ i : Fin 0, (γb ((default : Fin 0 → Bool) i) : ℂ)) * rightConv K φ f' h = _
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]

end Chain

section PerPlace

variable (c u d₁ d₂ : ℝ) (T : Finset (G K)) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (χ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    {φ : G K → ℂ}
    (hφ : IsCuspAutomorphicFnAt K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) χ φ)
    (hcont : Continuous φ)
    (w₀ : ℝ) (hχ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)

include hd hcov hφ hcont hχ

theorem perplace {f' : G K → ℂ} (hf' : IsFactorizableTestFn K f') (v₀ : MS K)
    (hv₀ : ∃ t : ℝ, NumberField.StandardAddChar.stdAddChar K ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • v₀), 0) ≠ 1)
    (vb : Bool → MS K) (M : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (a : (AdeleRing (𝓞 K) K)ˣ) (Γ : ℝ), 0 ≤ Γ →
      (∃ γb : Bool → ℝ, (∀ b, |γb b| ≤ Γ) ∧ ρA K a * v₀ = γb false • vb false + γb true • vb true) →
      ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
          (NumberField.StandardAddChar.stdAddChar K) (rightConv K φ f') 1 (diagOne a)‖ ≤
        Cw * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2) * Γ ^ M := by

  have C1 := fun (g : G K → ℂ) (hg : IsFactorizableTestFn K g) =>
    AutomorphicForm.hasDerivAt_rightConv_mul_unipotentGL2_and_isFactorizableTestFn_leftDeriv_and_linear K φ hcont g hg

  have hfT : ∀ (j : ℕ) (ws : Fin j → Bool), IsFactorizableTestFn K (fT vb f' j ws) := by
    intro j
    induction j with
    | zero => intro ws; exact hf'
    | succ j ih => intro ws; exact (C1 _ (ih (Fin.tail ws))).2.1 (vb (ws 0))

  choose C' hC'0 hC' using fun ws : Fin M → Bool => ubnd K c u d₁ d₂ T hd hcov χ hφ hcont (hfT M ws) w₀ hχ

  obtain ⟨c3, hc3pos, hC3⟩ :=
    AutomorphicForm.exists_norm_whittakerCoefficient_le_mul_of_hasDerivAt_unipotentGL2_of_forall_norm_le K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) M v₀ hv₀
  refine ⟨c3 * ∑ ws : Fin M → Bool, C' ws, mul_nonneg hc3pos.le (Finset.sum_nonneg fun ws _ => hC'0 ws), ?_⟩
  rintro a Γ hΓ ⟨γb, hγb, hdir⟩

  set X : ℕ → G K → ℂ := fun j => xs vb f' γb φ j with hX
  have hcontRC : ∀ (j : ℕ) (ws : Fin j → Bool), Continuous (rightConv K φ (fT vb f' j ws)) := fun j ws =>
    continuous_rightConv_of hcont (hfT j ws)
  have hX_cont : ∀ j, Continuous (X j) := fun j =>
    continuous_finsetSum _ fun ws _ => continuous_const.mul (hcontRC j ws)
  have hX_inv : ∀ (j : ℕ) (β : K) (h : G K), X j (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * h) = X j h := by
    intro j β h
    simp only [hX, xs, rightConv_globalUnipotent_mul hφ]
  have hX_deriv : ∀ (j : ℕ) (u' : AdeleRing (𝓞 K) K),
      HasDerivAt (fun t : ℝ => X j (unipotentGL2 (R := AdeleRing (𝓞 K) K)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • v₀), 0) * (unipotentGL2 u' * diagOne a)))
        (X (j + 1) (unipotentGL2 u' * diagOne a)) 0 := by
    intro j u'
    set g₀ : G K := unipotentGL2 u' * diagOne a with hg₀

    have hfun : (fun t : ℝ => X j (unipotentGL2 (R := AdeleRing (𝓞 K) K)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • v₀), 0) * g₀)) =
        fun t => ∑ ws : Fin j → Bool, coeff γb j ws * rightConv K φ (fT vb f' j ws)
          (g₀ * unipotentGL2 (R := AdeleRing (𝓞 K) K)
            ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • (γb false • vb false + γb true • vb true)), 0)) := by
      funext t
      rw [hg₀, orbit_identity, hdir]
      rfl
    rw [hfun]

    have hterm : ∀ ws : Fin j → Bool, HasDerivAt (fun t : ℝ => coeff γb j ws * rightConv K φ (fT vb f' j ws)
        (g₀ * unipotentGL2 (R := AdeleRing (𝓞 K) K)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t • (γb false • vb false + γb true • vb true)), 0)))
        (coeff γb j ws * (γb false * rightConv K φ (fT vb f' (j + 1) (Fin.cons false ws)) g₀ +
          γb true * rightConv K φ (fT vb f' (j + 1) (Fin.cons true ws)) g₀)) 0 := by
      intro ws
      have h1 := ((C1 _ (hfT j ws)).1 (γb false • vb false + γb true • vb true) g₀).const_mul (coeff γb j ws)
      refine HasDerivAt.congr_deriv h1 ?_
      congr 1

      have hsplit : (fun y => deriv (fun t : ℝ => fT vb f' j ws (unipotentGL2 (R := AdeleRing (𝓞 K) K)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (-(t • (γb false • vb false + γb true • vb true))), 0) * y)) 0) =
          fun y => (γb false : ℂ) * Lop (vb false) (fT vb f' j ws) y + (γb true : ℂ) * Lop (vb true) (fT vb f' j ws) y := by
        funext y
        exact (C1 _ (hfT j ws)).2.2 (γb false) (γb true) (vb false) (vb true) y
      rw [hsplit, fT_succ, fT_succ]
      obtain ⟨hLf, hLfs⟩ := AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn K _
        ((C1 _ (hfT j ws)).2.1 (vb false))
      obtain ⟨hLt, hLts⟩ := AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn K _
        ((C1 _ (hfT j ws)).2.1 (vb true))
      exact rightConv_lincomb K hcont hLf hLfs hLt hLts _ _ g₀
    have hsum := HasDerivAt.fun_sum fun ws (_ : ws ∈ (Finset.univ : Finset (Fin j → Bool))) => hterm ws
    refine HasDerivAt.congr_deriv hsum ?_

    show ∑ ws : Fin j → Bool, coeff γb j ws * (γb false * rightConv K φ (fT vb f' (j + 1) (Fin.cons false ws)) g₀ +
        γb true * rightConv K φ (fT vb f' (j + 1) (Fin.cons true ws)) g₀) = X (j + 1) g₀
    simp only [hX, xs]
    rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, coeff_succ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ws _ => ?_
    ring

  have hdet : ∀ u' : AdeleRing (𝓞 K) K, NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det
      (unipotentGL2 u' * diagOne a)) = NumberField.TateGlobal.ideleNorm K a := by
    intro u'
    rw [map_mul, det_unipotentGL2, one_mul, det_diagOne']
  have hA : ∀ u' : AdeleRing (𝓞 K) K, ‖X M (unipotentGL2 u' * diagOne a)‖ ≤
      Γ ^ M * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2) * ∑ ws : Fin M → Bool, C' ws := by
    intro u'
    calc ‖X M (unipotentGL2 u' * diagOne a)‖
        = ‖∑ ws : Fin M → Bool, coeff γb M ws * rightConv K φ (fT vb f' M ws) (unipotentGL2 u' * diagOne a)‖ := rfl
      _ ≤ ∑ ws : Fin M → Bool, ‖coeff γb M ws * rightConv K φ (fT vb f' M ws) (unipotentGL2 u' * diagOne a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ws : Fin M → Bool, Γ ^ M * (C' ws * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2)) :=
          Finset.sum_le_sum fun ws _ => by
            rw [norm_mul]
            refine mul_le_mul (norm_coeff_le γb M ws hγb) ?_ (norm_nonneg _) (pow_nonneg hΓ M)
            have := hC' ws (unipotentGL2 u' * diagOne a)
            rwa [hdet] at this
      _ = Γ ^ M * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2) * ∑ ws : Fin M → Bool, C' ws := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ws _ => ?_
          ring
  have key := hC3 X (diagOne a) (Γ ^ M * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2) * ∑ ws : Fin M → Bool, C' ws)
    hX_cont hX_inv (fun j u' => hX_deriv j u') hA
  rw [show X 0 = rightConv K φ f' from xs_zero vb f' γb φ] at key
  calc _ ≤ c3 * (Γ ^ M * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2) * ∑ ws : Fin M → Bool, C' ws) := key
    _ = c3 * (∑ ws : Fin M → Bool, C' ws) * NumberField.TateGlobal.ideleNorm K a ^ (w₀ / 2) * Γ ^ M := by ring

end PerPlace

end ArchLarge

end AutomorphicForm

open AutomorphicForm.ArchLarge in
-- AutomorphicForm_exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg
theorem AutomorphicForm.exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (χ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hφ : IsCuspAutomorphicFnAt K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) χ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hf : IsFactorizableTestFn K f)
    (tys : AutomorphicForm.ArchTypeFamily K) (hxt : rightConv K φ f ∈ archCutSubmodule K tys)
    (w₀ : ℝ) (hχ : ∀ z : (AdeleRing (𝓞 K) K)ˣ, ‖((χ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = ideleNorm K z ^ w₀)
    (m : ℕ) :
    ∃ C : ℝ, ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
      (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 → ∀ w : InfinitePlace K,
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K φ f) 1
            (diagOne a * k)‖ ≤ C * ideleNorm K a ^ (w₀ / 2) * ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ (-(m : ℝ)) := by
  classical

  obtain ⟨n, hs, hhs, Bc, hkred⟩ := kred K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
    (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) χ hφ hcont hf tys hxt w₀ hχ
  have hfl : ∀ l : Fin n, IsFactorizableTestFn K (fun y => f ((hs l)⁻¹ * y)) := fun l =>
    isFactorizableTestFn_comp_mul hf (hhs l)

  choose CR hCR0 hCR using fun (l : Fin n) (w : {w : InfinitePlace K // w.IsReal}) =>
    perplace K c u d₁ d₂ T hd hcov χ hφ hcont w₀ hχ (hfl l) (vR K w) (hv_real K w) (fun _ => vR K w) m
  choose CC hCC0 hCC using fun (l : Fin n) (w : {w : InfinitePlace K // w.IsComplex}) =>
    perplace K c u d₁ d₂ T hd hcov χ hφ hcont w₀ hχ (hfl l) (vC K w) (hv_complex K w)
      (fun b => if b then vCI K w else vC K w) m
  set Ctot : Fin n → ℝ := fun l => ∑ w, CR l w + ∑ w, CC l w with hCtot
  have hCtot0 : ∀ l, 0 ≤ Ctot l := fun l =>
    add_nonneg (Finset.sum_nonneg fun w _ => hCR0 l w) (Finset.sum_nonneg fun w _ => hCC0 l w)
  refine ⟨∑ l, Bc * Ctot l, ?_⟩
  intro k hk1 hk2 a ha2 wpl
  obtain ⟨cs, ε, hε2, hεN, hεw, hcs, hW⟩ := hkred k ⟨hk1, hk2⟩
  have hBc0 : ∀ l : Fin n, 0 ≤ Bc := fun l => (norm_nonneg _).trans (hcs l)
  rw [hW (diagOne a)]
  set a' : (AdeleRing (𝓞 K) K)ˣ := a * ε with ha'
  have hDa : diagOne a * diagOne ε = diagOne a' := by rw [ha', map_mul]
  simp_rw [hDa]
  have ha'N : ideleNorm K a' = ideleNorm K a := by rw [ha', NumberField.TateGlobal.ideleNorm_mul, hεN, mul_one]
  have ha'w : ∀ w : InfinitePlace K, ‖((a' : AdeleRing (𝓞 K) K)).1 w‖ = ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := by
    intro w
    have h1 : ((a' : AdeleRing (𝓞 K) K)).1 w = ((a : AdeleRing (𝓞 K) K)).1 w * ((ε : AdeleRing (𝓞 K) K)).1 w := rfl
    rw [h1, norm_mul, hεw w, mul_one]
  have hNa : 0 < ideleNorm K a := NumberField.TateGlobal.ideleNorm_pos _
  set Γ : ℝ := ‖((a : AdeleRing (𝓞 K) K)).1 wpl‖⁻¹ with hΓ
  have hΓ0 : 0 ≤ Γ := inv_nonneg.mpr (norm_nonneg _)

  have hΓ' : Γ = ‖(((a'⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 wpl‖ := by
    have h := norm_inv_arch_mul K a' wpl
    rw [ha'w] at h
    rw [hΓ]
    exact (eq_inv_of_mul_eq_one_left h).symm

  have hper : ∀ l : Fin n,
      ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K)
        (rightConv K φ (fun y => f ((hs l)⁻¹ * y))) 1 (diagOne a')‖ ≤ Ctot l * ideleNorm K a ^ (w₀ / 2) * Γ ^ m := by
    intro l
    by_cases hw : wpl.IsReal
    · have hb := hCR l ⟨wpl, hw⟩ a' Γ hΓ0 ⟨fun b => if b then 0 else (ρA K a').1 ⟨wpl, hw⟩, ?_, ?_⟩
      · rw [ha'N] at hb
        refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNa.le _))
          (pow_nonneg hΓ0 m))
        show CR l ⟨wpl, hw⟩ ≤ ∑ w, CR l w + ∑ w, CC l w
        exact (Finset.single_le_sum (fun w _ => hCR0 l w) (Finset.mem_univ _)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => hCC0 l w))
      · intro b
        cases b
        · show |(ρA K a').1 ⟨wpl, hw⟩| ≤ Γ
          rw [ρA_fst, hΓ']
        · show |(0 : ℝ)| ≤ Γ
          rw [abs_zero]; exact hΓ0
      · show ρA K a' * vR K ⟨wpl, hw⟩ = (ρA K a').1 ⟨wpl, hw⟩ • vR K ⟨wpl, hw⟩ + (0 : ℝ) • vR K ⟨wpl, hw⟩
        rw [mul_vR, zero_smul, add_zero]
    · have hw' : wpl.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      have hb := hCC l ⟨wpl, hw'⟩ a' Γ hΓ0
        ⟨fun b => if b then ((ρA K a').2 ⟨wpl, hw'⟩).im else ((ρA K a').2 ⟨wpl, hw'⟩).re, ?_, ?_⟩
      · rw [ha'N] at hb
        refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNa.le _))
          (pow_nonneg hΓ0 m))
        show CC l ⟨wpl, hw'⟩ ≤ ∑ w, CR l w + ∑ w, CC l w
        exact (Finset.single_le_sum (fun w _ => hCC0 l w) (Finset.mem_univ _)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => hCR0 l w))
      · intro b
        have hn : ‖(ρA K a').2 ⟨wpl, hw'⟩‖ = Γ := by rw [ρA_snd, hΓ']
        cases b
        · show |((ρA K a').2 ⟨wpl, hw'⟩).re| ≤ Γ
          exact (Complex.abs_re_le_norm _).trans hn.le
        · show |((ρA K a').2 ⟨wpl, hw'⟩).im| ≤ Γ
          exact (Complex.abs_im_le_norm _).trans hn.le
      · show ρA K a' * vC K ⟨wpl, hw'⟩ =
          ((ρA K a').2 ⟨wpl, hw'⟩).re • vC K ⟨wpl, hw'⟩ + ((ρA K a').2 ⟨wpl, hw'⟩).im • vCI K ⟨wpl, hw'⟩
        exact mul_vC K _ _

  have hΓpow : Γ ^ m = ‖((a : AdeleRing (𝓞 K) K)).1 wpl‖ ^ (-(m : ℝ)) := by
    rw [hΓ, inv_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

  calc ‖∑ l, cs l * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K)
          (rightConv K φ (fun y => f ((hs l)⁻¹ * y))) 1 (diagOne a')‖
      ≤ ∑ l, ‖cs l * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K)
          (rightConv K φ (fun y => f ((hs l)⁻¹ * y))) 1 (diagOne a')‖ := norm_sum_le _ _
    _ ≤ ∑ l, Bc * (Ctot l * ideleNorm K a ^ (w₀ / 2) * Γ ^ m) := Finset.sum_le_sum fun l _ => by
          rw [norm_mul]
          exact mul_le_mul (hcs l) (hper l) (norm_nonneg _) (hBc0 l)
    _ = (∑ l, Bc * Ctot l) * (ideleNorm K a ^ (w₀ / 2) * Γ ^ m) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
    _ = (∑ l, Bc * Ctot l) * ideleNorm K a ^ (w₀ / 2) * ‖((a : AdeleRing (𝓞 K) K)).1 wpl‖ ^ (-(m : ℝ)) := by
          rw [← hΓpow]; ring

end

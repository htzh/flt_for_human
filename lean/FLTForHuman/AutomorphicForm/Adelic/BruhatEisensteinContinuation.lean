/-
The Bruhat–Eisenstein continuation, and the norms of its coefficients.

For a `K`-finite smooth family `φ` of induced sections with holomorphic dependence on `s`, the
Bruhat–Eisenstein continuation `E s = φ s + ∑' ξ, φ s (weyl * unipotent ξ * ·)` is meromorphic on the
right half-plane; this module carries the three statements that bound it:

* `exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family`
  (872): there are a compact set `C`, a fractional ideal and an archimedean height `yB` such that the
  `diagOne` Whittaker coefficients of `E s` are summable with a majorant `c * |N ξ|^{-N} * height^{-…}`
  — the coefficient-level decay that makes `E s`'s Fourier expansion locally uniform;
* `exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family`
  (274): `E s` differs from its constant term by a function that is analytic on the right half-plane
  and bounded by a negative power of the height — the analytic form of the decay;
* `exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family`
  (246): `(s - 1/2) * E s` is analytic and bounded by a power of the archimedean height.

The pin's engine is its own `NCTProof` block (34 declarations, the Iwasawa formula, the summable
majorant, the compactness of the `yB` set) and the `B2Proof`/`BoundMSkeleton` helper rows; the port
already carries the continuation of the `diagOne` coefficient (the previous set's headline), which is
the first premise of each.

Transcribed from the three pins below (pinned `aa2d8b3`, 872 + 274 + 246 `S_` lines).

## The rows

* `AutomorphicForm.exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family` — 872 pin `S_` lines.
* `AutomorphicForm.exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family` — 274 pin `S_` lines.
* `AutomorphicForm.exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family` — 246 pin `S_` lines.

## Port deltas

* The pin's whole first stage (`:38`–`:65`) is the generic block of `B1Proof`/`Basic` lemmas the port
  already owns; it is imported rather than transcribed:
  `isUnitaryChar_one` → `AutomorphicForm.B1Proof.isUnitaryChar_one`,
  `isInducedSection_finset_sum` → `AutomorphicForm.B1Proof.isInducedSection_finset_sum`,
  `apply_unipotentGL2_mul_of_isInducedSection` → `AutomorphicForm.isInducedSection_unipotent_mul`
  (binder variant), `centralScalar_mul_comm` → `AutomorphicForm.centralScalar_mul_comm`.
* The pin's `Eis` (`:73`) is `EisensteinGeneral.Unfolding.bruhatSeries` (the same body, `F` implicit);
  the block is opened so the pin's occurrences read `bruhatSeries f g`.
* `NCTProof.IsK`/`isK_mul`/`eq_of_isInducedSection_of_eqOn_K` (`:573`–`:588`) are
  `AutomorphicForm.B1Proof.IsK`/`isK_mul`/`eq_of_isInducedSection_of_eqOn_K`.
  `isClosed_adelicBorel` (`:213`) is
  `AutomorphicForm.LocalIntertwining.ContinuousOnMaximalCompact.isClosed_adelicBorel`, and the pin's
  `private` `whittakerCoefficient_mul_right` (`:131`) is kept private here at the pin's own
  `CarrierPins` binder shape (the port's public copy, `RS12W.whittakerCoefficient_mul_right`, is
  stated with the field variable explicit — the pin duplicates it too).
* The pin's `attribute [-instance]`/`[-simp]` walls are dropped: they strip instances and simp lemmas
  the port's environment does not install.
* `B2Proof`'s four `scoped instance`s (its `:38`–`:55`) are dropped: the port's environment already
  has `WeaklyLocallyCompactSpace (AdelicGL2 …)`, and the instances are unused by `main`.
* The pin's `isUnitaryChar_one` in `B2Proof`/`BoundMSkeleton` is
  `AutomorphicForm.B1Proof.isUnitaryChar_one` (the port already owns it; three pin copies collapse).

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family.lean>

spec-pin: Theorems/Thm_AutomorphicForm_exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family.lean
spec-pin: Theorems/Thm_AutomorphicForm_exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family.lean
spec-pin: Theorems/Thm_AutomorphicForm_exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.AdelicIwasawa
public import FLTForHuman.AutomorphicForm.Adelic.ArchKFinite
public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.BruhatEisenstein
public import FLTForHuman.AutomorphicForm.Adelic.BruhatEisensteinDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.EtaFamily
public import FLTForHuman.AutomorphicForm.Adelic.InducedSection
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionKRegular
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionSpan
public import FLTForHuman.AutomorphicForm.Adelic.KfSmoothSpan
public import FLTForHuman.AutomorphicForm.Adelic.MaximalCompactReductions
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntegrable
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwining
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningContinuation
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneContinuation
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.RowIsometry
public import FLTForHuman.EisensteinGeneral.ArchIntegralBound
public import FLTForHuman.EisensteinGeneral.Unfolding
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicModulus
public import FLTForHuman.NumberTheory.NumberField.AdelicCompactness
public import FLTForHuman.NumberTheory.NumberField.GlobalAddChar.Circle
public import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

set_option autoImplicit false
-- The rows' statements bind `letI := adeleBorel`; the pin's `letI` is load-bearing.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel
open NumberField.InfinitePlace NumberField.AdelicHaar Filter Topology
open EisensteinGeneral.Unfolding
open scoped Classical NNReal nonZeroDivisors

namespace AutomorphicForm

/-! ## The `NCTProof` engine of the 872 row -/

namespace NCTProof

section Eis

variable (F : Type) [Field F] [NumberField F]

private theorem Eis_mul_right (f : AdelicGL2 (𝓞 F) F → ℂ) (g k : AdelicGL2 (𝓞 F) F) :
    bruhatSeries f (g * k) = bruhatSeries (fun x => f (x * k)) g := by
  simp only [bruhatSeries, mul_assoc]

private theorem Eis_unipotent_periodic {χ₁ χ₂ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ}
    {f : AdelicGL2 (𝓞 F) F → ℂ}
    (hf : IsInducedSection (𝓞 F) F χ₁ χ₂ f) (β : F) (u : AdeleRing (𝓞 F) F)
    (g : AdelicGL2 (𝓞 F) F) :
    bruhatSeries f (unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) β + u) * g)
      = bruhatSeries f (unipotentGL2 u * g) := by
  unfold bruhatSeries
  have hA : f (unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) β + u) * g)
      = f (unipotentGL2 u * g) := by
    rw [isInducedSection_unipotent_mul hf, isInducedSection_unipotent_mul hf]
  have hterm : ∀ ξ : F,
      f (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) *
        (unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) β + u) * g))
      = (fun ζ : F => f (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ζ) *
          (unipotentGL2 u * g))) (ξ + β) := by
    intro ξ
    simp only [map_add, unipotentGL2_add, mul_assoc]
  have hshift : (∑' ξ : F, (fun ζ : F =>
      f (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ζ) *
        (unipotentGL2 u * g))) (ξ + β))
      = ∑' ζ : F, f (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ζ) *
          (unipotentGL2 u * g)) :=
    (Equiv.addRight β).tsum_eq (f := fun ζ : F =>
      f (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ζ) *
        (unipotentGL2 u * g)))
  rw [hA, tsum_congr hterm, hshift]

private theorem Eis_centralScalar_mul {χ₁ χ₂ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ}
    {f : AdelicGL2 (𝓞 F) F → ℂ}
    (hf : IsInducedSection (𝓞 F) F χ₁ χ₂ f) (hχ : ∀ z, ((χ₁ z : ℂˣ) : ℂ) * ((χ₂ z : ℂˣ) : ℂ) = 1)
    (z : (AdeleRing (𝓞 F) F)ˣ) (g : AdelicGL2 (𝓞 F) F) :
    bruhatSeries f (centralScalar (𝓞 F) F z * g) = bruhatSeries f g := by
  have hz : ∀ g' : AdelicGL2 (𝓞 F) F, f (centralScalar (𝓞 F) F z * g') = f g' := by
    intro g'
    rw [hf _ (centralScalar_mem_adelicBorel (𝓞 F) F z) g', borelDiagFst_centralScalar,
      borelDiagSnd_centralScalar, hχ z, one_mul]
  unfold bruhatSeries
  congr 1
  · exact hz g
  · refine tsum_congr (fun ξ => ?_)
    have hc : adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) *
        centralScalar (𝓞 F) F z
        = centralScalar (𝓞 F) F z * (adelicWeyl (𝓞 F) F *
            unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ)) :=
      (centralScalar_mul_comm z _).symm
    rw [← mul_assoc, hc, mul_assoc, hz]

private theorem Eis_finset_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (f : ι → AdelicGL2 (𝓞 F) F → ℂ) (g : AdelicGL2 (𝓞 F) F)
    (hs : ∀ i ∈ t, Summable (fun ξ : F =>
      f i (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * g))) :
    bruhatSeries (fun x => ∑ i ∈ t, c i * f i x) g = ∑ i ∈ t, c i * bruhatSeries (f i) g := by
  unfold bruhatSeries
  rw [Summable.tsum_finsetSum (fun i hi => (hs i hi).mul_left (c i))]
  simp only [mul_add, Finset.sum_add_distrib, tsum_mul_left]

private theorem whittakerCoefficient_centralScalar_mul (pins : CarrierPins F)
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (ξ : F) (z : (AdeleRing (𝓞 F) F)ˣ) (g : AdelicGL2 (𝓞 F) F) :
    whittakerCoefficient F pins ψ f ξ (centralScalar (𝓞 F) F z * g)
      = whittakerCoefficient F pins ψ (fun x => f (centralScalar (𝓞 F) F z * x)) ξ g := by
  unfold whittakerCoefficient
  congr 1
  funext u
  congr 2
  rw [← mul_assoc, ← centralScalar_mul_comm z (unipotentGL2 u), mul_assoc]

private theorem whittakerCoefficient_mul_right (pins : CarrierPins F)
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (ξ : F) (g k : AdelicGL2 (𝓞 F) F) :
    whittakerCoefficient F pins ψ f ξ (g * k)
      = whittakerCoefficient F pins ψ (fun x => f (x * k)) ξ g := by
  unfold whittakerCoefficient
  simp only [mul_assoc]

end Eis

section BorelCoords

variable (F : Type) [Field F] [NumberField F]

private noncomputable def xB (b : ↥(adelicBorel (𝓞 F) F)) : AdeleRing (𝓞 F) F :=
  ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 1 *
    (((borelDiagSnd b)⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F)

private noncomputable def yB (b : ↥(adelicBorel (𝓞 F) F)) : (AdeleRing (𝓞 F) F)ˣ :=
  borelDiagFst b * (borelDiagSnd b)⁻¹

private theorem scalar_fin_two {A : Type*} [CommRing A] (t : A) :
    Matrix.scalar (Fin 2) t = !![t, 0; 0, t] := by
  ext i j
  rw [Matrix.scalar_apply]
  fin_cases i <;> fin_cases j <;> simp

private theorem diagonal_fin_two' {A : Type*} [CommRing A] (y : A) :
    Matrix.diagonal ![y, 1] = !![y, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem matrix_product_aux {A : Type*} [CommRing A] (x t y : A) :
    !![(1 : A), x; 0, 1] * Matrix.scalar (Fin 2) t * Matrix.diagonal ![y, 1]
      = !![t * y, x * t; 0, t] := by
  rw [scalar_fin_two, diagonal_fin_two', Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem borel_eq_unipotent_mul_central_mul_diagOne (b : ↥(adelicBorel (𝓞 F) F)) :
    (b : AdelicGL2 (𝓞 F) F) = unipotentGL2 (xB F b) * centralScalar (𝓞 F) F (borelDiagSnd b) *
      diagOne (yB F b) := by
  set t : AdeleRing (𝓞 F) F := ((borelDiagSnd b : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) with ht
  set ti : AdeleRing (𝓞 F) F :=
    (((borelDiagSnd b)⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) with hti
  set a : AdeleRing (𝓞 F) F := ((borelDiagFst b : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) with ha
  have h10 : ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 0 = 0 := b.2
  have h00 : ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 0 = a := rfl
  have h11 : ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 1 = t := rfl
  have hinv : t * ti = 1 := by rw [ht, hti]; exact Units.mul_inv _
  have hy : ((yB F b : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) = a * ti := by
    simp only [yB, Units.val_mul, ha, hti]
  have hx : xB F b = ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 1 * ti :=
    rfl
  apply Units.ext
  change ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F))
    = !![1, xB F b; 0, 1] * Matrix.scalar (Fin 2) t *
        Matrix.diagonal ![((yB F b : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F), 1]
  rw [matrix_product_aux, hy, hx]
  ext i j
  fin_cases i <;> fin_cases j
  · change ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 0 = t * (a * ti)
    rw [h00, mul_left_comm, hinv, mul_one]
  · change ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 1
      = ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 1 * ti * t
    rw [mul_assoc, mul_comm ti t, hinv, mul_one]
  · change ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 0 = 0
    exact h10
  · change ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 1 = t
    exact h11

end BorelCoords

section Glue

variable (F : Type) [Field F] [NumberField F]

private theorem yB_mul (b b' : ↥(adelicBorel (𝓞 F) F)) : yB F (b * b') = yB F b * yB F b' := by
  simp only [yB, map_mul, mul_inv]
  rw [mul_mul_mul_comm]

private theorem val_apply_yB (χ : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ) (b : ↥(adelicBorel (𝓞 F) F)) :
    ((χ (yB F b) : ℝˣ) : ℝ) = ((χ (borelDiagFst b) : ℝˣ) : ℝ) / ((χ (borelDiagSnd b) : ℝˣ) : ℝ) := by
  simp only [yB, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

private theorem continuous_borel_val :
    Continuous fun b : ↥(adelicBorel (𝓞 F) F) =>
      ((b : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) :=
  Units.continuous_val.comp continuous_subtype_val

private theorem continuous_borel_inv_val :
    Continuous fun b : ↥(adelicBorel (𝓞 F) F) =>
      (((b : AdelicGL2 (𝓞 F) F)⁻¹ : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) :=
  Units.continuous_coe_inv.comp continuous_subtype_val

private theorem continuous_borelDiagFst :
    Continuous (borelDiagFst : ↥(adelicBorel (𝓞 F) F) → (AdeleRing (𝓞 F) F)ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_borel_val F).matrix_elem 0 0).congr (fun b => rfl)
  · exact ((continuous_borel_inv_val F).matrix_elem 0 0).congr (fun b => rfl)

private theorem continuous_borelDiagSnd :
    Continuous (borelDiagSnd : ↥(adelicBorel (𝓞 F) F) → (AdeleRing (𝓞 F) F)ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_borel_val F).matrix_elem 1 1).congr (fun b => rfl)
  · exact ((continuous_borel_inv_val F).matrix_elem 1 1).congr (fun b => rfl)

private theorem continuous_xB : Continuous (xB F) := by
  refine (((continuous_borel_val F).matrix_elem 0 1).mul
    (Units.continuous_coe_inv.comp (continuous_borelDiagSnd F))).congr (fun b => rfl)

private theorem continuous_yB : Continuous (yB F) := by
  refine ((continuous_borelDiagFst F).mul (continuous_borelDiagSnd F).inv).congr (fun b => rfl)

private theorem exists_isCompact_forall_yB_mem (Ω : Set (AdelicGL2 (𝓞 F) F)) (hΩ : IsCompact Ω) :
    ∃ Y : Set (AdeleRing (𝓞 F) F)ˣ, IsCompact Y ∧
      ∀ (b : ↥(adelicBorel (𝓞 F) F)) (k : AdelicGL2 (𝓞 F) F),
        glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
        (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
        (b : AdelicGL2 (𝓞 F) F) * k ∈ Ω → yB F b ∈ Y := by
  set Kc : Set (AdelicGL2 (𝓞 F) F) := {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
        ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))} with hKc
  have hKc_cpt : IsCompact Kc := isCompact_adelicMaximalCompact F
  set S : Set (AdelicGL2 (𝓞 F) F) :=
    (fun p : AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F => p.1 * p.2⁻¹) '' (Ω ×ˢ Kc) with hS
  have hS_cpt : IsCompact S := (hΩ.prod hKc_cpt).image (continuous_fst.mul continuous_snd.inv)
  have hSB : IsCompact ((Subtype.val : ↥(adelicBorel (𝓞 F) F) → AdelicGL2 (𝓞 F) F) ⁻¹' S) :=
    (LocalIntertwining.ContinuousOnMaximalCompact.isClosed_adelicBorel F).isClosedEmbedding_subtypeVal.isCompact_preimage
      hS_cpt
  refine ⟨yB F '' (Subtype.val ⁻¹' S), hSB.image (continuous_yB F), ?_⟩
  intro b k hk1 hk2 hmem
  refine ⟨b, ?_, rfl⟩
  show (b : AdelicGL2 (𝓞 F) F) ∈ S
  exact ⟨((b : AdelicGL2 (𝓞 F) F) * k, k), ⟨hmem, hk1, hk2⟩, mul_inv_cancel_right _ _⟩

private theorem continuousOn_iwasawaFormula
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : Continuous ψ) (ξ : F)
    (n : ℕ) (m : Fin n → ℕ) (c : Fin n → ℂ → ℂ) (hc : ∀ i, Continuous (c i))
    (a : (i : Fin n) → Fin (m i) → AdelicGL2 (𝓞 F) F → ℂ)
    (ha : ∀ i j, ContinuousOn (a i j) {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
          ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))})
    (𝒥 : (i : Fin n) → Fin (m i) → ℂ → (AdeleRing (𝓞 F) F)ˣ → ℂ)
    (h𝒥c : ∀ i j, ContinuousOn (fun p : ℂ × (AdeleRing (𝓞 F) F)ˣ => 𝒥 i j p.1 p.2)
        ({s : ℂ | 0 < s.re} ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F =>
        if hb : p.2.1 ∈ adelicBorel (𝓞 F) F then
          ψ (algebraMap F (AdeleRing (𝓞 F) F) ξ * xB F ⟨p.2.1, hb⟩) *
            ∑ i, c i p.1 * ∑ j, a i j p.2.2 * 𝒥 i j p.1 (yB F ⟨p.2.1, hb⟩)
        else 0)
      ({s : ℂ | 0 < s.re} ×ˢ ((adelicBorel (𝓞 F) F : Set (AdelicGL2 (𝓞 F) F)) ×ˢ
        {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
          ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))})) := by
  set Kc : Set (AdelicGL2 (𝓞 F) F) := {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
        ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))} with hKc
  set B : Set (AdelicGL2 (𝓞 F) F) := (adelicBorel (𝓞 F) F : Set (AdelicGL2 (𝓞 F) F)) with hB
  set S : Set (ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F) := {s : ℂ | 0 < s.re} ×ˢ (B ×ˢ Kc)
    with hS

  let xT : AdelicGL2 (𝓞 F) F → AdeleRing (𝓞 F) F := fun g =>
    if hg : g ∈ adelicBorel (𝓞 F) F then xB F ⟨g, hg⟩ else 0
  let yT : AdelicGL2 (𝓞 F) F → (AdeleRing (𝓞 F) F)ˣ := fun g =>
    if hg : g ∈ adelicBorel (𝓞 F) F then yB F ⟨g, hg⟩ else 1
  have hxT : ContinuousOn xT B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict xT = fun b : ↥(adelicBorel (𝓞 F) F) => xB F b := by
      funext b
      exact dite_eq_left b.2
    rw [this]
    exact continuous_xB F
  have hyT : ContinuousOn yT B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict yT = fun b : ↥(adelicBorel (𝓞 F) F) => yB F b := by
      funext b
      exact dite_eq_left b.2
    rw [this]
    exact continuous_yB F
  have hπB : ∀ p ∈ S, p.2.1 ∈ B := fun p hp => hp.2.1
  have hπK : ∀ p ∈ S, p.2.2 ∈ Kc := fun p hp => hp.2.2
  have hxS : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F => xT p.2.1) S :=
    hxT.comp continuous_snd.fst.continuousOn hπB
  have hyS : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F => yT p.2.1) S :=
    hyT.comp continuous_snd.fst.continuousOn hπB
  have hsyS : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F => (p.1, yT p.2.1)) S :=
    continuous_fst.continuousOn.prodMk hyS
  have hsy_maps : Set.MapsTo (fun p : ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F =>
      (p.1, yT p.2.1)) S ({s : ℂ | 0 < s.re} ×ˢ Set.univ) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hg : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F × AdelicGL2 (𝓞 F) F =>
      ψ (algebraMap F (AdeleRing (𝓞 F) F) ξ * xT p.2.1) *
        ∑ i, c i p.1 * ∑ j, a i j p.2.2 * 𝒥 i j p.1 (yT p.2.1)) S := by
    refine ContinuousOn.mul (hψ.comp_continuousOn (continuousOn_const.mul hxS)) ?_
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    refine ((hc i).comp continuous_fst).continuousOn.mul ?_
    refine continuousOn_finsetSum _ (fun j _ => ?_)
    exact ((ha i j).comp continuous_snd.snd.continuousOn hπK).mul ((h𝒥c i j).comp hsyS hsy_maps)
  refine hg.congr (fun p hp => ?_)
  have hb : p.2.1 ∈ adelicBorel (𝓞 F) F := hp.2.1
  simp only [xT, yT, dite_eq_left hb]

private theorem exists_summable_majorant
    (n : ℕ) (m : Fin n → ℕ) (c : Fin n → ℂ → ℂ) (hc : ∀ i, Continuous (c i))
    (a : (i : Fin n) → Fin (m i) → AdelicGL2 (𝓞 F) F → ℂ)
    (ha : ∀ i j, ContinuousOn (a i j) {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
          ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))})
    (𝒥 : (i : Fin n) → Fin (m i) → {ξ : F // ξ ≠ 0} → ℂ → (AdeleRing (𝓞 F) F)ˣ → ℂ)
    (h𝒥d : ∀ i j, ∀ (C : Set ℂ) (U : Set (AdeleRing (𝓞 F) F)ˣ), IsCompact C → C ⊆ {s : ℂ | 0 < s.re} →
        IsCompact U →
        ∃ (k : ℕ) (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F), ∀ N : ℕ, ∃ c : ℝ,
          ∀ s ∈ C, ∀ u ∈ U, ∀ (z : (AdeleRing (𝓞 F) F)ˣ) (r : ℝ), 0 < r →
            (z : AdeleRing (𝓞 F) F).2 = 1 →
            (∀ w : InfinitePlace F, Completion.extensionEmbedding w ((z : AdeleRing (𝓞 F) F).1 w) = (r : ℂ)) →
            ∀ ξ : {ξ : F // ξ ≠ 0},
              ((ξ : F) ∉ I → 𝒥 i j ξ s (z * u) = 0) ∧
              ‖𝒥 i j ξ s (z * u)‖ ≤ c * r ^ ((Module.finrank ℚ F : ℝ) * (1 / 2 - s.re)) *
                (max 1 ((|Algebra.norm ℚ (ξ : F)| : ℚ) : ℝ)) ^ k *
                (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + r * |(mixedEmbedding F (ξ : F)).1 w|) ^ (-(N : ℝ))) *
                ∏ w : {w : InfinitePlace F // w.IsComplex},
                  (1 + r * ‖(mixedEmbedding F (ξ : F)).2 w‖) ^ (-(2 * N : ℝ)))
    (C : Set ℂ) (Y : Set (AdeleRing (𝓞 F) F)ˣ) (hC : IsCompact C) (hCsub : C ⊆ {s : ℂ | 0 < s.re})
    (hY : IsCompact Y) :
    ∃ u : {ξ : F // ξ ≠ 0} → ℝ, Summable u ∧
      ∀ (ξ : {ξ : F // ξ ≠ 0}), ∀ s ∈ C, ∀ k : AdelicGL2 (𝓞 F) F,
        glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
        (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
        ∀ y ∈ Y, ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s y‖ ≤ u ξ := by
  set Kc : Set (AdelicGL2 (𝓞 F) F) := {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
        ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))} with hKc
  have hKc_cpt : IsCompact Kc := isCompact_adelicMaximalCompact F

  have hcb : ∀ i, ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ s ∈ C, ‖c i s‖ ≤ Mc := by
    intro i
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hc i).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s hs).trans (le_max_left _ _)⟩
  choose Mc hMc0 hMc using hcb
  have hab : ∀ i j, ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ k ∈ Kc, ‖a i j k‖ ≤ Ma := by
    intro i j
    obtain ⟨M, hM⟩ := hKc_cpt.exists_bound_of_continuousOn (ha i j)
    exact ⟨max M 0, le_max_right _ _, fun k hk => (hM k hk).trans (le_max_left _ _)⟩
  choose Ma hMa0 hMa using hab

  choose kk II hd using fun i j => h𝒥d i j C Y hC hCsub hY
  choose N₀ hN₀ using fun i j =>
    NumberField.mixedEmbedding.exists_forall_tsum_fractionalIdeal_weight_le_rpow_neg F (II i j) (kk i j) 0 1 one_pos
  choose cc hcc using fun i j => hd i j (N₀ i j)
  choose Cst hCst using fun i j => hN₀ i j (N₀ i j) le_rfl

  let wt : (i : Fin n) → Fin (m i) → F → ℝ := fun i j ξ =>
    (max 1 ((|Algebra.norm ℚ ξ| : ℚ) : ℝ)) ^ kk i j *
      (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + 1 * |(mixedEmbedding F ξ).1 w|) ^ (-(N₀ i j : ℝ))) *
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        (1 + 1 * ‖(mixedEmbedding F ξ).2 w‖) ^ (-(2 * N₀ i j : ℝ))
  have hwt0 : ∀ i j ξ, 0 ≤ wt i j ξ := by
    intro i j ξ
    simp only [wt]
    positivity
  let g : (i : Fin n) → Fin (m i) → {ξ : F // ξ ≠ 0} → ℝ := fun i j ξ =>
    if (ξ : F) ∈ II i j then wt i j ξ else 0
  have hg0 : ∀ i j ξ, 0 ≤ g i j ξ := by
    intro i j ξ
    simp only [g]
    split_ifs
    · exact hwt0 i j ξ
    · exact le_rfl

  have hg_summ : ∀ i j, Summable (g i j) := by
    intro i j
    obtain ⟨hS, -⟩ := hCst i j 1 le_rfl
    let ι : {ξ : F // ξ ≠ 0 ∧ ξ ∈ II i j} → {ξ : F // ξ ≠ 0} := fun ξ => ⟨ξ.1, ξ.2.1⟩
    have hι : Function.Injective ι := by
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    have hsupp : ∀ x, x ∉ Set.range ι → g i j x = 0 := by
      intro x hx
      simp only [g]
      rw [ite_eq_right]
      intro hxI
      exact hx ⟨⟨x.1, x.2, hxI⟩, rfl⟩
    refine (hι.summable_iff hsupp).mp ?_
    have hcomp : g i j ∘ ι = fun ξ => wt i j ξ.1 := by
      funext ξ
      simp only [Function.comp_apply, g, ι, ite_eq_left ξ.2.2]
    rw [hcomp]
    exact hS

  have hJ : ∀ i j (ξ : {ξ : F // ξ ≠ 0}), ∀ s ∈ C, ∀ y ∈ Y,
      ‖𝒥 i j ξ s y‖ ≤ max (cc i j) 0 * g i j ξ := by
    intro i j ξ s hs y hy
    have h1 : ((1 : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F).2 = 1 := rfl
    have h2 : ∀ w : InfinitePlace F,
        Completion.extensionEmbedding w (((1 : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F).1 w)
          = ((1 : ℝ) : ℂ) := by
      intro w
      rw [Complex.ofReal_one]
      exact map_one (Completion.extensionEmbedding w)
    obtain ⟨hzero, hbd⟩ := hcc i j s hs y hy 1 1 one_pos h1 h2 ξ
    rw [one_mul] at hzero hbd
    by_cases hξ : (ξ : F) ∈ II i j
    · have hg : g i j ξ = wt i j ξ := ite_eq_left hξ
      rw [hg]
      calc ‖𝒥 i j ξ s y‖ ≤ _ := hbd
        _ = cc i j * wt i j ξ := by
          simp only [wt, Real.one_rpow]
          ring
        _ ≤ max (cc i j) 0 * wt i j ξ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hwt0 i j ξ)
    · rw [hzero hξ, norm_zero]
      exact mul_nonneg (le_max_right _ _) (hg0 i j ξ)
  refine ⟨fun ξ => ∑ i, Mc i * ∑ j, Ma i j * (max (cc i j) 0 * g i j ξ), ?_, ?_⟩
  · refine summable_sum (fun i _ => ?_)
    refine Summable.mul_left (Mc i) ?_
    refine summable_sum (fun j _ => ?_)
    exact ((hg_summ i j).mul_left _).mul_left _
  · intro ξ s hs k hk1 hk2 y hy
    have hk : k ∈ Kc := ⟨hk1, hk2⟩
    calc ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s y‖
        ≤ ∑ i, ‖c i s * ∑ j, a i j k * 𝒥 i j ξ s y‖ := norm_sum_le _ _
      _ ≤ ∑ i, Mc i * ∑ j, Ma i j * (max (cc i j) 0 * g i j ξ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul]
        refine mul_le_mul (hMc i s hs) ?_ (norm_nonneg _) (hMc0 i)
        calc ‖∑ j, a i j k * 𝒥 i j ξ s y‖ ≤ ∑ j, ‖a i j k * 𝒥 i j ξ s y‖ := norm_sum_le _ _
          _ ≤ ∑ j, Ma i j * (max (cc i j) 0 * g i j ξ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [norm_mul]
            exact mul_le_mul (hMa i j k hk) (hJ i j ξ s hs y hy) (norm_nonneg _) (hMa0 i j)

private theorem exists_tsum_norm_le_mul_rpow_neg
    (n : ℕ) (m : Fin n → ℕ) (c : Fin n → ℂ → ℂ) (hc : ∀ i, Continuous (c i))
    (a : (i : Fin n) → Fin (m i) → AdelicGL2 (𝓞 F) F → ℂ)
    (ha : ∀ i j, ContinuousOn (a i j) {k | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
          ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))})
    (𝒥 : (i : Fin n) → Fin (m i) → {ξ : F // ξ ≠ 0} → ℂ → (AdeleRing (𝓞 F) F)ˣ → ℂ)
    (h𝒥e : ∀ i j (ξ : {ξ : F // ξ ≠ 0}) (η : Fˣ) (s : ℂ) (y : (AdeleRing (𝓞 F) F)ˣ), 0 < s.re →
        𝒥 i j ξ s (Units.map (algebraMap F (AdeleRing (𝓞 F) F)) η * y)
          = 𝒥 i j ⟨(ξ : F) * η, mul_ne_zero ξ.2 η.ne_zero⟩ s y)
    (h𝒥d : ∀ i j, ∀ (C : Set ℂ) (U : Set (AdeleRing (𝓞 F) F)ˣ), IsCompact C → C ⊆ {s : ℂ | 0 < s.re} →
        IsCompact U →
        ∃ (k : ℕ) (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F), ∀ N : ℕ, ∃ c : ℝ,
          ∀ s ∈ C, ∀ u ∈ U, ∀ (z : (AdeleRing (𝓞 F) F)ˣ) (r : ℝ), 0 < r →
            (z : AdeleRing (𝓞 F) F).2 = 1 →
            (∀ w : InfinitePlace F, Completion.extensionEmbedding w ((z : AdeleRing (𝓞 F) F).1 w) = (r : ℂ)) →
            ∀ ξ : {ξ : F // ξ ≠ 0},
              ((ξ : F) ∉ I → 𝒥 i j ξ s (z * u) = 0) ∧
              ‖𝒥 i j ξ s (z * u)‖ ≤ c * r ^ ((Module.finrank ℚ F : ℝ) * (1 / 2 - s.re)) *
                (max 1 ((|Algebra.norm ℚ (ξ : F)| : ℚ) : ℝ)) ^ k *
                (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + r * |(mixedEmbedding F (ξ : F)).1 w|) ^ (-(N : ℝ))) *
                ∏ w : {w : InfinitePlace F // w.IsComplex},
                  (1 + r * ‖(mixedEmbedding F (ξ : F)).2 w‖) ^ (-(2 * N : ℝ)))
    (C : Set ℂ) (Y : Set (AdeleRing (𝓞 F) F)ˣ) (c' : ℝ) (N : ℕ) (hC : IsCompact C)
    (hCsub : C ⊆ {s : ℂ | 0 < s.re}) (hY : IsCompact Y) (hc' : 0 < c') :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∃ M : ℝ, ∀ s ∈ C, ∀ k : AdelicGL2 (𝓞 F) F,
      glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
      (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
      ∀ y₀ ∈ Y, ∀ y₁ : (AdeleRing (𝓞 F) F)ˣ, c' ≤ ((α y₁ : ℝˣ) : ℝ) →
        Summable (fun ξ : {ξ : F // ξ ≠ 0} => ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (y₁ * y₀)‖) ∧
        ∑' ξ : {ξ : F // ξ ≠ 0}, ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (y₁ * y₀)‖
          ≤ M * ((α y₁ : ℝˣ) : ℝ) ^ (-(N : ℝ)) := by
  intro α

  obtain ⟨U', hU'c, hL⟩ :=
    (NumberField.exists_isCompact_forall_tsum_le_mul_rpow_neg_of_principal_equivariant_of_dilation_bound F) Y hY

  have hd0 := fun i j => h𝒥d i j C U' hC hCsub hU'c
  choose kk II hd1 using hd0
  choose cc hd using hd1

  obtain ⟨σ₁, hσ₁⟩ := (hC.image Complex.continuous_re).bddBelow
  obtain ⟨σ₂, hσ₂⟩ := (hC.image Complex.continuous_re).bddAbove

  have hL1 := fun i j => hL (kk i j) (II i j) σ₁ σ₂ c' N hc'
  choose Nd MM hM using hL1

  have hcb := fun i => hC.exists_bound_of_continuousOn (hc i).continuousOn
  choose Mc hMc using hcb
  have hKc : IsCompact {k : AdelicGL2 (𝓞 F) F | glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
      ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))} :=
    isCompact_adelicMaximalCompact F
  have hab := fun i j => hKc.exists_bound_of_continuousOn (ha i j)
  choose Ma hMa using hab
  refine ⟨∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 * MM i j (cc i j (Nd i j)), ?_⟩
  intro s hs k hk1 hk2 y₀ hy₀ y₁ hy₁
  have hs' : 0 < s.re := hCsub hs
  have hσs1 : σ₁ ≤ s.re := hσ₁ (Set.mem_image_of_mem _ hs)
  have hσs2 : s.re ≤ σ₂ := hσ₂ (Set.mem_image_of_mem _ hs)

  have hij : ∀ i j, Summable (fun ξ : {ξ : F // ξ ≠ 0} => ‖𝒥 i j ξ s (y₁ * y₀)‖) ∧
      ∑' ξ : {ξ : F // ξ ≠ 0}, ‖𝒥 i j ξ s (y₁ * y₀)‖
        ≤ MM i j (cc i j (Nd i j)) * ((α y₁ : ℝˣ) : ℝ) ^ (-(N : ℝ)) := by
    intro i j
    refine hM i j (cc i j (Nd i j)) (fun ξ y => ‖𝒥 i j ξ s y‖) s.re hσs1 hσs2 (fun _ _ => norm_nonneg _)
      (fun ξ η y => congrArg norm (h𝒥e i j ξ η s y hs')) ?_ y₁ y₀ hy₀ hy₁
    intro u hu z r hr hz2 hz1 ξ
    obtain ⟨h1, h2⟩ := hd i j (Nd i j) s hs u hu z r hr hz2 hz1 ξ
    exact ⟨fun h => by rw [h1 h, norm_zero], h2⟩

  have hbd : ∀ ξ : {ξ : F // ξ ≠ 0}, ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (y₁ * y₀)‖ ≤
      ∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 * ‖𝒥 i j ξ s (y₁ * y₀)‖ := by
    intro ξ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    refine mul_le_mul ((hMc i s hs).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMa i j k ⟨hk1, hk2⟩).trans (le_max_left _ _)) (norm_nonneg _)

  have hBsum : HasSum (fun ξ : {ξ : F // ξ ≠ 0} =>
      ∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 * ‖𝒥 i j ξ s (y₁ * y₀)‖)
      (∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 *
        ∑' ξ : {ξ : F // ξ ≠ 0}, ‖𝒥 i j ξ s (y₁ * y₀)‖) :=
    hasSum_sum fun i _ => HasSum.mul_left _ (hasSum_sum fun j _ => HasSum.mul_left _ (hij i j).1.hasSum)
  have hSum : Summable (fun ξ : {ξ : F // ξ ≠ 0} =>
      ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (y₁ * y₀)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hBsum.summable
  refine ⟨hSum, ?_⟩
  calc ∑' ξ : {ξ : F // ξ ≠ 0}, ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (y₁ * y₀)‖
      ≤ ∑' ξ : {ξ : F // ξ ≠ 0},
          ∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 * ‖𝒥 i j ξ s (y₁ * y₀)‖ :=
        hSum.tsum_le_tsum hbd hBsum.summable
    _ = ∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 *
          ∑' ξ : {ξ : F // ξ ≠ 0}, ‖𝒥 i j ξ s (y₁ * y₀)‖ := hBsum.tsum_eq
    _ ≤ ∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 *
          (MM i j (cc i j (Nd i j)) * ((α y₁ : ℝˣ) : ℝ) ^ (-(N : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hij i j).2 (le_max_right _ _)
    _ = (∑ i, max (Mc i) 0 * ∑ j, max (Ma i j) 0 * MM i j (cc i j (Nd i j))) *
          ((α y₁ : ℝˣ) : ℝ) ^ (-(N : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        ring

end Glue

section Main

variable (F : Type) [Field F] [NumberField F]

private theorem main :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (_hψ : IsGlobalAddChar F ψ)
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g)),
    let E : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h =>
      φ s h + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F *
        unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h)
    let hgt : ↥(adelicBorel (𝓞 F) F) → ℝ := fun b =>
      ((α (borelDiagFst b) : ℝˣ) : ℝ) / ((α (borelDiagSnd b) : ℝˣ) : ℝ)
    ∃ 𝒲 : {ξ : F // ξ ≠ 0} → ℂ → AdelicGL2 (𝓞 F) F → ℂ,
      (∀ (ξ : {ξ : F // ξ ≠ 0}) (h : AdelicGL2 (𝓞 F) F),
        AnalyticOnNhd ℂ (fun s => 𝒲 ξ s h) {s : ℂ | 0 < s.re}) ∧
      (∀ (ξ : {ξ : F // ξ ≠ 0}) (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 < s.re →
        𝒲 ξ s h = whittakerCoefficient F (productionPins F) ψ (E s) (ξ : F) h) ∧
      (∀ ξ : {ξ : F // ξ ≠ 0}, ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => 𝒲 ξ p.1 p.2)
        ({s : ℂ | 0 < s.re} ×ˢ Set.univ)) ∧
      (∀ (C : Set ℂ) (Ω : Set (AdelicGL2 (𝓞 F) F)), IsCompact C → C ⊆ {s : ℂ | 0 < s.re} → IsCompact Ω →
        ∃ u : {ξ : F // ξ ≠ 0} → ℝ, Summable u ∧
          ∀ (ξ : {ξ : F // ξ ≠ 0}), ∀ s ∈ C, ∀ h ∈ Ω, ‖𝒲 ξ s h‖ ≤ u ξ) ∧
      (∀ (C : Set ℂ) (Ω : Set (AdelicGL2 (𝓞 F) F)) (c' : ℝ) (N : ℕ),
        IsCompact C → C ⊆ {s : ℂ | 0 < s.re} → IsCompact Ω → 0 < c' →
        ∃ M : ℝ, ∀ s ∈ C, ∀ (b : ↥(adelicBorel (𝓞 F) F)) (ω : AdelicGL2 (𝓞 F) F),
          ω ∈ Ω → c' ≤ hgt b →
            Summable (fun ξ : {ξ : F // ξ ≠ 0} => ‖𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖) ∧
            ∑' ξ : {ξ : F // ξ ≠ 0}, ‖𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ ≤ M * (hgt b) ^ (-(N : ℝ))) := by
  intro α hα ψ hψ φ hφ hφK hφf hφjc hφhol
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := adeleBorel (𝓞 F) F
  classical

  obtain ⟨n, c, ψf, hc, hψf, hψfK, hψff, hψfjc, hψfhol, hψfflat, hφsum⟩ :=
    AutomorphicForm.exists_flat_isInducedSection_sum_eq_of_differentiable_family F hα 1 1 φ hφ hφK hφf hφjc hφhol

  have hψc0 : ∀ i, Continuous (ψf i 0) := fun i => (hψfjc i).comp (Continuous.prodMk_right 0)
  choose m e a he ha hexp using fun i =>
    AutomorphicForm.exists_forall_rightTranslate_eq_sum_mul_of_isArchKFinite_of_isKfSmooth F (ψf i 0)
      (hψfK i 0) (hψff i 0) (hψc0 i)
  have hind_e : ∀ i j, IsInducedSection (𝓞 F) F (etaFst 1 α hα 0) (etaSnd 1 α hα 0) (e i j) := by
    intro i j
    obtain ⟨nn, cc, kk, _hkk, heq⟩ := (he i j).1
    rw [heq]
    exact B1Proof.isInducedSection_finset_sum Finset.univ cc (fun l x => ψf i 0 (x * kk l))
      (fun l _ => (hψf i 0).rightTranslate (kk l))
  have hcont_e : ∀ i j, Continuous (e i j) := by
    intro i j
    obtain ⟨nn, cc, kk, _hkk, heq⟩ := (he i j).1
    rw [heq]
    exact continuous_finsetSum _ (fun l _ => continuous_const.mul ((hψc0 i).comp (continuous_mul_const _)))

  choose E hE0 hEind hEK hEf hEjc hEhol hEflat using fun i j =>
    AutomorphicForm.exists_flat_isInducedSection_family_eq_of_isInducedSection F hα 1 1 0 (e i j)
      (hind_e i j) (he i j).2.1 (he i j).2.2 (hcont_e i j)

  have hexpand : ∀ i (s : ℂ) (k : AdelicGL2 (𝓞 F) F), B1Proof.IsK F k →
      (fun x => ψf i s (x * k)) = fun x => ∑ j, a i j k * E i j s x := by
    intro i s k hk
    refine B1Proof.eq_of_isInducedSection_of_eqOn_K F ((hψf i s).rightTranslate k)
      (B1Proof.isInducedSection_finset_sum Finset.univ (fun j => a i j k) (fun j => E i j s)
        (fun j _ => hEind i j s)) ?_
    intro k' hk'
    have h1 : ψf i s (k' * k) = ψf i 0 (k' * k) :=
      hψfflat i s 0 (k' * k) (B1Proof.isK_mul F hk' hk).1 (B1Proof.isK_mul F hk' hk).2
    show ψf i s (k' * k) = ∑ j, a i j k * E i j s k'
    rw [h1, hexp i k hk.1 hk.2 k']
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hE0 i j, hEflat i j 0 s k' hk'.1 hk'.2]

  choose 𝒥 h𝒥a h𝒥b h𝒥c h𝒥e h𝒥d using fun i j =>
    AutomorphicForm.exists_whittakerCoefficient_diagOne_continuation_of_flat_family F hα ψ hψ (E i j)
      (hEind i j) (hEK i j) (hEf i j) (hEjc i j) (hEhol i j) (hEflat i j)

  choose bI kI hbI hkI1 hkI2 hdecI using fun g : AdelicGL2 (𝓞 F) F =>
    AutomorphicForm.exists_mem_adelicBorel_mul_eq F g
  let Φ : {ξ : F // ξ ≠ 0} → ℂ → ↥(adelicBorel (𝓞 F) F) → AdelicGL2 (𝓞 F) F → ℂ := fun ξ s b k =>
    ψ (algebraMap F (AdeleRing (𝓞 F) F) (ξ : F) * xB F b) * ∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (yB F b)
  let 𝒲 : {ξ : F // ξ ≠ 0} → ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun ξ s h => Φ ξ s ⟨bI h, hbI h⟩ (kI h)
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re

  have hcentral : ∀ (s : ℂ) (z : (AdeleRing (𝓞 F) F)ˣ),
      ((etaFst 1 α hα s z : ℂˣ) : ℂ) * ((etaSnd 1 α hα s z : ℂˣ) : ℂ) = 1 := by
    intro s z
    rw [← Units.val_mul, etaFst_mul_etaSnd]
    simp
  have hW : ∀ (ξ : {ξ : F // ξ ≠ 0}) (s : ℂ), 1 < s.re →
      ∀ (b : ↥(adelicBorel (𝓞 F) F)) (k : AdelicGL2 (𝓞 F) F), B1Proof.IsK F k →
      whittakerCoefficient F (productionPins F) ψ (bruhatSeries (φ s)) (ξ : F)
        ((b : AdelicGL2 (𝓞 F) F) * k) = Φ ξ s b k := by
    intro ξ s hs b k hk
    have hs' : 1 / 2 < s.re := by linarith

    rw [whittakerCoefficient_mul_right]
    have hEk : (fun x => bruhatSeries (φ s) (x * k)) = bruhatSeries (fun x => φ s (x * k)) := by
      funext x; exact Eis_mul_right F (φ s) x k
    rw [hEk]

    have hRk : (fun x => φ s (x * k)) = fun x => ∑ i, c i s * ∑ j, a i j k * E i j s x := by
      funext x
      rw [hφsum s (x * k)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := congrFun (hexpand i s k hk) x
      beta_reduce at this
      rw [this]
    have hRind : IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s)
        (fun x => φ s (x * k)) :=
      (hφ s).rightTranslate k

    rw [borel_eq_unipotent_mul_central_mul_diagOne F b, mul_assoc]
    unfold productionPins
    rw [AutomorphicForm.whittakerCoefficient_unipotentGL2_mul F _ _ _ ψ hψ.principalInvariant _ _
      (fun β u => Eis_unipotent_periodic F hRind β u _)]
    rw [whittakerCoefficient_centralScalar_mul]
    have hEz : (fun x => bruhatSeries (fun x => φ s (x * k)) (centralScalar (𝓞 F) F (borelDiagSnd b) * x))
        = bruhatSeries (fun x => φ s (x * k)) := by
      funext x; exact Eis_centralScalar_mul F hRind (hcentral s) _ x
    rw [hEz, hRk]

    have hsumm : ∀ i j (g : AdelicGL2 (𝓞 F) F), Summable (fun ξ' : F =>
        E i j s (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ') * g)) := by
      intro i j g
      exact (AutomorphicForm.bruhatTransversal_summand_norm_summable_of_re_gt_half F hα 1 1
        B1Proof.isUnitaryChar_one B1Proof.isUnitaryChar_one s hs' (E i j s) (hEind i j s)
        ((hEjc i j).comp (Continuous.prodMk_right s)) g).of_norm
    have hEisLin : bruhatSeries (fun x => ∑ i, c i s * ∑ j, a i j k * E i j s x)
        = fun x => ∑ i, c i s * ∑ j, a i j k * bruhatSeries (E i j s) x := by
      funext x
      have hinner : ∀ i, Summable (fun ξ' : F => (fun y => ∑ j, a i j k * E i j s y)
          (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ') * x)) := by
        intro i
        exact summable_sum (fun j _ => (hsumm i j x).mul_left (a i j k))
      rw [Eis_finset_sum F Finset.univ (fun i => c i s) (fun i y => ∑ j, a i j k * E i j s y) x
        (fun i _ => hinner i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Eis_finset_sum F Finset.univ (fun j => a i j k) (fun j => E i j s) x (fun j _ => hsumm i j x)]
    rw [hEisLin]
    have hEc : ∀ i j, Continuous (bruhatSeries (E i j s)) := by
      intro i j
      exact ((hEjc i j).comp (Continuous.prodMk_right s)).add
        (AutomorphicForm.continuous_bruhatTransversal_tsum_of_re_gt_half F hα 1 1
          B1Proof.isUnitaryChar_one B1Proof.isUnitaryChar_one s hs' (E i j s) (hEind i j s)
          ((hEjc i j).comp (Continuous.prodMk_right s)))
    rw [AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous F _ _ _ ψ hψ.continuous n
      (fun i y => ∑ j, a i j k * bruhatSeries (E i j s) y)
      (fun i => continuous_finsetSum _ (fun j _ => continuous_const.mul (hEc i j)))
      (fun i => c i s)]
    simp only [Φ]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous F _ _ _ ψ hψ.continuous (m i)
      (fun j => bruhatSeries (E i j s)) (fun j => hEc i j) (fun j => a i j k)]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hb' := h𝒥b i j ξ s (yB F b) hs
    unfold productionPins at hb'
    rw [hb']
    rfl

  have hΦan : ∀ (ξ : {ξ : F // ξ ≠ 0}) (b : ↥(adelicBorel (𝓞 F) F)) (k : AdelicGL2 (𝓞 F) F),
      AnalyticOnNhd ℂ (fun s => Φ ξ s b k) {s : ℂ | 0 < s.re} := by
    intro ξ b k s hs
    simp only [Φ]
    refine analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
    refine ((hc i).analyticAt s).mul ?_
    refine Finset.analyticAt_fun_sum _ (fun j _ => ?_)
    exact analyticAt_const.mul (h𝒥a i j ξ (yB F b) s hs)
  have hwd : ∀ (ξ : {ξ : F // ξ ≠ 0}) (b b' : ↥(adelicBorel (𝓞 F) F))
      (k k' : AdelicGL2 (𝓞 F) F),
      B1Proof.IsK F k → B1Proof.IsK F k' → (b : AdelicGL2 (𝓞 F) F) * k = (b' : AdelicGL2 (𝓞 F) F) * k' →
      ∀ s : ℂ, 0 < s.re → Φ ξ s b k = Φ ξ s b' k' := by
    intro ξ b b' k k' hk hk' hbk s hs
    have hpc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
    have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by
      show (0 : ℝ) < (2 : ℂ).re
      norm_num
    have hev : (fun s => Φ ξ s b k) =ᶠ[𝓝 (2 : ℂ)] fun s => Φ ξ s b' k' := by
      have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2' : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
        show (1 : ℝ) < (2 : ℂ).re
        norm_num
      filter_upwards [hopen.mem_nhds h2'] with t ht
      rw [← hW ξ t ht b k hk, ← hW ξ t ht b' k' hk', hbk]
    exact (hΦan ξ b k).eqOn_of_preconnected_of_eventuallyEq (hΦan ξ b' k') hpc h2 hev hs
  have hψ1 : ∀ x, ‖ψ x‖ = 1 := norm_apply_eq_one_of_isGlobalAddChar F hψ
  have hnormΦ : ∀ (ξ : {ξ : F // ξ ≠ 0}) (s : ℂ) (b : ↥(adelicBorel (𝓞 F) F))
      (k : AdelicGL2 (𝓞 F) F),
      ‖Φ ξ s b k‖ = ‖∑ i, c i s * ∑ j, a i j k * 𝒥 i j ξ s (yB F b)‖ := by
    intro ξ s b k
    simp only [Φ, norm_mul, hψ1, one_mul]
  intro E hgt
  refine ⟨𝒲, ?_, ?_, ?_, ?_, ?_⟩

  · intro ξ h
    exact hΦan ξ ⟨bI h, hbI h⟩ (kI h)

  · intro ξ s h hs
    show Φ ξ s ⟨bI h, hbI h⟩ (kI h) =
      whittakerCoefficient F (productionPins F) ψ (bruhatSeries (φ s)) (ξ : F) h
    conv_rhs => rw [hdecI h]
    exact (hW ξ s hs ⟨bI h, hbI h⟩ (kI h) ⟨hkI1 h, hkI2 h⟩).symm

  · intro ξ
    refine AutomorphicForm.continuousOn_of_forall_apply_borel_mul_eq_of_continuousOn F {s : ℂ | 0 < s.re} hU
      (fun s h => 𝒲 ξ s h)
      (fun s g k => if hg : g ∈ adelicBorel (𝓞 F) F then Φ ξ s ⟨g, hg⟩ k else 0) ?_ ?_
    · exact continuousOn_iwasawaFormula F ψ hψ.continuous (ξ : F) n m c (fun i => (hc i).continuous) a ha
        (fun i j => 𝒥 i j ξ) (fun i j => h𝒥c i j ξ)
    · intro s hs g hg k hk1 hk2
      have h := hwd ξ ⟨bI (g * k), hbI (g * k)⟩ ⟨g, hg⟩ (kI (g * k)) k
        ⟨hkI1 (g * k), hkI2 (g * k)⟩ ⟨hk1, hk2⟩ (hdecI (g * k)).symm s hs
      show 𝒲 ξ s (g * k) = (if hg : g ∈ adelicBorel (𝓞 F) F then Φ ξ s ⟨g, hg⟩ k else 0)
      rw [dite_eq_left hg]
      exact h

  · intro C Ω hC hCsub hΩ
    obtain ⟨Y, hY, hYmem⟩ := exists_isCompact_forall_yB_mem F Ω hΩ
    obtain ⟨u, hu, hbound⟩ := exists_summable_majorant F n m c (fun i => (hc i).continuous) a ha 𝒥 h𝒥d
      C Y hC hCsub hY
    refine ⟨u, hu, fun ξ s hs h hh => ?_⟩
    show ‖Φ ξ s ⟨bI h, hbI h⟩ (kI h)‖ ≤ u ξ
    rw [hnormΦ]
    exact hbound ξ s hs (kI h) (hkI1 h) (hkI2 h) _
      (hYmem ⟨bI h, hbI h⟩ (kI h) (hkI1 h) (hkI2 h) (by rw [← hdecI h]; exact hh))

  · intro C Ω c' N hC hCsub hΩ hc'
    obtain ⟨Y, hY, hYmem⟩ := exists_isCompact_forall_yB_mem F Ω hΩ
    obtain ⟨M, hM⟩ := exists_tsum_norm_le_mul_rpow_neg F n m c (fun i => (hc i).continuous) a ha 𝒥 h𝒥e h𝒥d
      C Y c' N hC hCsub hY hc'
    refine ⟨M, fun s hs b ω hω hb => ?_⟩
    have hkω : B1Proof.IsK F (kI ω) := ⟨hkI1 ω, hkI2 ω⟩
    have hprod : ((b * ⟨bI ω, hbI ω⟩ : ↥(adelicBorel (𝓞 F) F)) : AdelicGL2 (𝓞 F) F) * kI ω
        = (b : AdelicGL2 (𝓞 F) F) * ω := by
      rw [Subgroup.coe_mul, mul_assoc, ← hdecI ω]
    have key : ∀ ξ : {ξ : F // ξ ≠ 0},
        𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω) = Φ ξ s (b * ⟨bI ω, hbI ω⟩) (kI ω) := by
      intro ξ
      show Φ ξ s ⟨bI ((b : AdelicGL2 (𝓞 F) F) * ω), hbI _⟩ (kI ((b : AdelicGL2 (𝓞 F) F) * ω)) = _
      exact hwd ξ _ _ _ _ ⟨hkI1 _, hkI2 _⟩ hkω (by rw [← hdecI, hprod]) s (hCsub hs)
    have hnorm : (fun ξ : {ξ : F // ξ ≠ 0} => ‖𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖)
        = fun ξ => ‖∑ i, c i s * ∑ j, a i j (kI ω) * 𝒥 i j ξ s (yB F b * yB F ⟨bI ω, hbI ω⟩)‖ := by
      funext ξ
      rw [key, hnormΦ, yB_mul]
    have hhgt : hgt b = ((α (yB F b) : ℝˣ) : ℝ) := (val_apply_yB F α b).symm
    rw [hnorm, hhgt]
    rw [hhgt] at hb
    exact hM s hs (kI ω) (hkI1 ω) (hkI2 ω) (yB F ⟨bI ω, hbI ω⟩)
      (hYmem ⟨bI ω, hbI ω⟩ (kI ω) (hkI1 ω) (hkI2 ω) (by rw [← hdecI ω]; exact hω)) (yB F b) hb

end Main

end NCTProof

theorem exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family
    (F : Type) [Field F] [NumberField F] :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (_hψ : IsGlobalAddChar F ψ)
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g)),
    let E : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h =>
      φ s h + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F *
        unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h)
    let hgt : ↥(adelicBorel (𝓞 F) F) → ℝ := fun b =>
      ((α (borelDiagFst b) : ℝˣ) : ℝ) / ((α (borelDiagSnd b) : ℝˣ) : ℝ)
    ∃ 𝒲 : {ξ : F // ξ ≠ 0} → ℂ → AdelicGL2 (𝓞 F) F → ℂ,
      (∀ (ξ : {ξ : F // ξ ≠ 0}) (h : AdelicGL2 (𝓞 F) F),
        AnalyticOnNhd ℂ (fun s => 𝒲 ξ s h) {s : ℂ | 0 < s.re}) ∧
      (∀ (ξ : {ξ : F // ξ ≠ 0}) (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 < s.re →
        𝒲 ξ s h = whittakerCoefficient F (productionPins F) ψ (E s) (ξ : F) h) ∧
      (∀ ξ : {ξ : F // ξ ≠ 0}, ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => 𝒲 ξ p.1 p.2)
        ({s : ℂ | 0 < s.re} ×ˢ Set.univ)) ∧
      (∀ (C : Set ℂ) (Ω : Set (AdelicGL2 (𝓞 F) F)), IsCompact C → C ⊆ {s : ℂ | 0 < s.re} → IsCompact Ω →
        ∃ u : {ξ : F // ξ ≠ 0} → ℝ, Summable u ∧
          ∀ (ξ : {ξ : F // ξ ≠ 0}), ∀ s ∈ C, ∀ h ∈ Ω, ‖𝒲 ξ s h‖ ≤ u ξ) ∧
      (∀ (C : Set ℂ) (Ω : Set (AdelicGL2 (𝓞 F) F)) (c' : ℝ) (N : ℕ),
        IsCompact C → C ⊆ {s : ℂ | 0 < s.re} → IsCompact Ω → 0 < c' →
        ∃ M : ℝ, ∀ s ∈ C, ∀ (b : ↥(adelicBorel (𝓞 F) F)) (ω : AdelicGL2 (𝓞 F) F),
          ω ∈ Ω → c' ≤ hgt b →
            Summable (fun ξ : {ξ : F // ξ ≠ 0} => ‖𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖) ∧
            ∑' ξ : {ξ : F // ξ ≠ 0}, ‖𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ ≤ M * (hgt b) ^ (-(N : ℝ))) :=
  NCTProof.main F

/-! ## The `B2Proof` helpers and headline of the 274 row -/

namespace B2Proof

section Helpers

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem isIdeleClassChar_one : IsIdeleClassChar R K (1 : (AdeleRing R K)ˣ →* ℂˣ) := by
  intro x; simp

end Helpers

theorem closedBall_subset_re_pos {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    Metric.closedBall s₀ (s₀.re / 2) ⊆ {s : ℂ | 0 < s.re} := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  simp only [Set.mem_ofPred_eq]
  have h1 : |(z - s₀).re| ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
  rw [dist_eq_norm] at hz
  have h2 : |z.re - s₀.re| ≤ s₀.re / 2 := by simpa [Complex.sub_re] using h1.trans hz
  have := (abs_le.mp h2).1
  linarith

variable (F : Type) [Field F] [NumberField F]

theorem main :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g)),
    letI := adeleBorel (𝓞 F) F
    let E : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h =>
      φ s h + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F *
        unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h)
    let hgt : ↥(adelicBorel (𝓞 F) F) → ℝ := fun b =>
      ((α (borelDiagFst b) : ℝˣ) : ℝ) / ((α (borelDiagSnd b) : ℝˣ) : ℝ)
    ∃ Wnc : ℂ → AdelicGL2 (𝓞 F) F → ℂ,
      (∀ h : AdelicGL2 (𝓞 F) F, AnalyticOnNhd ℂ (fun s => Wnc s h) {s : ℂ | 0 < s.re}) ∧
      (∀ (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 / 2 < s.re →
        Wnc s h = E s h -
          constantTerm (ProbabilityTheory.cond (adelicAddHaar (𝓞 F) F) (adelicBox F))
            unipotentGL2 (E s) h) ∧
      ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Wnc p.1 p.2)
        ({s : ℂ | 0 < s.re} ×ˢ Set.univ) ∧
      (∀ (C : Set ℂ) (Ω : Set (AdelicGL2 (𝓞 F) F)) (c' : ℝ) (N : ℕ),
        IsCompact C → C ⊆ {s : ℂ | 0 < s.re} → IsCompact Ω → 0 < c' →
        ∃ M : ℝ, ∀ s ∈ C, ∀ (b : ↥(adelicBorel (𝓞 F) F)) (ω : AdelicGL2 (𝓞 F) F),
          ω ∈ Ω → c' ≤ hgt b →
            ‖Wnc s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ ≤ M * (hgt b) ^ (-(N : ℝ))) := by
  intro α hα φ hφ hφK hφf hφjc hφhol
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := adeleBorel (𝓞 F) F
  classical

  have hψ := NumberField.StandardAddChar.isGlobalAddChar_stdAddChar F
  obtain ⟨𝒲, h1, h2, h3, h4, h5⟩ :=
    AutomorphicForm.exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family
      F hα (NumberField.StandardAddChar.stdAddChar F) hψ φ hφ hφK hφf hφjc hφhol
  let Wnc : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h => ∑' ξ : {ξ : F // ξ ≠ 0}, 𝒲 ξ s h
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re

  have hWan : ∀ h, AnalyticOnNhd ℂ (fun s => Wnc s h) {s : ℂ | 0 < s.re} := by
    intro h
    apply DifferentiableOn.analyticOnNhd _ hU
    intro s₀ hs₀
    have hr : 0 < s₀.re / 2 := by simp only [Set.mem_ofPred_eq] at hs₀; linarith
    have hsub := closedBall_subset_re_pos hs₀
    obtain ⟨u, hu, hle⟩ := h4 (Metric.closedBall s₀ (s₀.re / 2)) {h} (isCompact_closedBall _ _) hsub
      isCompact_singleton
    have hd : DifferentiableOn ℂ (fun s => Wnc s h) (Metric.ball s₀ (s₀.re / 2)) :=
      Complex.differentiableOn_tsum_of_summable_norm hu
        (fun ξ => ((h1 ξ h).differentiableOn).mono (Metric.ball_subset_closedBall.trans hsub))
        Metric.isOpen_ball (fun ξ w hw => hle ξ w (Metric.ball_subset_closedBall hw) h rfl)
    exact (hd.differentiableAt (Metric.ball_mem_nhds _ hr)).differentiableWithinAt

  have hWco : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Wnc p.1 p.2) ({s : ℂ | 0 < s.re} ×ˢ Set.univ) := by
    rw [(hU.prod isOpen_univ).continuousOn_iff]
    rintro ⟨s₀, h₀⟩ ⟨hs₀, -⟩
    obtain ⟨Ω, hΩc, hΩn⟩ := exists_compact_mem_nhds h₀
    have hr : 0 < s₀.re / 2 := by simp only [Set.mem_ofPred_eq] at hs₀; linarith
    have hsub := closedBall_subset_re_pos hs₀
    obtain ⟨u, hu, hle⟩ := h4 (Metric.closedBall s₀ (s₀.re / 2)) Ω (isCompact_closedBall _ _) hsub hΩc
    have hc : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Wnc p.1 p.2) (Metric.closedBall s₀ (s₀.re / 2) ×ˢ Ω) :=
      continuousOn_tsum (fun ξ => (h3 ξ).mono (Set.prod_mono hsub (Set.subset_univ _))) hu
        (fun ξ p hp => hle ξ p.1 hp.1 p.2 hp.2)
    exact hc.continuousAt (prod_mem_nhds (Metric.closedBall_mem_nhds _ hr) hΩn)

  have hagree1 : ∀ (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 < s.re →
      Wnc s h = (φ s h + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h)) -
        constantTerm (ProbabilityTheory.cond (adelicAddHaar (𝓞 F) F) (adelicBox F)) unipotentGL2
          (fun h' => φ s h' + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h')) h := by
    intro s h hs
    have hF := AutomorphicForm.bruhatEisenstein_eq_constantTerm_add_whittakerSum_of_one_lt_re_of_unitary F hα 1 1
      B1Proof.isUnitaryChar_one B1Proof.isUnitaryChar_one (NumberField.StandardAddChar.stdAddChar F) hψ φ hφ hφK hφf
      (fun s => hφjc.comp (Continuous.prodMk_right s)) h s hs
    beta_reduce at hF
    have hW : Wnc s h = ∑' ξ : {ξ : F // ξ ≠ 0}, whittakerCoefficient F (productionPins F)
        (NumberField.StandardAddChar.stdAddChar F)
        (fun h' => φ s h' + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h'))
        (ξ : F) h := by
      show (∑' ξ : {ξ : F // ξ ≠ 0}, 𝒲 ξ s h) = _
      exact tsum_congr (fun ξ => h2 ξ s h hs)
    rw [hW]
    rw [eq_sub_iff_add_eq']
    exact hF.symm

  set Efun : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h =>
    φ s h + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F * unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h) with hEfun
  set CT : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h =>
    constantTerm (ProbabilityTheory.cond (adelicAddHaar (𝓞 F) F) (adelicBox F)) unipotentGL2 (Efun s) h with hCT
  have hagree1' : ∀ (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 < s.re → Wnc s h = Efun s h - CT s h := by
    intro s h hs; exact hagree1 s h hs

  have hEd : ∀ h, DifferentiableOn ℂ (fun s => Efun s h) {s : ℂ | 1 / 2 < s.re} := by
    intro h
    exact AutomorphicForm.bruhatEisenstein_differentiableOn_re_gt_half_of_entire_family F hα 1 1
      B1Proof.isUnitaryChar_one B1Proof.isUnitaryChar_one φ hφ hφjc hφhol h

  have hCTd : ∀ h, DifferentiableOn ℂ (fun s => CT s h) {s : ℂ | 1 / 2 < s.re} := by
    intro h
    obtain ⟨a, Mreg, ha, hMan, hMeq, -, -⟩ :=
      AutomorphicForm.exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family
        F hα φ hφ hφK hφf hφjc hφhol
    have hO : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hform : ∀ s ∈ {s : ℂ | 1 / 2 < s.re}, CT s h = φ s h + (s - 1 / 2)⁻¹ * Mreg s h := by
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs
      have hne : (s - 1 / 2 : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hct := AutomorphicForm.constantTerm_bruhatEisenstein_eq_section_add_weylIntertwiningIntegral F hα 1 1
        B1Proof.isUnitaryChar_one B1Proof.isUnitaryChar_one s hs (φ s) (hφ s) (hφjc.comp (Continuous.prodMk_right s)) h
      simp only at hct
      show constantTerm _ unipotentGL2 (Efun s) h = _
      rw [hEfun]
      rw [hct, hMeq s h hs]
      congr 1
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    refine DifferentiableOn.congr ?_ hform
    refine ((hφhol h).differentiableOn).add (DifferentiableOn.mul ?_ ?_)
    · exact (differentiableOn_id.sub (differentiableOn_const _)).inv (fun s hs h0 => by
        simp only [Set.mem_ofPred_eq] at hs
        have := congrArg Complex.re h0; simp at this; linarith)
    · exact ((hMan h).mono (fun s hs => by simp only [Set.mem_ofPred_eq] at hs ⊢; linarith)).differentiableOn

  have hagree : ∀ (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 / 2 < s.re → Wnc s h = Efun s h - CT s h := by
    intro s h hs
    have hO : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hpre : IsPreconnected {s : ℂ | 1 / 2 < s.re} := (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
    have hf₁ : AnalyticOnNhd ℂ (fun s => Wnc s h) {s : ℂ | 1 / 2 < s.re} :=
      (hWan h).mono (fun s hs => by simp only [Set.mem_ofPred_eq] at hs ⊢; linarith)
    have hf₂ : AnalyticOnNhd ℂ (fun s => Efun s h - CT s h) {s : ℂ | 1 / 2 < s.re} :=
      ((hEd h).sub (hCTd h)).analyticOnNhd hO
    have h2mem : (2 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
    have hev : (fun s => Wnc s h) =ᶠ[𝓝 (2 : ℂ)] (fun s => Efun s h - CT s h) := by
      have hO1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by show (1 : ℝ) < (2 : ℂ).re; norm_num
      filter_upwards [hO1.mem_nhds h2] with s hs'
      exact hagree1' s h hs'
    exact hf₁.eqOn_of_preconnected_of_eventuallyEq hf₂ hpre h2mem hev hs

  refine ⟨Wnc, hWan, ?_, hWco, ?_⟩
  · intro s h hs
    exact hagree s h hs
  · intro C Ω c' N hC hCU hΩ hc'
    obtain ⟨M, hM⟩ := h5 C Ω c' N hC hCU hΩ hc'
    refine ⟨M, fun s hs b ω hω hb => ?_⟩
    obtain ⟨hsum, hle⟩ := hM s hs b ω hω hb
    calc ‖Wnc s ((b : AdelicGL2 (𝓞 F) F) * ω)‖
        = ‖∑' ξ : {ξ : F // ξ ≠ 0}, 𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ := rfl
      _ ≤ ∑' ξ : {ξ : F // ξ ≠ 0}, ‖𝒲 ξ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ M * _ := hle

end B2Proof

theorem exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family
    (F : Type) [Field F] [NumberField F] :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g)),
    letI := adeleBorel (𝓞 F) F
    let E : ℂ → AdelicGL2 (𝓞 F) F → ℂ := fun s h =>
      φ s h + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F *
        unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * h)
    let hgt : ↥(adelicBorel (𝓞 F) F) → ℝ := fun b =>
      ((α (borelDiagFst b) : ℝˣ) : ℝ) / ((α (borelDiagSnd b) : ℝˣ) : ℝ)
    ∃ Wnc : ℂ → AdelicGL2 (𝓞 F) F → ℂ,
      (∀ h : AdelicGL2 (𝓞 F) F, AnalyticOnNhd ℂ (fun s => Wnc s h) {s : ℂ | 0 < s.re}) ∧
      (∀ (s : ℂ) (h : AdelicGL2 (𝓞 F) F), 1 / 2 < s.re →
        Wnc s h = E s h -
          constantTerm (ProbabilityTheory.cond (adelicAddHaar (𝓞 F) F) (adelicBox F))
            unipotentGL2 (E s) h) ∧
      ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Wnc p.1 p.2)
        ({s : ℂ | 0 < s.re} ×ˢ Set.univ) ∧
      (∀ (C : Set ℂ) (Ω : Set (AdelicGL2 (𝓞 F) F)) (c' : ℝ) (N : ℕ),
        IsCompact C → C ⊆ {s : ℂ | 0 < s.re} → IsCompact Ω → 0 < c' →
        ∃ M : ℝ, ∀ s ∈ C, ∀ (b : ↥(adelicBorel (𝓞 F) F)) (ω : AdelicGL2 (𝓞 F) F),
          ω ∈ Ω → c' ≤ hgt b →
            ‖Wnc s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ ≤ M * (hgt b) ^ (-(N : ℝ))) :=
  B2Proof.main F

/-! ## The `BoundMSkeleton` helpers and headline of the 246 row -/

namespace BoundMSkeleton

theorem rpow_le_pow_mul_one_add_pow {x H k₂ e : ℝ} {N : ℕ}
    (hx0 : 0 ≤ x) (hxle : x ≤ k₂ * H) (hH : 0 ≤ H) (he0 : 0 ≤ e) (heN : e ≤ N) :
    x ^ e ≤ (max 1 k₂) ^ N * (1 + H) ^ N := by
  have hy1 : (1 : ℝ) ≤ max 1 k₂ * (1 + H) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ max 1 k₂ * (1 + H) := by
        apply mul_le_mul (le_max_left _ _) (by linarith) zero_le_one (le_trans zero_le_one (le_max_left _ _))
  have hxy : x ≤ max 1 k₂ * (1 + H) := by
    calc x ≤ k₂ * H := hxle
      _ ≤ max 1 k₂ * H := by apply mul_le_mul_of_nonneg_right (le_max_right _ _) hH
      _ ≤ max 1 k₂ * (1 + H) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_left _ _))
  calc x ^ e ≤ (max 1 k₂ * (1 + H)) ^ e := Real.rpow_le_rpow hx0 hxy he0
    _ ≤ (max 1 k₂ * (1 + H)) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 heN
    _ = (max 1 k₂) ^ N * (1 + H) ^ N := by
      rw [Real.rpow_natCast, mul_pow]

theorem rpow_le_max_of_nonpos {x m e emin : ℝ}
    (hm : 0 < m) (hmx : m ≤ x) (he : e ≤ 0) (hemin : emin ≤ e) :
    x ^ e ≤ max 1 (m ^ emin) := by
  have h1 : x ^ e ≤ m ^ e := Real.rpow_le_rpow_of_nonpos hm hmx he
  rcases le_or_gt 1 m with hm1 | hm1
  · calc x ^ e ≤ m ^ e := h1
      _ ≤ m ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 he
      _ = 1 := Real.rpow_zero m
      _ ≤ max 1 (m ^ emin) := le_max_left _ _
  · calc x ^ e ≤ m ^ e := h1
      _ ≤ m ^ emin := Real.rpow_le_rpow_of_exponent_ge hm hm1.le hemin
      _ ≤ max 1 (m ^ emin) := le_max_right _ _

theorem rpow_le_const_mul_one_add_pow {x H k₂ m e emin : ℝ} {N : ℕ}
    (hm : 0 < m) (hmx : m ≤ x) (hxle : x ≤ k₂ * H) (hH : 0 ≤ H) (hemin : emin ≤ e) (heN : e ≤ N) :
    x ^ e ≤ ((max 1 k₂) ^ N + max 1 (m ^ emin)) * (1 + H) ^ N := by
  have hx0 : 0 ≤ x := le_trans hm.le hmx
  have hH1 : (1 : ℝ) ≤ (1 + H) ^ N := one_le_pow₀ (by linarith)
  have hA : 0 ≤ (max 1 k₂) ^ N := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) N
  have hB : 0 ≤ max 1 (m ^ emin) := le_trans zero_le_one (le_max_left _ _)
  rcases le_or_gt 0 e with he | he
  · calc x ^ e ≤ (max 1 k₂) ^ N * (1 + H) ^ N := rpow_le_pow_mul_one_add_pow hx0 hxle hH he heN
      _ ≤ ((max 1 k₂) ^ N + max 1 (m ^ emin)) * (1 + H) ^ N := by
        apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one hH1); linarith
  · calc x ^ e ≤ max 1 (m ^ emin) := rpow_le_max_of_nonpos hm hmx he.le hemin
      _ ≤ max 1 (m ^ emin) * (1 + H) ^ N := le_mul_of_one_le_right hB hH1
      _ ≤ ((max 1 k₂) ^ N + max 1 (m ^ emin)) * (1 + H) ^ N := by
        apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one hH1); linarith

section Generic

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem norm_etaFst_one (α : (AdeleRing R K)ˣ →* ℝˣ) (hα : ∀ x, 0 < ((α x : ℝˣ) : ℝ))
    (s : ℂ) (x : (AdeleRing R K)ˣ) :
    ‖((etaFst 1 α hα s x : ℂˣ) : ℂ)‖ = ((α x : ℝˣ) : ℝ) ^ (s.re + 1 / 2) :=
  norm_etaFst_apply_of_unitary B1Proof.isUnitaryChar_one α hα s x

theorem norm_etaSnd_one (α : (AdeleRing R K)ˣ →* ℝˣ) (hα : ∀ x, 0 < ((α x : ℝˣ) : ℝ))
    (s : ℂ) (x : (AdeleRing R K)ˣ) :
    ‖((etaSnd 1 α hα s x : ℂˣ) : ℂ)‖ = ((α x : ℝˣ) : ℝ) ^ (-(s.re + 1 / 2)) := by
  rw [etaSnd_apply, Units.val_mul, norm_mul]
  have h1 : ‖(((1 : (AdeleRing R K)ˣ →* ℂˣ) x : ℂˣ) : ℂ)‖ = 1 := by simp
  rw [h1, one_mul, norm_cpowChar_apply]
  congr 1
  rw [Complex.neg_re, re_add_half]

theorem norm_apply_borel_mul_eq (α : (AdeleRing R K)ˣ →* ℝˣ) (hα : ∀ x, 0 < ((α x : ℝˣ) : ℝ))
    {s : ℂ} {f : AdelicGL2 R K → ℂ}
    (hf : IsInducedSection R K (etaFst 1 α hα s) (etaSnd 1 α hα s) f)
    (b : ↥(adelicBorel R K)) (g : AdelicGL2 R K) :
    ‖f ((b : AdelicGL2 R K) * g)‖ =
      (((α (borelDiagFst b) : ℝˣ) : ℝ) / ((α (borelDiagSnd b) : ℝˣ) : ℝ)) ^ (s.re + 1 / 2) * ‖f g‖ := by
  obtain ⟨b, hb⟩ := b
  rw [hf b hb g, norm_mul, norm_mul, norm_etaFst_one, norm_etaSnd_one,
    Real.rpow_neg (hα _).le, Real.div_rpow (hα _).le (hα _).le]
  ring

end Generic

end BoundMSkeleton

theorem exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family
    (F : Type) [Field F] [NumberField F] :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g)),
    ∃ (a : ℝ) (G : ℂ → AdelicGL2 (𝓞 F) F → ℂ), a < 1 / 2 ∧
      (∀ g : AdelicGL2 (𝓞 F) F, AnalyticOnNhd ℂ (fun s => G s g) {s : ℂ | a < s.re}) ∧
      (∀ (s : ℂ) (g : AdelicGL2 (𝓞 F) F), 1 / 2 < s.re →
        G s g = (s - 1 / 2) * (φ s g + ∑' ξ : F, φ s (adelicWeyl (𝓞 F) F *
          unipotentGL2 (algebraMap F (AdeleRing (𝓞 F) F) ξ) * g))) ∧
      ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => G p.1 p.2)
        ({s : ℂ | a < s.re} ×ˢ Set.univ) ∧
      (∀ (c u : ℝ) (t : AdelicGL2 (𝓞 F) F) (C : Set ℂ), 0 < c → IsCompact C → C ⊆ {s : ℂ | a < s.re} →
        ∃ (M : ℝ) (N : ℕ), ∀ s ∈ C, ∀ g ∈ integralWindowedSiegelSet F c u,
          ‖G s (g * t)‖ ≤ M * (1 + archHeight F (glArch (𝓞 F) F g)) ^ N) := by
  intro α hα φ hφ hφK hφf hφjc hφhol
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := adeleBorel (𝓞 F) F
  obtain ⟨a, Mreg, ha, hMan, hMeq, hMco, _hMind⟩ :=
    AutomorphicForm.exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol
  obtain ⟨Wnc, hWan, hWeq, hWco, _hWbd⟩ :=
    AutomorphicForm.exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol
  set a' : ℝ := max a (1 / 4) with ha'
  have ha'a : a ≤ a' := le_max_left _ _
  have ha'0 : (0 : ℝ) < a' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨a', fun s g => (s - 1 / 2) * φ s g + Mreg s g + (s - 1 / 2) * Wnc s g, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact max_lt ha (by norm_num)
  ·
    intro g
    have hU : IsOpen {s : ℂ | a' < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1 / 2) * φ s g) {s : ℂ | a' < s.re} :=
      (((differentiable_id.sub_const _).mul (hφhol g)).differentiableOn).analyticOnNhd hU
    have h2 : AnalyticOnNhd ℂ (fun s : ℂ => Mreg s g) {s : ℂ | a' < s.re} :=
      (hMan g).mono (fun s hs => lt_of_le_of_lt ha'a hs)
    have h3 : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1 / 2) * Wnc s g) {s : ℂ | a' < s.re} :=
      (((differentiable_id.sub_const _).differentiableOn).analyticOnNhd hU).mul
        ((hWan g).mono (fun s hs => lt_trans ha'0 hs))
    exact (h1.add h2).add h3
  ·
    intro s g hs
    have hCT :=
      AutomorphicForm.constantTerm_bruhatEisenstein_eq_section_add_weylIntertwiningIntegral
        F hα 1 1 B1Proof.isUnitaryChar_one B1Proof.isUnitaryChar_one s hs (φ s) (hφ s)
        (hφjc.comp (Continuous.prodMk_right s)) g
    have hM := hMeq s g hs
    have hW := hWeq s g hs
    simp only at hCT hW
    show (s - 1 / 2) * φ s g + Mreg s g + (s - 1 / 2) * Wnc s g = _
    rw [hM, hW, hCT]
    ring
  ·
    have hφc : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => (p.1 - 1 / 2) * φ p.1 p.2)
        ({s : ℂ | a' < s.re} ×ˢ Set.univ) :=
      ((continuous_fst.sub continuous_const).mul hφjc).continuousOn
    have hM' : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Mreg p.1 p.2)
        ({s : ℂ | a' < s.re} ×ˢ Set.univ) :=
      hMco.mono (Set.prod_mono (fun s hs => lt_of_le_of_lt ha'a hs) le_rfl)
    have hW' : ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => (p.1 - 1 / 2) * Wnc p.1 p.2)
        ({s : ℂ | a' < s.re} ×ˢ Set.univ) :=
      ((continuous_fst.sub continuous_const).continuousOn).mul
        (hWco.mono (Set.prod_mono (fun s hs => lt_trans ha'0 hs) le_rfl))
    exact (hφc.add hM').add hW'
  ·
    intro c u t C hc hC hCsub
    obtain ⟨k₁, k₂, Ω, hk₁, hk₁₂, hΩ, hdec⟩ :=
      AutomorphicForm.exists_isCompact_forall_mul_eq_borel_mul_archHeight_le_of_glFin_mem_finiteIntegralGL2 F t
    have hk₂ : 0 < k₂ := lt_of_lt_of_le hk₁ hk₁₂
    obtain ⟨S₁, hS₁⟩ := (hC.prod hΩ).exists_bound_of_continuousOn
      (f := fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2) hφjc.continuousOn
    obtain ⟨S₂, hS₂⟩ := (hC.prod hΩ).exists_bound_of_continuousOn
      (f := fun p : ℂ × AdelicGL2 (𝓞 F) F => Mreg p.1 p.2)
      (hMco.mono (Set.prod_mono (fun s hs => lt_of_le_of_lt ha'a (hCsub hs)) (Set.subset_univ _)))
    obtain ⟨S₃, hS₃⟩ := hC.exists_bound_of_continuousOn
      (f := fun s : ℂ => s - 1 / 2) (continuous_id.sub continuous_const).continuousOn
    obtain ⟨σM, hσM⟩ := hC.exists_bound_of_continuousOn (f := fun s : ℂ => s.re)
      Complex.continuous_re.continuousOn
    have hm : 0 < k₁ * c := mul_pos hk₁ hc
    obtain ⟨M₀, hM₀⟩ := _hWbd C Ω (k₁ * c) 0 hC (fun s hs => lt_trans ha'0 (hCsub hs)) hΩ hm
    set N : ℕ := Nat.ceil (σM + 1 / 2) with hN
    set K₁ : ℝ := (max 1 k₂) ^ N + max 1 ((k₁ * c) ^ (-(σM + 1 / 2))) with hK₁
    refine ⟨((max S₃ 0) * (max S₁ 0) + max S₂ 0) * K₁ + (max S₃ 0) * (max M₀ 0), N, ?_⟩
    intro s hs g hg
    obtain ⟨b, ω, hω, hgt_eq, hlow, hupp⟩ := hdec g hg.1
    have hcH : c ≤ archHeight F (glArch (𝓞 F) F g) := hg.2.1
    set H : ℝ := archHeight F (glArch (𝓞 F) F g) with hHdef
    have hH0 : 0 ≤ H := le_trans hc.le hcH
    have hP : (1 : ℝ) ≤ (1 + H) ^ N := one_le_pow₀ (by linarith)
    set x : ℝ := ((α (borelDiagFst b) : ℝˣ) : ℝ) / ((α (borelDiagSnd b) : ℝˣ) : ℝ) with hxdef
    have hlow' : k₁ * H ≤ x := hlow
    have hupp' : x ≤ k₂ * H := hupp
    have hmx : k₁ * c ≤ x := le_trans (mul_le_mul_of_nonneg_left hcH hk₁.le) hlow'
    have hx0 : 0 ≤ x := le_trans hm.le hmx

    have hσ : |s.re| ≤ σM := by simpa [Real.norm_eq_abs] using hσM s hs
    have hσ' := abs_le.mp hσ
    have hNge : σM + 1 / 2 ≤ (N : ℝ) := Nat.le_ceil _
    have he₁ : x ^ (s.re + 1 / 2) ≤ K₁ * (1 + H) ^ N :=
      BoundMSkeleton.rpow_le_const_mul_one_add_pow hm hmx hupp' hH0 (by linarith) (by linarith)
    have he₂ : x ^ ((-s).re + 1 / 2) ≤ K₁ * (1 + H) ^ N :=
      BoundMSkeleton.rpow_le_const_mul_one_add_pow hm hmx hupp' hH0
        (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith)

    have hφn : ‖φ s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ = x ^ (s.re + 1 / 2) * ‖φ s ω‖ :=
      BoundMSkeleton.norm_apply_borel_mul_eq α hα (hφ s) b ω
    have hMn : ‖Mreg s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ = x ^ ((-s).re + 1 / 2) * ‖Mreg s ω‖ :=
      BoundMSkeleton.norm_apply_borel_mul_eq α hα (_hMind s (lt_of_le_of_lt ha'a (hCsub hs))) b ω
    have hWn : ‖Wnc s ((b : AdelicGL2 (𝓞 F) F) * ω)‖ ≤ max M₀ 0 * (1 + H) ^ N := by
      have h := hM₀ s hs b ω hω hmx
      rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h
      exact le_trans (le_trans h (le_max_left _ _)) (le_mul_of_one_le_right (le_max_right _ _) hP)
    have h3 : ‖s - 1 / 2‖ ≤ max S₃ 0 := le_trans (hS₃ s hs) (le_max_left _ _)
    have h1 : ‖φ s ω‖ ≤ max S₁ 0 := le_trans (hS₁ (s, ω) ⟨hs, hω⟩) (le_max_left _ _)
    have h2 : ‖Mreg s ω‖ ≤ max S₂ 0 := le_trans (hS₂ (s, ω) ⟨hs, hω⟩) (le_max_left _ _)
    have hK₁0 : 0 ≤ K₁ * (1 + H) ^ N :=
      mul_nonneg (add_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) N)
        (le_trans zero_le_one (le_max_left _ _))) (le_trans zero_le_one hP)
    show ‖(s - 1 / 2) * φ s (g * t) + Mreg s (g * t) + (s - 1 / 2) * Wnc s (g * t)‖ ≤ _
    rw [hgt_eq]
    calc ‖(s - 1 / 2) * φ s (↑b * ω) + Mreg s (↑b * ω) + (s - 1 / 2) * Wnc s (↑b * ω)‖
        ≤ ‖(s - 1 / 2) * φ s (↑b * ω)‖ + ‖Mreg s (↑b * ω)‖ + ‖(s - 1 / 2) * Wnc s (↑b * ω)‖ :=
          norm_add₃_le
      _ = ‖s - 1 / 2‖ * (x ^ (s.re + 1 / 2) * ‖φ s ω‖) + x ^ ((-s).re + 1 / 2) * ‖Mreg s ω‖
            + ‖s - 1 / 2‖ * ‖Wnc s (↑b * ω)‖ := by
          rw [norm_mul, norm_mul, hφn, hMn]
      _ ≤ max S₃ 0 * ((K₁ * (1 + H) ^ N) * max S₁ 0) + (K₁ * (1 + H) ^ N) * max S₂ 0
            + max S₃ 0 * (max M₀ 0 * (1 + H) ^ N) := by
          gcongr
      _ = (((max S₃ 0) * (max S₁ 0) + max S₂ 0) * K₁ + (max S₃ 0) * (max M₀ 0)) * (1 + H) ^ N := by
          ring

end AutomorphicForm

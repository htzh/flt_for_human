/-
Poisson summation for a character with no normalized archimedean part.

`NumberField.AdelicFourier.tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one`
(64 pin lines): the pure-tensor Poisson summation of SET-AF110B, *without* the hypothesis that the
archimedean part is `fourierChar ∘ trace` — it holds for any global character, at the cost of normalizing
the Haar measure (`μ (adelicBox) = 1`).

Its two premises are SET-AF110B's `NonzeroTrace` and `PureTensorPoisson`, and neither is above the other, so
the home is a small new module above both.

## The rows

* `NumberField.AdelicFourier.tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one` — 64 pin `S_` lines.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_AdelicFourier_tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one.lean>

spec-pin: Theorems/Thm_NumberField_AdelicFourier_tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one.lean
spec-pin: Theorems/Thm_NumberField_AdelicFourier_tsum_eq_inv_measure_mul_tsum_fourierIntegral_of_mem_pureTensorSet.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_tsum_eq_inv_measure_mul_tsum_fourierIntegral_of_mem_pureTensorSet.lean
spec-pin: Theorems/Thm_NumberField_AdelicFourier_tsum_translate_eq_inv_measure_mul_tsum_fourierIntegral.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_tsum_translate_eq_inv_measure_mul_tsum_fourierIntegral.lean
spec-pin: Theorems/Thm_NumberField_AdelicFourier_tsum_eq_inv_measure_mul_tsum_fourierIntegral.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_tsum_eq_inv_measure_mul_tsum_fourierIntegral.lean
spec-pin: Theorems/Thm_NumberField_AdelicFourier_tsum_sub_inv_measure_mul_integral_eq_inv_measure_mul_tsum_fourierIntegral_ne_zero.lean
spec-pin: P2M/Sol/S_NumberField_AdelicFourier_tsum_sub_inv_measure_mul_integral_eq_inv_measure_mul_tsum_fourierIntegral_ne_zero.lean

## Landing (SET-AF111, pin `aa2d8b3` against the port's mathlib `v4.34.0`)

* **Surface.** One public declaration, 64 lines of code (the pin's `S_` block is 64 lines and one
  `solution` row, which is the headline here). `check_port`: **1 ok / 0 mismatch / 0 missing / 0 own /
  0 kw**; `port_omissions`: 2 pin publics — 1 declared, 1 folded, 0 MISSING.
* **Substitutions**: none. Both premises are the port's already
  (`NumberField.AdelicFourier.exists_ne_zero_apply_eq_fourierChar_trace_of_isGlobalAddChar` from
  `NonzeroTrace.lean`, imported; `…tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_apply_eq_
  fourierChar_trace` from `PureTensorPoisson.lean`, imported), and the pin's proof ran unchanged but
  for the two drifts below. `Equiv.mulLeft₀` and `AddChar.one_apply` were already reachable from the
  scaffold's import list; that list is the one the scaffold chose and it is unchanged.
* **Drift (proof-level only, none a statement change).** (i) `rw [hψ'_apply, ← ha x]` on the literal
  tuple `(x, 0)` fails in this port: `AdeleRing` is a mathlib `def`, not an `abbrev`, so `rw`'s
  keyed matcher re-checks the tuple against `AdeleRing` at implicit transparency and reports it as
  `InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F`. Written
  `refine (hψ'_apply ((x, 0) : AdeleRing (𝓞 F) F)).trans ?_` — the same idiom `NonzeroTrace.lean`
  uses for this tuple. (ii) The pin's `hψ'_apply`-based `hFI` block is unchanged.
* **Axioms**: `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
* **`dedup --within`**: 0 clusters. **`move_dead --dry-run`**: 0 declarations, 0 lines.
* **Heartbeat probe** (recorded, **never installed**; this module carries no `set_option`): downward
  ladder 40000 / 20000 / 10000 / 5000 / 1000 — **silent at 20000 and 5000, fails at 1000** (`isDefEq`
  at `:51`, inside the `IsGlobalAddChar F ψ'` construction). Module floor (the headline's proof
  `sorry`, statement verbatim): **passes at 1000**, so at the 1000 cap the cost is in the proof, not in
  the types.

## SET-AF115 insertion: Poisson summation on the Schwartz–Bruhat space

Three rows on top of the two above, 202 pin `S_` lines: the translate form of the identity (145), the
untranslated form at `x = 0` (21), and the form that separates the `ξ = 0` integral from the nonzero
Fourier coefficients (36). The pure-tensor row above is the tensor case of the induction; the
Schwartz–Bruhat space is the closure of the pure tensors and the Fourier transform preserves it (the
unrestricted closure row), so the identity holds for every `f ∈ schwartzBruhat F`. The pin's `Ws25T`
stage is written flat — `isAddRightInvariant`, `summable_fourier_side`, `tsum_translate_impl` — and its
fourth declaration, `integrable_fourierIntegrand`, is imported from `SchwartzClosure.lean`.

## Landing of the insertion (SET-AF115C, pin `aa2d8b3` against the port's mathlib `v4.34.0`)

* **Surface.** Six public declarations, +119 lines of code (plus this record): a 12-line doc block, a
  6-line `section`/`variable` header, the three engine rows (6 + 16 + 54 lines with their
  `omit`/`include`) and the three headlines' bodies (1 + 3 + 15); **8** public declarations in the
  module. `check_port --force`: **`8 ok, 0 mismatch, 0 missing, 0 own, 0 kw`** (5 at the scaffold).
* **Substitutions**: none. The premises are the module's own pure-tensor row,
  `SchwartzClosure.lean`'s `integrable_fourierIntegrand` and `fourierIntegral_mem_schwartzBruhat`, and
  `Space.lean`'s two generalisations (`summable_translate_of_mem_schwartzBruhat`,
  `integrable_of_mem_schwartzBruhat`), all imported and applied at `AdeleRing (𝓞 F) F`.
* **Port deltas (proof-level only, none a statement change).**
  - `MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) y`: in `v4.34.0` the
    class parameter is an implicit argument of the projection (and the name is not exported as
    `MeasureTheory.Measure.map_add_left_eq_self`), so the pin's `map_add_left_eq_self μ y` reads `μ`
    as the translation and fails.
  - `AutomorphicForm.norm_apply_eq_one_of_isGlobalAddChar F hψ`: the pin's
    `NumberField.AdelicFourier.norm_apply_eq_one_of_isGlobalAddChar` is the port's
    `AutomorphicForm.…` (`NumberTheory/NumberField/GlobalAddChar/Circle.lean`); written qualified.
  - the pin's `haveI : μ.IsAddRightInvariant` is a `have`: a local hypothesis of class type is already
    an instance (FR-0323), and `haveI` on a proposition trips `linter.style.haveILetI` in this port.
  - the pin's `have hIf := integrable_fourierIntegrand …` / `hIg` bindings are inlined at their two
    uses in the add case; nothing else in the 145 engine changed.
* **Edit loop** silent at `-DmaxHeartbeats=200000`; **`lake build`** under `flock` **exit 0**
  (`tmp/af115/logs/C-build.log`, no warning); **axioms** `[propext, Classical.choice, Quot.sound]` on
  the three headlines, no `sorryAx`; **`dedup --within --min-cost 0`** 0 clusters / 0 removable
  lines; **`move_dead --dry-run`** 0 declarations / 0 lines.
-/
module

public import FLTForHuman.NumberTheory.AdelicBox.Measure
public import FLTForHuman.NumberTheory.AdelicFourier.NonzeroTrace
public import FLTForHuman.NumberTheory.AdelicFourier.PureTensorPoisson
public import FLTForHuman.NumberTheory.AdelicFourier.Space
public import FLTForHuman.NumberTheory.AdelicFourier.SchwartzClosure
public import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

open NumberField NumberField.AdelicFourier NumberField.AdelicBox AutomorphicForm

theorem NumberField.AdelicFourier.tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (hμB : μ (AdelicBox.adelicBox F) = 1)
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ pureTensorSet F) :
    ∑' ξ : F, f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
  obtain ⟨a, ha0, ha⟩ :=
    NumberField.AdelicFourier.exists_ne_zero_apply_eq_fourierChar_trace_of_isGlobalAddChar F hψ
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

  have hψ'_inf : ∀ x : InfiniteAdeleRing F,
      ψ' (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ) := by
    intro x
    refine (hψ'_apply ((x, 0) : AdeleRing (𝓞 F) F)).trans ?_
    rw [← ha x]
    congr 1
    exact Prod.ext rfl (mul_zero _)

  have hB :=
    NumberField.AdelicFourier.tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_apply_eq_fourierChar_trace
      F μ hμB hψ' hψ'_inf hf
  rw [hB]

  have hFI : ∀ w, fourierIntegral ψ' μ f w
      = fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) a * w) := by
    intro w
    simp only [fourierIntegral_def, hψ'_apply]
    congr 1 with v
    congr 2
    ring
  simp_rw [hFI, ← map_mul]

  exact (Equiv.mulLeft₀ a ha0).tsum_eq
    (fun ξ => fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ))

/-
## SET-AF112 insertion: Poisson summation at an arbitrary Haar measure

`NumberField.AdelicFourier.tsum_eq_inv_measure_mul_tsum_fourierIntegral_of_mem_pureTensorSet` (57 pin
lines): the Poisson summation of the row above with the normalization `μ (adelicBox F) = 1` removed,
the measure factor `(μ (adelicBox F))⁻¹` carried explicitly, so the identity holds at every Haar
measure on the adele ring. It is the form the automorphic Whittaker/Fourier theory consumes.

## Landing of the insertion (SET-AF112C, pin `aa2d8b3` against the port's mathlib `v4.34.0`)

* **Surface.** One public declaration, 46 lines of proof (the pin's `S_` block is 57 lines including
  its imports and section preamble); **2** public declarations in the module. `check_port --force`:
  **`2 ok, 0 mismatch, 0 missing, 0 own, 0 kw`** (1 before).
* **Substitutions**: none. Its only premise is the module's own row above.
* **Drift (proof-level only, none a statement change).**
  - `ℝ≥0∞` is written `ENNReal`: the module does not `open scoped ENNReal`, and the insertion adds no
    `open`.
  - `measure_mono`, `Measure.smul_apply` and `integral_smul_measure` are written
    `MeasureTheory.…`-qualified: this module does no `open MeasureTheory` either.
  - `MeasureTheory.Measure.IsAddHaarMeasure.smul` takes its scalar implicitly and the measure
    explicitly in `v4.34.0`, so the pin's positional `_` is `smul μ (c := c⁻¹) …`.
  - `Complex.real_smul` is `RCLike.real_smul_eq_coe_mul`, and the `hFourier` step then needs a closing
    `rfl` (the two integrals differ only in the bound variable's name).
  - the pin's `haveI hμ'Haar` is a `have`: a local hypothesis of class type is already an instance
    (FR-0323), and `haveI` on a proposition trips `linter.style.haveILetI` in this port.
* **Edit loop** silent at `-DmaxHeartbeats=200000`; **`lake build`** under `flock` **exit 0**
  (`tmp/af112/logs/C-poissonnormalized-build.log`, no warning in it); **axioms**
  `[propext, Classical.choice, Quot.sound]`; **`dedup`** 0 clusters; **`move_dead`** 0 declarations /
  0 lines.
-/
theorem NumberField.AdelicFourier.tsum_eq_inv_measure_mul_tsum_fourierIntegral_of_mem_pureTensorSet
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ pureTensorSet F) :
    ∑' ξ : F, f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ *
          ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by

  set c : ENNReal := μ (AdelicBox.adelicBox F) with hc_def
  have hc_lt : c < ⊤ := by
    obtain ⟨C, hC_cpt, hC_sub⟩ := AdelicBox.exists_isCompact_adelicBox_subset F
    exact lt_of_le_of_lt (MeasureTheory.measure_mono hC_sub) hC_cpt.measure_lt_top
  have hc_pos : 0 < c := by
    obtain ⟨U, hU_open, hU_ne, hU_sub⟩ := AdelicBox.exists_isOpen_subset_adelicBox F
    exact lt_of_lt_of_le (hU_open.measure_pos μ hU_ne) (MeasureTheory.measure_mono hU_sub)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_ne_top : c ≠ ⊤ := hc_lt.ne
  have hcR_ne : (c.toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos hc_ne hc_ne_top).ne'

  set μ' : MeasureTheory.Measure (AdeleRing (𝓞 F) F) := c⁻¹ • μ with hμ'_def
  have hμ'B : μ' (AdelicBox.adelicBox F) = 1 := by
    rw [hμ'_def, MeasureTheory.Measure.smul_apply, smul_eq_mul, ← hc_def,
      ENNReal.inv_mul_cancel hc_ne hc_ne_top]
  have hμ'Haar : μ'.IsAddHaarMeasure := by
    rw [hμ'_def]
    exact MeasureTheory.Measure.IsAddHaarMeasure.smul μ (c := c⁻¹)
      (ENNReal.inv_ne_zero.mpr hc_ne_top) (ENNReal.inv_ne_top.mpr hc_ne)

  have hμ_eq : μ = c • μ' := by
    rw [hμ'_def, ← smul_assoc, smul_eq_mul,
      ENNReal.mul_inv_cancel hc_ne hc_ne_top, one_smul]

  have hFourier : ∀ w, fourierIntegral ψ μ f w
      = (c.toReal : ℂ) * fourierIntegral ψ μ' f w := by
    intro w
    rw [fourierIntegral_def, fourierIntegral_def, hμ_eq, MeasureTheory.integral_smul_measure,
      RCLike.real_smul_eq_coe_mul]
    rfl

  simp_rw [hFourier]
  rw [tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hcR_ne, one_mul]
  exact NumberField.AdelicFourier.tsum_eq_tsum_fourierIntegral_of_mem_pureTensorSet_of_measure_adelicBox_eq_one
    F μ' hμ'B hψ hf

/-! ### The translate engine

The pin's `Ws25T` stage, on which the unrestricted Poisson summation below runs. The additive Haar
measure is right-invariant (`isAddRightInvariant`); the Fourier side of the translated identity is
summable (`summable_fourier_side` — the transform stays Schwartz–Bruhat, so its translates along the
principal adèles are summable, and the character factor has modulus one); and the translated identity
itself (`tsum_translate_impl`) holds: the translate `x` moves into the character `ψ (ξ x)` by the
Fourier translate law `fourierIntegral_comp_add_right`, and the pure-tensor row above is the tensor
case of the induction over the Schwartz–Bruhat span. The pin's `Ws25T` stage label is dropped to flat
names, this module's convention.

The three declarations sit in one section carrying the pin's variable block, so their statements are
the pin's verbatim. The pin's fourth `Ws25T` declaration, `integrable_fourierIntegrand`, is not
restated here: it is imported from `SchwartzClosure.lean` (the previous set's row). -/

section

variable (F : Type) [Field F] [NumberField F]
  [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
  (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
  {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)

omit [BorelSpace (AdeleRing (𝓞 F) F)] in
theorem NumberField.AdelicFourier.isAddRightInvariant : μ.IsAddRightInvariant := by
  refine ⟨fun y => ?_⟩
  have : (fun v : AdeleRing (𝓞 F) F => v + y) = fun v => y + v := funext fun v => add_comm v y
  rw [this]
  exact MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) y

include hψ in
theorem NumberField.AdelicFourier.summable_fourier_side {f : AdeleRing (𝓞 F) F → ℂ}
    (hf : f ∈ schwartzBruhat F) (x : AdeleRing (𝓞 F) F) :
    Summable fun ξ : F =>
      fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
        * ψ (algebraMap F (AdeleRing (𝓞 F) F) ξ * x) := by
  have hF : fourierIntegral ψ μ f ∈ schwartzBruhat F := fourierIntegral_mem_schwartzBruhat F μ hψ hf
  have hS : Summable fun ξ : F => fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
    simpa only [zero_add] using summable_translate_of_mem_schwartzBruhat F hF 0
  refine Summable.of_norm ?_
  have hn : ∀ ξ : F, ‖fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
        * ψ (algebraMap F (AdeleRing (𝓞 F) F) ξ * x)‖
      = ‖fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)‖ := fun ξ => by
    rw [norm_mul, AutomorphicForm.norm_apply_eq_one_of_isGlobalAddChar F hψ, mul_one]
  simp_rw [hn]
  exact hS.norm

include hψ in
theorem NumberField.AdelicFourier.tsum_translate_impl {f : AdeleRing (𝓞 F) F → ℂ}
    (hf : f ∈ schwartzBruhat F) (x : AdeleRing (𝓞 F) F) :
    ∑' ξ : F, f (x + algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ *
          ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
            * ψ (algebraMap F (AdeleRing (𝓞 F) F) ξ * x) := by
  have : μ.IsAddRightInvariant := NumberField.AdelicFourier.isAddRightInvariant F μ
  set ι := algebraMap F (AdeleRing (𝓞 F) F) with hι
  set C : ℂ := ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ with hC
  revert x
  refine schwartzBruhat_induction
    (p := fun f _ => ∀ x : AdeleRing (𝓞 F) F,
      ∑' ξ : F, f (x + ι ξ) = C * ∑' ξ : F, fourierIntegral ψ μ f (ι ξ) * ψ (ι ξ * x))
    ?_ ?_ ?_ ?_ hf
  · intro f hf x
    have hg : (fun v => f (v + x)) ∈ pureTensorSet F := comp_add_right_mem_pureTensorSet x hf
    have key := tsum_eq_inv_measure_mul_tsum_fourierIntegral_of_mem_pureTensorSet F μ hψ hg
    have hFg : fourierIntegral ψ μ (fun v => f (v + x))
        = fun w => ψ (x * w) * fourierIntegral ψ μ f w :=
      fourierIntegral_comp_add_right ψ μ f x
    rw [hFg] at key
    calc ∑' ξ : F, f (x + ι ξ)
        = ∑' ξ : F, f (ι ξ + x) := by simp_rw [add_comm x]
      _ = C * ∑' ξ : F, ψ (x * ι ξ) * fourierIntegral ψ μ f (ι ξ) := key
      _ = C * ∑' ξ : F, fourierIntegral ψ μ f (ι ξ) * ψ (ι ξ * x) := by
          congr 1; refine tsum_congr fun ξ => ?_; rw [mul_comm, mul_comm x]
  · intro x
    simp [fourierIntegral_zero]
  · intro f g hf hg ihf ihg x
    have hL : ∑' ξ : F, (f + g) (x + ι ξ)
        = ∑' ξ : F, f (x + ι ξ) + ∑' ξ : F, g (x + ι ξ) := by
      simp only [Pi.add_apply]
      exact (summable_translate_of_mem_schwartzBruhat F hf x).tsum_add
        (summable_translate_of_mem_schwartzBruhat F hg x)
    have hR : ∑' ξ : F, fourierIntegral ψ μ (f + g) (ι ξ) * ψ (ι ξ * x)
        = ∑' ξ : F, fourierIntegral ψ μ f (ι ξ) * ψ (ι ξ * x)
          + ∑' ξ : F, fourierIntegral ψ μ g (ι ξ) * ψ (ι ξ * x) := by
      have hpt : ∀ ξ : F, fourierIntegral ψ μ (f + g) (ι ξ) * ψ (ι ξ * x)
          = fourierIntegral ψ μ f (ι ξ) * ψ (ι ξ * x)
            + fourierIntegral ψ μ g (ι ξ) * ψ (ι ξ * x) := fun ξ => by
        rw [fourierIntegral_add ψ μ (ι ξ) (integrable_fourierIntegrand F μ hψ hf (ι ξ))
          (integrable_fourierIntegrand F μ hψ hg (ι ξ)), add_mul]
      simp_rw [hpt]
      exact (summable_fourier_side F μ hψ hf x).tsum_add (summable_fourier_side F μ hψ hg x)
    rw [hL, hR, ihf x, ihg x, mul_add]
  · intro c f hf ih x
    have hpt : ∀ ξ : F, fourierIntegral ψ μ (c • f) (ι ξ) * ψ (ι ξ * x)
        = c * (fourierIntegral ψ μ f (ι ξ) * ψ (ι ξ * x)) := fun ξ => by
      rw [fourierIntegral_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt]
    rw [tsum_mul_left, tsum_mul_left, ih x]
    ring

end

/-! ### The unrestricted Poisson summation

The pure-tensor row above holds for `f ∈ pureTensorSet F`. The Schwartz–Bruhat space is the closure of
the pure tensors, and the Fourier transform preserves it (the unrestricted closure row), so the same
identity holds for every `f ∈ schwartzBruhat F` — with the translate parameter `x`, without it, and in
the form that separates the integral (`ξ = 0`) from the nonzero Fourier coefficients. -/

theorem NumberField.AdelicFourier.tsum_translate_eq_inv_measure_mul_tsum_fourierIntegral (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure] {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F) (x : AdeleRing (𝓞 F) F) :
    ∑' ξ : F, f (x + algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ *
          ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) * ψ (algebraMap F (AdeleRing (𝓞 F) F) ξ * x) :=
  NumberField.AdelicFourier.tsum_translate_impl F μ hψ hf x

theorem NumberField.AdelicFourier.tsum_eq_inv_measure_mul_tsum_fourierIntegral (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure] {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F) :
    ∑' ξ : F, f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ * ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
  have h := NumberField.AdelicFourier.tsum_translate_eq_inv_measure_mul_tsum_fourierIntegral
    F μ hψ hf 0
  simpa only [zero_add, mul_zero, AddChar.map_zero_eq_one, mul_one] using h

theorem NumberField.AdelicFourier.tsum_sub_inv_measure_mul_integral_eq_inv_measure_mul_tsum_fourierIntegral_ne_zero
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F) :
    ∑' ξ : F, f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
        - ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ * ∫ v, f v ∂μ
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ *
          ∑' ξ : {ξ : F // ξ ≠ 0}, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
  have hsum : Summable fun ξ : F ↦ fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
    have := summable_translate_of_mem_schwartzBruhat F
      (fourierIntegral_mem_schwartzBruhat F μ hψ hf) 0
    simpa only [zero_add] using this
  have key : ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) 0)
        + ∑' ξ : {ξ : F // ξ ≠ 0}, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
    rw [← hsum.sum_add_tsum_subtype_compl {0}, Finset.sum_singleton]
    congr 1
    exact tsum_congr_subtype
      (fun ξ : F ↦ fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)) fun x ↦ by simp
  have h0 : fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) 0) = ∫ v, f v ∂μ := by
    simp [fourierIntegral_def]
  rw [NumberField.AdelicFourier.tsum_eq_inv_measure_mul_tsum_fourierIntegral F μ hψ hf, key, h0]
  ring

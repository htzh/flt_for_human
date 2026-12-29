/-
The meromorphic continuation of a partial Hecke Euler product.

For a number field `F`, a finite set `S` of finite places with chosen uniformisers `ϖ`, and a
continuous unitary idèle-class character `χ`, there is `L` meromorphic on all of `ℂ` with

  `L s = (∏' v ∉ S, (1 - χ_v(ϖ_v) N(v)^{-s}))⁻¹`   for `Re s > 1`

— no unramifiedness assumed at the places outside `S`, the character being evaluated at the chosen
uniformiser. This is the analytic input the constant-term and intertwining analysis of the adelic
Eisenstein series runs on (the D-series step of the D–S cone, downstream of the D2 zeta integral's
continuation).

The pin's development folds in, as private prelude blocks, the archimedean Gaussian/Schwartz dictionary
(`M4aD3Glue`: `gaussSchwartzMap`, `archGaussTensor`, the mixed-space dilation), the finite box
(`finBox`, `scaleAdele`, the test function `d3Witness` and its Schwartz–Bruhat membership), the
archimedean local zeta evaluation at real and complex places (`realZeta_classified_eval`,
`complexZeta_classified_eval`, `localZeta_realPlace`), the unramifiedness argument
(`unramified_cofinite_of_continuous`, `exists_localZeta_indicator_const`), and the infinite-product
bookkeeping (`tprod_subtype_peel`, `w1_psi`, `isFactorizable_d3Witness`, `tprod_conv`) that closes the
headline. Several of those blocks are *already* in the port (they are the same declarations several
`TateGlobal` modules carry publicly); this module imports them rather than restating them.

## The rows

* `NumberField.TateGlobal.exists_meromorphicOn_eq_partialEulerProduct` — 6,358 pin `S_` lines. The pin's
  own `solution` (pin `:6348`) is the row's statement and **folds into the row** (the port's convention
  for a wrapper-level `solution`, as in `TateGlobal/BalancedCompact.lean`), so `scaffold_audit` reads
  `complete` with one declaration and one `FOLDED` row.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_TateGlobal_exists_meromorphicOn_eq_partialEulerProduct.lean>

spec-pin: Theorems/Thm_NumberField_TateGlobal_exists_meromorphicOn_eq_partialEulerProduct.lean
spec-pin: P2M/Sol/S_NumberField_TateGlobal_exists_meromorphicOn_eq_partialEulerProduct.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.ConstantTerm
public import FLTForHuman.AutomorphicForm.Adelic.LsXi
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.Set
public import FLTForHuman.LanglandsTunnell.TateLocalZetaComparison
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicFourier.NonzeroTrace
public import FLTForHuman.NumberTheory.AdelicHaar.GeneralLinear
public import FLTForHuman.NumberTheory.NumberField.TateGlobal
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.ArchMulHaar
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Coordinates
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.EulerFactors
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.FiniteSlab
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.FujisakiC3
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.FujisakiCompact
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.LocalZetaUnramified
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.PlaceSum
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.ShellBound
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.ValuedOrdBridge
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.ZetaIntegralContinuation
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.ZetaIntegralPrelude
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.WeylPrelude

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering

/-! ## The pin's private prelude (pin `:3357`–`:4992`)

The blocks below are the pin's `Fold_W2aGauss`, `Fold_W2bArchTensor`, `Fold_Witness`, `Fold_W2cFinSide`,
`FoldGamma1b`–`FoldGamma1d`, `FoldGamma2RHelp`, `FoldGamma2REval`, `FoldGamma2CEval` and
`FoldGamma2aLegs` sections: the Gaussian/Schwartz dictionary (`M4aD3Glue`), the finite box and the test
function `d3Witness`, the archimedean character classification and the local-zeta evaluations at real and
complex places, and the place transport lemmas. Every declaration is `private`, at the pin's name and in
the pin's namespace nesting (`M4aD3Glue`, `M4aTate.Witness`), so the statement checker does not see them;
they are what the headline's proof (order AF117D2) consumes.

`M4aD3Glue` and `M4aTate.Witness` are new root namespaces in the port (the pin's enclosing
`P2MW.S_NumberField_TateGlobal_exists_meromorphicOn_eq_partialEulerProduct` wrapper is dropped, as in the
port's other `TateGlobal` modules). The pin's `Fold_WeilDomain1` block contains one declaration,
`locallyCompactSpace_normOneIdeles`, which the port already carries publicly
(`M4aLocalCFT.WeilDomain.locallyCompactSpace_normOneIdeles`, `TateGlobal/ZetaIntegralPrelude.lean`): it is
imported, not restated.

## Port deltas

Every delta below is a *call-site* or *namespace* adaptation: no statement of a transcribed declaration
was changed, and nothing was weakened.

* **The `Fold_*` prelude (pin `:1`–`:3354`) is imported, not restated.** The module opens the port's
  spelling of the pin's `p2m_open` sets (`M4aLocalCFT.ShellSupport` → `NumberField.TateGlobal.ShellSupport`,
  the pin's `P2MW.S_…` wrapper → the port's root), and the pin's `Fold_WeilDomain1` block — whose only
  declaration, `locallyCompactSpace_normOneIdeles` (pin `:3766`), the port carries publicly as
  `M4aLocalCFT.WeilDomain.locallyCompactSpace_normOneIdeles` (`TateGlobal/ZetaIntegralPrelude.lean`) — is
  imported and not restated.
* pin `:4873`, `:4936` (`realPlace_hmod`, `complexPlace_hmod`): the pin calls
  `M4aLocalCFT.ArchMulHaarCompletion.distribHaarChar_completion_of_isReal` (and `_isComplex`),
  `M4aLocalCFT.ArchMulHaarReal.distribHaarChar_real`, `M4aLocalCFT.ArchMulHaarComplex.distribHaarChar_complex`
  and `M4aLocalCFT.ArchMulHaarCompletion.nnnorm_ringEquivReal`/`…Complex`. The port carries those blocks in
  `NumberField.TateGlobal.ArchMulHaar*` (`D-substitutions.tsv` pin lines 208, 213, 220, 234), so the six
  call sites are re-namespaced `M4aLocalCFT.ArchMulHaar*` → `NumberField.TateGlobal.ArchMulHaar*`.
  (Tier-3 rows: adapted at the call site, statements untouched.)
* pin `:3896`, `:3856`, `:3977` (`exists_subset_boxAt_of_isCompact`, `finBox`, `finBoxIndicator`): the
  pin's `M4aLocalCFT.ShellSupport` block is the port's `NumberField.TateGlobal.ShellSupport` (`boxAt`,
  `isOpen_boxAt`, `boxAt_mono`, `mem_boxAt_exists`, `integralOff`, `isOpen_integralOff`); the call sites are
  unchanged, the module opens the port's namespace. (Tier-3 rows.)
* pin `:3944`, `:3966` (`finBox_subset_image`, `isCompact_finBox`): the pin's `integralFiniteAdeles` /
  `isCompact_integralFiniteAdeles` come from its `open NumberField.AdelicBox`, but the scaffold opens both
  `NumberField.AdelicBox` and `NumberField.AdelicLevel`, which makes the bare names ambiguous; the three
  occurrences are therefore qualified at their source as `AdelicLevel.integralFiniteAdeles (𝓞 F) F`
  (twice) and `AdelicLevel.isCompact_integralFiniteAdeles (𝓞 F) F`. Same terms.
* **The pin states the real/complex Mellin dictionary twice**, at `integral_comp_abs_cx` (pin `:4389`)
  and its twin `integral_comp_abs_cx'` (pin `:4463`), and likewise `exp_I_mul_log`/`exp_I_mul_log'`/
  `exp_I_mul_log₂` and `mellin_gaussian`/`mellin_gaussian'`/`mellin_gaussian₂`. The port keeps the copies
  its call sites use (the `'` and `₂` forms) and **drops the three unused twins**
  (`integral_comp_abs_cx`, `exp_I_mul_log`, `mellin_gaussian`, 61 lines), which is both the pin's own
  duplication removed and the module's only dead code (`move_dead` then reads 0 declarations); the
  dropped text is kept in `lean/tmp/af117/DeadPrelude.lean`. Eight further private
  declarations of the range are in neither table and are transcribed as written: the `_apply` lemmas
  `cxDil_apply` (`:3588`), `realCoordCLM_apply` (`:3658`), `cxCoordCLM_apply` (`:3667`),
  `cxConjCoordCLM_apply` (`:3674`), and `exp_I_mul_log₂` (`:4621`), `mellin_gaussian₂` (`:4627`),
  `realPlace_hχ` (`:4889`), `complexPlace_hχ` (`:4952`). Measured end-of-order: **87 private declarations**
  written for pin `:3357`–`:4992` (88 in the range, less the one in-port row), against the order's 78.
* **Library-version spellings.** The pin's text uses lemma names that the port's mathlib (v4.33.0) has
  deprecated for root-level ones; renamed at the use sites only:
  `ContinuousLinearMap.smul_apply` → `_root_.smul_apply`, `ContinuousLinearMap.neg_apply` →
  `_root_.neg_apply` (pin `:3443`); `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` (pin `:3861`, `:3877`);
  `if_pos` → `ite_eq_left` and `if_neg` → `ite_eq_right` (pin `:3910`, `:3920`, `:3930`, `:3944`);
  `if_true` → `ite_true` (pin `:4524`); `zpow_neg` → `_root_.zpow_neg` (pin `:4656`, where the port's
  `open Matrix` makes the bare name ambiguous). Each is definitionally the pin's lemma and no statement
  changed.
* **Style linters** (the port's modules are silent; the pin's project does not enable these):
  `simpa using Real.volume_singleton` → `simp` (pin `:4524`), and `simpa using measure_singleton` → `simp`
  (pin `:4681`); `cases ε <;> simp <;> decide` → `cases ε <;> simp [hadef]` then `all_goals decide`
  (`<;>`-linter, pin `:4524`); two `push_cast`s that do nothing removed (pin `:4656`, `:4681`); the
  redundant `Bool.cond_true` simp argument dropped (pin `:4524`).
* **`omit` clauses.** Twelve place lemmas carry `omit [NumberField F] in` — two of them
  `omit [NumberField F] [MeasurableSpace w.Completion] [BorelSpace w.Completion] in` — pin
  `:4853`, `:4865`, `:4869`, `:4873`, `:4889`, `:4907`, `:4916`, `:4928`, `:4932`, `:4936`, `:4952`,
  `:4970`: with the port's
  `linter.unusedSectionVars`, `[NumberField F]` rides in only through `w : InfinitePlace F` and is reported
  unused. The `omit` drops an auto-bound instance argument that was unused anyway; statements and call
  sites are otherwise unchanged.
* **Two imports added** to the scaffold's list: `Mathlib.Basic.Real.Sign` (`Real.sign`, `Real.sign_of_pos`,
  `Real.sign_of_neg` at pin `:4148`, `:4524` are not pulled in by the scaffold's imports) and
  `Mathlib.Analysis.SpecialFunctions.Pow.Real`.

### The tail (order AF117D2, pin `:4993`–`:6358`)

The second half of the pin's file — `FoldAlphaKappa`, `FoldBeta`, `FoldDelta`, `FoldW1Witness` and
`FoldSpine`, 1,351 transcribed lines and 45 declarations — follows the D1 blocks below, with its own
`## Port deltas (this range)`. It carries the unramifiedness off a cofinite set, the constancy of the
local zeta of an indicator, the infinite-product peeling, the witness's factorisability, the Euler terms,
the assembly `exists_meromorphicOn_eq_partialEulerProduct_core`, the pin's worked instantiation
`d3_solution_preview` and the public `solution`; the headline's `:= by sorry` is filled with
`d3_solution_preview`, which is the pin's own term for it.

The four prelude references the pin makes in that tail do **not** all keep their pin spelling in the port
(`D-substitutions.tsv`, adapted at the call site and recorded there):
`FujisakiC3.continuous_archUnitHom` → `NumberField.TateGlobal.FujisakiC3.…`;
`LocalZetaUnramified.modulus_coe_units_adicCompletion` →
`NumberField.TateGlobal.WeylPrelude.modulus_coe_units_adicCompletion` (a different block);
`WeilDomain.locallyCompactSpace_normOneIdeles` → `M4aLocalCFT.WeilDomain.locallyCompactSpace_normOneIdeles`
(pin `:5594`); and the pin's `ValuationOrd.ord`/`ord_eq_zero_iff` are the port's
`IsDiscreteValuationRing.ord`/`ord_eq_zero_iff`. `M4aLocalCFT.FujisakiC3.idelesSplit F` **is** in the port
at that name, so the table's `idelesSplitAt` row (the general `w`-form of the same equivalence) was not
needed.
-/

section Fold_W2aGauss

open Real

open scoped SchwartzMap RealInnerProductSpace

noncomputable section

namespace M4aD3Glue

private theorem gauss_poly_bound (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * Real.exp (-(π * t ^ 2)) ≤ M := by
  refine ⟨Real.exp ((m : ℝ) ^ 2 / (4 * π)), (Real.exp_pos _).le, fun t ht => ?_⟩
  have h1t : 1 + t ≤ Real.exp t := by
    simpa [add_comm] using Real.add_one_le_exp t
  have h1 : (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) h1t m
  have h2 : Real.exp t ^ m = Real.exp ((m : ℝ) * t) := (Real.exp_nat_mul t m).symm
  have h4 : (m : ℝ) * t - π * t ^ 2 ≤ (m : ℝ) ^ 2 / (4 * π) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith [sq_nonneg (2 * π * t - (m : ℝ)), Real.pi_pos, sq_nonneg t]
  calc (1 + t) ^ m * Real.exp (-(π * t ^ 2))
      ≤ Real.exp ((m : ℝ) * t) * Real.exp (-(π * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * t - π * t ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((m : ℝ) ^ 2 / (4 * π)) := Real.exp_le_exp.mpr h4

section Exponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def gaussExponent (y : E) : ℝ := -(π * ‖y‖ ^ 2)

private theorem contDiff_gaussExponent : ContDiff ℝ (⊤ : ℕ∞) (gaussExponent (E := E)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun y : E => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  unfold gaussExponent
  simpa using (contDiff_const.mul h).neg

private def gaussProfile (y : E) : ℝ := Real.exp (gaussExponent y)

private theorem contDiff_gaussProfile : ContDiff ℝ (⊤ : ℕ∞) (gaussProfile (E := E)) :=
  Real.contDiff_exp.comp contDiff_gaussExponent

end Exponent

private theorem iteratedDeriv_real_exp (i : ℕ) : iteratedDeriv i Real.exp = Real.exp := by
  induction i with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in

private def gaussInnerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) :
        (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →L[ℝ] ℝ).comp (innerₗ E))

@[scoped simp] private theorem gaussInnerCLM_apply (y z : E) : gaussInnerCLM E y z = ⟪y, z⟫ := rfl

omit [FiniteDimensional ℝ E] in
private theorem norm_iteratedFDeriv_clm_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : E →L[ℝ] F) (j : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ j (fun v : E => c v) y‖ ≤ ‖c‖ * (1 + ‖y‖) := by
  have hy : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
  have hc : (0 : ℝ) ≤ ‖c‖ := c.opNorm_nonneg
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    calc ‖c y‖ ≤ ‖c‖ * ‖y‖ := c.le_opNorm y
      _ ≤ ‖c‖ * (1 + ‖y‖) := by nlinarith
  | 1 =>
    rw [norm_iteratedFDeriv_one, c.fderiv]
    nlinarith
  | (m + 2) =>
    have h1 : ‖iteratedFDeriv ℝ (m + 2) (fun v : E => c v) y‖
        = ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ fun v : E => c v) y‖ :=
      (norm_iteratedFDeriv_fderiv).symm
    have h2 : (fderiv ℝ fun v : E => c v) = fun _ : E => c := funext fun v => c.fderiv
    rw [h1, h2, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

private theorem hasFDerivAt_gaussExponent (y : E) :
    HasFDerivAt (gaussExponent (E := E)) (((-(2 * π)) • gaussInnerCLM E) y) y := by
  have hd : DifferentiableAt ℝ (fun v : E => ‖v‖ ^ 2) y :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).differentiableAt
  have hfd : HasFDerivAt (fun v : E => ‖v‖ ^ 2) (2 • innerSL ℝ y) y := by
    have h := hd.hasFDerivAt
    rwa [fderiv_norm_sq_apply] at h
  have h2 : HasFDerivAt (fun v : E => -(π * ‖v‖ ^ 2)) (-(π • (2 • innerSL ℝ y))) y :=
    (hfd.const_mul π).neg
  have h2' : HasFDerivAt (gaussExponent (E := E)) (-(π • (2 • innerSL ℝ y))) y := h2
  have hCLM : ((-(2 * π)) • gaussInnerCLM E) y = -(π • (2 • innerSL ℝ y)) := by
    ext z
    simp only [_root_.smul_apply, _root_.neg_apply,
      gaussInnerCLM_apply, smul_eq_mul, nsmul_eq_mul]
    have hSL : innerSL ℝ y z = ⟪y, z⟫ := rfl
    rw [hSL]
    ring
  rw [hCLM]
  exact h2'

private theorem fderiv_gaussExponent_eq :
    fderiv ℝ (gaussExponent (E := E)) = fun y => ((-(2 * π)) • gaussInnerCLM E) y :=
  funext fun y => (hasFDerivAt_gaussExponent y).fderiv

private theorem norm_iteratedFDeriv_gaussExponent_le (i : ℕ) (hi : 1 ≤ i) (y : E) :
    ‖iteratedFDeriv ℝ i (gaussExponent (E := E)) y‖
      ≤ ‖(-(2 * π)) • gaussInnerCLM E‖ * (1 + ‖y‖) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h1 : ‖iteratedFDeriv ℝ (j + 1) (gaussExponent (E := E)) y‖
      = ‖iteratedFDeriv ℝ j (fderiv ℝ (gaussExponent (E := E))) y‖ :=
    (norm_iteratedFDeriv_fderiv).symm
  rw [h1, fderiv_gaussExponent_eq]
  exact norm_iteratedFDeriv_clm_apply_le _ j y

private theorem norm_iteratedFDeriv_gaussProfile_le (n : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ n (gaussProfile (E := E)) y‖
      ≤ (n.factorial : ℝ) * Real.exp (gaussExponent y)
        * ((1 + ‖(-(2 * π)) • gaussInnerCLM E‖) * (1 + ‖y‖)) ^ n := by
  have hA : (0 : ℝ) ≤ ‖(-(2 * π)) • gaussInnerCLM E‖ := ContinuousLinearMap.opNorm_nonneg _
  have hy : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
  have hD1 : (1 : ℝ) ≤ (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) * (1 + ‖y‖) := by nlinarith
  have hcomp : gaussProfile (E := E) = Real.exp ∘ gaussExponent (E := E) := rfl
  rw [hcomp]
  refine norm_iteratedFDeriv_comp_le (𝕜 := ℝ) Real.contDiff_exp contDiff_gaussExponent
    (by exact_mod_cast le_top) y ?_ ?_
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_real_exp,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · intro i hi _
    refine (norm_iteratedFDeriv_gaussExponent_le i hi y).trans ?_
    calc ‖(-(2 * π)) • gaussInnerCLM E‖ * (1 + ‖y‖)
        ≤ (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) * (1 + ‖y‖) := by nlinarith
      _ = ((1 + ‖(-(2 * π)) • gaussInnerCLM E‖) * (1 + ‖y‖)) ^ 1 := (pow_one _).symm
      _ ≤ ((1 + ‖(-(2 * π)) • gaussInnerCLM E‖) * (1 + ‖y‖)) ^ i :=
          pow_le_pow_right₀ hD1 hi

variable (E) in

private def gaussSchwartzMap : 𝓢(E, ℂ) where
  toFun y := (gaussProfile y : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp contDiff_gaussProfile
  decay' := by
    intro k n
    obtain ⟨M, hM0, hM⟩ := gauss_poly_bound (k + n)
    refine ⟨‖Complex.ofRealCLM‖ * ((n.factorial : ℝ)
      * (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) ^ n * M), fun y => ?_⟩
    have hy : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
    have hA : (0 : ℝ) ≤ ‖(-(2 * π)) • gaussInnerCLM E‖ := ContinuousLinearMap.opNorm_nonneg _
    have hcoe : (fun v : E => (gaussProfile v : ℂ))
        = ⇑Complex.ofRealCLM ∘ gaussProfile (E := E) := rfl
    have h1 : ‖iteratedFDeriv ℝ n (fun v : E => (gaussProfile v : ℂ)) y‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ n (gaussProfile (E := E)) y‖ := by
      rw [hcoe]
      exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
        (contDiff_gaussProfile (E := E)).contDiffAt (by exact_mod_cast le_top)
    have h2 := norm_iteratedFDeriv_gaussProfile_le (E := E) n y
    have hexp : Real.exp (gaussExponent y) = Real.exp (-(π * ‖y‖ ^ 2)) := rfl
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun v : E => (gaussProfile v : ℂ)) y‖
        ≤ ‖y‖ ^ k * (‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ n (gaussProfile (E := E)) y‖) := by
          gcongr
      _ ≤ ‖y‖ ^ k * (‖Complex.ofRealCLM‖ * ((n.factorial : ℝ) * Real.exp (gaussExponent y)
            * ((1 + ‖(-(2 * π)) • gaussInnerCLM E‖) * (1 + ‖y‖)) ^ n)) := by
          gcongr
      _ = ‖Complex.ofRealCLM‖ * ((n.factorial : ℝ)
            * (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) ^ n)
            * (‖y‖ ^ k * (1 + ‖y‖) ^ n * Real.exp (-(π * ‖y‖ ^ 2))) := by
          rw [hexp, mul_pow]; ring
      _ ≤ ‖Complex.ofRealCLM‖ * ((n.factorial : ℝ)
            * (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) ^ n)
            * ((1 + ‖y‖) ^ (k + n) * Real.exp (-(π * ‖y‖ ^ 2))) := by
          have hkn : ‖y‖ ^ k * (1 + ‖y‖) ^ n ≤ (1 + ‖y‖) ^ (k + n) := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hy (by linarith) k) (by positivity)
          have hstep : ‖y‖ ^ k * (1 + ‖y‖) ^ n * Real.exp (-(π * ‖y‖ ^ 2))
              ≤ (1 + ‖y‖) ^ (k + n) * Real.exp (-(π * ‖y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hkn (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ ‖Complex.ofRealCLM‖ * ((n.factorial : ℝ)
            * (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) ^ n) * M := by
          gcongr
          exact hM ‖y‖ hy
      _ = ‖Complex.ofRealCLM‖ * ((n.factorial : ℝ)
            * (1 + ‖(-(2 * π)) • gaussInnerCLM E‖) ^ n * M) := by ring

@[scoped simp] private theorem gaussSchwartzMap_apply (y : E) :
    gaussSchwartzMap E y = Complex.exp (-((π : ℂ) * (‖y‖ : ℂ) ^ 2)) := by
  show ((Real.exp (-(π * ‖y‖ ^ 2)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

end Main

end M4aD3Glue

end

end Fold_W2aGauss

section Fold_W2bArchTensor

open Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open LanglandsTunnell.ArchPlace

open scoped SchwartzMap

open Classical

noncomputable section

namespace M4aD3Glue

variable (K : Type) [Field K] [NumberField K]

private def cxDil : mixedSpace K ≃L[ℝ] mixedSpace K :=
  ((LinearEquiv.refl ℝ ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ({w : InfinitePlace K // IsComplex w} → ℂ) (Real.sqrt 2)
      (ne_of_gt (by positivity)))).toContinuousLinearEquiv

@[scoped simp] private theorem cxDil_apply (v : mixedSpace K) :
    cxDil K v = (v.1, Real.sqrt 2 • v.2) := rfl

private def toEuclidGauss : mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  (cxDil K).trans (euclidean.toMixed K).symm

private theorem norm_sq_toEuclidGauss (v : mixedSpace K) :
    ‖toEuclidGauss K v‖ ^ 2
      = (∑ w : {w : InfinitePlace K // IsReal w}, (v.1 w) ^ 2)
        + 2 * ∑ w : {w : InfinitePlace K // IsComplex w}, ‖v.2 w‖ ^ 2 := by
  have happ : toEuclidGauss K v = (euclidean.toMixed K).symm (v.1, Real.sqrt 2 • v.2) := rfl
  have hfst : ((euclidean.toMixed K).symm (v.1, Real.sqrt 2 • v.2)).fst
      = WithLp.toLp 2 (v.1) := rfl
  have hsnd : ((euclidean.toMixed K).symm (v.1, Real.sqrt 2 • v.2)).snd
      = WithLp.toLp 2 (Real.sqrt 2 • v.2) := rfl
  rw [happ, WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]
  have h1 : ‖(WithLp.toLp 2 (v.1) : EuclideanSpace ℝ {w : InfinitePlace K // IsReal w})‖ ^ 2
      = ∑ w : {w : InfinitePlace K // IsReal w}, (v.1 w) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have h2 : ‖(WithLp.toLp 2 (Real.sqrt 2 • v.2) :
        EuclideanSpace ℂ {w : InfinitePlace K // IsComplex w})‖ ^ 2
      = 2 * ∑ w : {w : InfinitePlace K // IsComplex w}, ‖v.2 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : (WithLp.toLp 2 (Real.sqrt 2 • v.2) :
        EuclideanSpace ℂ {w : InfinitePlace K // IsComplex w}) w = Real.sqrt 2 • v.2 w := rfl
    rw [this, _root_.norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [h1, h2]

private def archGaussBase : 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidGauss K)
    (gaussSchwartzMap (euclidean.mixedSpace K))

private theorem archGaussBase_apply (v : mixedSpace K) :
    archGaussBase K v
      = Complex.exp (-((π : ℂ) * ((‖toEuclidGauss K v‖ : ℝ) : ℂ) ^ 2)) := by
  show gaussSchwartzMap (euclidean.mixedSpace K) (toEuclidGauss K v) = _
  rw [gaussSchwartzMap_apply]

variable {K}

private theorem htg_mul' {f g : mixedSpace K → ℂ} (hf : Function.HasTemperateGrowth f)
    (hg : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth fun v => f v * g v := by
  exact hf.mul hg

private theorem htg_pow_clm (c : mixedSpace K →L[ℝ] ℂ) (n : ℕ) :
    Function.HasTemperateGrowth fun v => c v ^ n := by
  exact c.hasTemperateGrowth.pow n

private theorem htg_finset_prod {ι : Type*} (s : Finset ι) (f : ι → mixedSpace K → ℂ)
    (h : ∀ i ∈ s, Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth fun v => ∏ i ∈ s, f i v := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.prod_cons]
    exact htg_mul' (h i (Finset.mem_cons_self _ _))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

private def realCoordCLM (w : {w : InfinitePlace K // IsReal w}) : mixedSpace K →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj w).comp
    (ContinuousLinearMap.fst ℝ ({w : InfinitePlace K // IsReal w} → ℝ)
      ({w : InfinitePlace K // IsComplex w} → ℂ)))

omit [NumberField K] in
@[scoped simp] private theorem realCoordCLM_apply (w : {w : InfinitePlace K // IsReal w}) (v : mixedSpace K) :
    realCoordCLM w v = ((v.1 w : ℝ) : ℂ) := rfl

private def cxCoordCLM (w : {w : InfinitePlace K // IsComplex w}) : mixedSpace K →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj w).comp
    (ContinuousLinearMap.snd ℝ ({w : InfinitePlace K // IsReal w} → ℝ)
      ({w : InfinitePlace K // IsComplex w} → ℂ))

omit [NumberField K] in
@[scoped simp] private theorem cxCoordCLM_apply (w : {w : InfinitePlace K // IsComplex w}) (v : mixedSpace K) :
    cxCoordCLM w v = v.2 w := rfl

private def cxConjCoordCLM (w : {w : InfinitePlace K // IsComplex w}) : mixedSpace K →L[ℝ] ℂ :=
  (Complex.conjCLE.toContinuousLinearMap).comp (cxCoordCLM w)

omit [NumberField K] in
@[scoped simp] private theorem cxConjCoordCLM_apply (w : {w : InfinitePlace K // IsComplex w})
    (v : mixedSpace K) : cxConjCoordCLM w v = starRingEnd ℂ (v.2 w) := rfl

private def archMonomial (a : {w : InfinitePlace K // IsReal w} → ZMod 2)
    (k : {w : InfinitePlace K // IsComplex w} → ℤ) : mixedSpace K → ℂ := fun v =>
  (∏ w : {w : InfinitePlace K // IsReal w}, ((v.1 w : ℝ) : ℂ) ^ ((a w).val)) *
    ∏ w : {w : InfinitePlace K // IsComplex w},
      (starRingEnd ℂ (v.2 w)) ^ (k w).toNat * (v.2 w) ^ (-(k w)).toNat

private theorem hasTemperateGrowth_archMonomial (a : {w : InfinitePlace K // IsReal w} → ZMod 2)
    (k : {w : InfinitePlace K // IsComplex w} → ℤ) :
    Function.HasTemperateGrowth (archMonomial a k) := by
  refine htg_mul' (htg_finset_prod _ _ fun w _ => ?_) (htg_finset_prod _ _ fun w _ => ?_)
  · simpa using htg_pow_clm (realCoordCLM w) ((a w).val)
  · exact htg_mul' (by simpa using htg_pow_clm (cxConjCoordCLM w) (k w).toNat)
      (by simpa using htg_pow_clm (cxCoordCLM w) (-(k w)).toNat)

variable (K) in

private def archGaussTensor (a : {w : InfinitePlace K // IsReal w} → ZMod 2)
    (k : {w : InfinitePlace K // IsComplex w} → ℤ) : 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (archMonomial a k) (archGaussBase K)

private theorem archGaussTensor_apply (a : {w : InfinitePlace K // IsReal w} → ZMod 2)
    (k : {w : InfinitePlace K // IsComplex w} → ℤ) (v : mixedSpace K) :
    archGaussTensor K a k v = archMonomial a k v * archGaussBase K v := by
  have h := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ)
    (hasTemperateGrowth_archMonomial a k) (archGaussBase K) v
  simpa [smul_eq_mul, archGaussTensor] using h

private theorem cexp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Complex.exp (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.prod_cons, Complex.exp_add, ih]

private theorem finset_sum_neg {ι M : Type*} [AddCommGroup M] (s : Finset ι) (f : ι → M) :
    ∑ i ∈ s, -f i = -∑ i ∈ s, f i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, ih, neg_add]

private theorem exp_neg_weighted_split (v : mixedSpace K) :
    Complex.exp (-((π : ℂ) * ((‖toEuclidGauss K v‖ : ℝ) : ℂ) ^ 2))
      = (∏ w : {w : InfinitePlace K // IsReal w},
          Complex.exp (-(π * ((v.1 w : ℝ) : ℂ) ^ 2))) *
        ∏ w : {w : InfinitePlace K // IsComplex w},
          Complex.exp (-(2 * π * ((‖v.2 w‖ : ℝ) : ℂ) ^ 2)) := by
  have h0 : -((π : ℂ) * ((‖toEuclidGauss K v‖ : ℝ) : ℂ) ^ 2)
      = ((-(π * ‖toEuclidGauss K v‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have h1 : (-(π * ‖toEuclidGauss K v‖ ^ 2) : ℝ)
      = (∑ w : {w : InfinitePlace K // IsReal w}, -(π * (v.1 w) ^ 2))
        + ∑ w : {w : InfinitePlace K // IsComplex w}, -(2 * π * ‖v.2 w‖ ^ 2) := by
    rw [norm_sq_toEuclidGauss, finset_sum_neg, finset_sum_neg, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  rw [h0, h1]
  push_cast
  rw [Complex.exp_add, cexp_sum, cexp_sum]

private theorem archGaussTensor_eq_prod (a : {w : InfinitePlace K // IsReal w} → ZMod 2)
    (k : {w : InfinitePlace K // IsComplex w} → ℤ) (v : mixedSpace K) :
    archGaussTensor K a k v
      = (∏ w : {w : InfinitePlace K // IsReal w}, realTestFun (a w) (v.1 w)) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, complexTestFun (k w) (v.2 w) := by
  rw [archGaussTensor_apply, archGaussBase_apply, exp_neg_weighted_split]
  unfold archMonomial realTestFun complexTestFun
  simp only [Finset.prod_mul_distrib]
  ring

end M4aD3Glue

end

end Fold_W2bArchTensor

section Fold_Witness

open NumberField IsDedekindDomain MeasureTheory NumberField.AdelicFourier

open scoped SchwartzMap

noncomputable section

namespace M4aTate
namespace Witness

section ClopenIndicator

variable {X : Type*} [TopologicalSpace X] {M : Type*} [Zero M]

private theorem isLocallyConstant_indicator_of_isClopen {U : Set X} (hU : IsClopen U) (c : M) :
    IsLocallyConstant (U.indicator fun _ => c) := by
  classical
  intro s
  have hpre : (U.indicator fun _ => c) ⁻¹' s
      = (if c ∈ s then U else ∅) ∪ (if (0 : M) ∈ s then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases hcs : c ∈ s <;> by_cases h0s : (0 : M) ∈ s <;>
      simp [hx, hcs, h0s]
  rw [hpre]
  refine IsOpen.union ?_ ?_
  · split_ifs
    · exact hU.2
    · exact isOpen_empty
  · split_ifs
    · exact hU.1.isOpen_compl
    · exact isOpen_empty

private theorem hasCompactSupport_indicator_of_isCompact {U : Set X} (hUc : IsCompact U)
    (hUcl : IsClosed U) (c : M) :
    HasCompactSupport (U.indicator fun _ => c) := by
  have hsupp : Function.support (U.indicator fun _ => c) ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx (Set.indicator_of_notMem hxU _)
  have hsub : tsupport (U.indicator fun _ => c) ⊆ U := closure_minimal hsupp hUcl
  exact IsCompact.of_isClosed_subset hUc (isClosed_tsupport _) hsub

end ClopenIndicator

variable (F : Type*) [Field F] [NumberField F]

end M4aTate.Witness

end

end Fold_Witness

section Fold_W2cFinSide

open IsDedekindDomain NumberField MeasureTheory

open NumberField.TateGlobal.ShellSupport NumberField.TateGlobal

open Classical

noncomputable section

namespace M4aD3Glue

variable {F : Type} [Field F] [NumberField F]

private def finBox (S : Finset (HeightOneSpectrum (𝓞 F)))
    (B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)) :
    Set (FiniteAdeleRing (𝓞 F) F) :=
  {y | (∀ v ∈ S, y v ∈ B v) ∧ ∀ v, v ∉ S → y v ∈ v.adicCompletionIntegers F}

private theorem finBox_eq (S : Finset (HeightOneSpectrum (𝓞 F)))
    (B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)) :
    finBox S B
      = (⋂ v ∈ S, (fun y : FiniteAdeleRing (𝓞 F) F => y v) ⁻¹' B v) ∩ integralOff S := by
  ext y
  simp only [finBox, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
    integralOff]

private theorem isOpen_finBox {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)}
    (hB : ∀ v ∈ S, IsOpen (B v)) : IsOpen (finBox S B) := by
  rw [finBox_eq]
  refine IsOpen.inter ?_ (isOpen_integralOff S)
  exact isOpen_biInter_finset fun v hv =>
    (hB v hv).preimage (RestrictedProduct.continuous_eval v)

private theorem isClosed_integralOff (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (integralOff (F := F) S) := by
  have h : integralOff (F := F) S
      = ⋂ v, ⋂ (_ : v ∉ S), (fun y : FiniteAdeleRing (𝓞 F) F => y v) ⁻¹'
          (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    ext y
    simp only [integralOff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [h]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    IsClosed.preimage (RestrictedProduct.continuous_eval v) (Valued.isClosed_valuationSubring _)

private theorem isClosed_finBox {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)}
    (hB : ∀ v ∈ S, IsClosed (B v)) : IsClosed (finBox S B) := by
  rw [finBox_eq]
  refine IsClosed.inter ?_ (isClosed_integralOff S)
  exact isClosed_biInter fun v hv =>
    IsClosed.preimage (RestrictedProduct.continuous_eval v) (hB v hv)

private theorem exists_subset_boxAt_of_isCompact (ϖ : Uniformizers F) (v : HeightOneSpectrum (𝓞 F))
    {B : Set (v.adicCompletion F)} (hB : IsCompact B) : ∃ m : ℕ, B ⊆ boxAt ϖ v m := by
  have hcover : B ⊆ ⋃ m : ℕ, boxAt ϖ v m := fun y _ =>
    Set.mem_iUnion.mpr (mem_boxAt_exists ϖ v y)
  obtain ⟨t, ht⟩ := hB.elim_finite_subcover (boxAt ϖ v) (isOpen_boxAt ϖ v) hcover
  rcases t.eq_empty_or_nonempty with rfl | htne
  · refine ⟨0, fun y hy => ?_⟩
    have h := ht hy
    simp at h
  · refine ⟨t.max' htne, fun y hy => ?_⟩
    obtain ⟨m, hm, hym⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact boxAt_mono ϖ v (t.le_max' m hm) hym

open scoped Classical in
private def scaleAdele (S : Finset (HeightOneSpectrum (𝓞 F))) (ϖ : Uniformizers F)
    (m : HeightOneSpectrum (𝓞 F) → ℕ) : FiniteAdeleRing (𝓞 F) F :=
  ⟨fun v => if v ∈ S then ((ϖ.ϖ v ^ m v : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1,
    Filter.eventually_cofinite.mpr (Set.Finite.subset S.finite_toSet fun v hv => by
      by_contra hvS
      have hvS' : v ∉ S := fun h => hvS (Finset.mem_coe.mpr h)
      exact hv (show (if v ∈ S then ((ϖ.ϖ v ^ m v : (v.adicCompletion F)ˣ) : v.adicCompletion F)
          else 1) ∈ v.adicCompletionIntegers F by rw [ite_eq_right hvS']; exact one_mem _))⟩

open scoped Classical in
private def scaleAdeleInv (S : Finset (HeightOneSpectrum (𝓞 F))) (ϖ : Uniformizers F)
    (m : HeightOneSpectrum (𝓞 F) → ℕ) : FiniteAdeleRing (𝓞 F) F :=
  ⟨fun v => if v ∈ S then (((ϖ.ϖ v ^ m v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1,
    Filter.eventually_cofinite.mpr (Set.Finite.subset S.finite_toSet fun v hv => by
      by_contra hvS
      have hvS' : v ∉ S := fun h => hvS (Finset.mem_coe.mpr h)
      exact hv (show (if v ∈ S then (((ϖ.ϖ v ^ m v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
          else 1) ∈ v.adicCompletionIntegers F by rw [ite_eq_right hvS']; exact one_mem _))⟩

open scoped Classical in
private theorem scaleAdeleInv_mul_scaleAdele (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ϖ : Uniformizers F) (m : HeightOneSpectrum (𝓞 F) → ℕ) :
    scaleAdeleInv S ϖ m * scaleAdele S ϖ m = 1 := by
  refine RestrictedProduct.ext _ _ fun v => ?_
  show (scaleAdeleInv S ϖ m) v * (scaleAdele S ϖ m) v = 1
  by_cases hv : v ∈ S
  · show (if v ∈ S then (((ϖ.ϖ v ^ m v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1)
        * (if v ∈ S then ((ϖ.ϖ v ^ m v : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1) = 1
    rw [ite_eq_left hv, ite_eq_left hv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · show (if v ∈ S then (((ϖ.ϖ v ^ m v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1)
        * (if v ∈ S then ((ϖ.ϖ v ^ m v : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1) = 1
    rw [ite_eq_right hv, ite_eq_right hv, one_mul]

open scoped Classical in
private theorem finBox_subset_image (S : Finset (HeightOneSpectrum (𝓞 F))) (ϖ : Uniformizers F)
    (m : HeightOneSpectrum (𝓞 F) → ℕ)
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)}
    (hm : ∀ v ∈ S, B v ⊆ boxAt ϖ v (m v)) :
    finBox S B
      ⊆ (fun z => scaleAdeleInv S ϖ m * z) '' AdelicLevel.integralFiniteAdeles (𝓞 F) F := by
  intro y hy
  refine ⟨scaleAdele S ϖ m * y, fun v => ?_, ?_⟩
  · show (scaleAdele S ϖ m) v * y v ∈ v.adicCompletionIntegers F
    by_cases hv : v ∈ S
    · have hbox : y v ∈ boxAt ϖ v (m v) := hm v hv (hy.1 v hv)
      show (if v ∈ S then ((ϖ.ϖ v ^ m v : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1)
          * y v ∈ v.adicCompletionIntegers F
      rw [ite_eq_left hv]
      exact hbox
    · show (if v ∈ S then ((ϖ.ϖ v ^ m v : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1)
          * y v ∈ v.adicCompletionIntegers F
      rw [ite_eq_right hv, one_mul]
      exact hy.2 v hv
  · show scaleAdeleInv S ϖ m * (scaleAdele S ϖ m * y) = y
    rw [← mul_assoc, scaleAdeleInv_mul_scaleAdele, one_mul]

private theorem isCompact_finBox {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)} (ϖ : Uniformizers F)
    (hBcl : ∀ v ∈ S, IsClosed (B v)) (hBcp : ∀ v ∈ S, IsCompact (B v)) :
    IsCompact (finBox S B) := by
  classical
  choose! m hm using fun v (hv : v ∈ S) => exists_subset_boxAt_of_isCompact ϖ v (hBcp v hv)
  have himg : IsCompact ((fun z => scaleAdeleInv S ϖ m * z) ''
      AdelicLevel.integralFiniteAdeles (𝓞 F) F) :=
    (AdelicLevel.isCompact_integralFiniteAdeles (𝓞 F) F).image (continuous_const_mul _)
  exact himg.of_isClosed_subset (isClosed_finBox hBcl) (finBox_subset_image S ϖ m hm)

private def finBoxIndicator (S : Finset (HeightOneSpectrum (𝓞 F)))
    (B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)) :
    FiniteAdeleRing (𝓞 F) F → ℂ :=
  (finBox S B).indicator fun _ => 1

private theorem isLocallyConstant_finBoxIndicator {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)}
    (hBo : ∀ v ∈ S, IsOpen (B v)) (hBc : ∀ v ∈ S, IsClosed (B v)) :
    IsLocallyConstant (finBoxIndicator S B) :=
  M4aTate.Witness.isLocallyConstant_indicator_of_isClopen
    ⟨isClosed_finBox hBc, isOpen_finBox hBo⟩ 1

private theorem hasCompactSupport_finBoxIndicator {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)} (ϖ : Uniformizers F)
    (hBc : ∀ v ∈ S, IsClosed (B v)) (hBcp : ∀ v ∈ S, IsCompact (B v)) :
    HasCompactSupport (finBoxIndicator S B) :=
  M4aTate.Witness.hasCompactSupport_indicator_of_isCompact
    (isCompact_finBox ϖ hBc hBcp) (isClosed_finBox hBc) 1

private def d3Witness (S : Finset (HeightOneSpectrum (𝓞 F)))
    (B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F))
    (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) : AdeleRing (𝓞 F) F → ℂ :=
  fun x => archGaussTensor F a k (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
    * finBoxIndicator S B x.2

private theorem d3Witness_mem_pureTensorSet {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)} (ϖ : Uniformizers F)
    (hBo : ∀ v ∈ S, IsOpen (B v)) (hBc : ∀ v ∈ S, IsClosed (B v))
    (hBcp : ∀ v ∈ S, IsCompact (B v))
    (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) :
    d3Witness S B a k ∈ NumberField.AdelicFourier.pureTensorSet F :=
  NumberField.AdelicFourier.tensor_mem_pureTensorSet (archGaussTensor F a k)
    (finBoxIndicator S B) (isLocallyConstant_finBoxIndicator hBo hBc)
    (hasCompactSupport_finBoxIndicator ϖ hBc hBcp)

private theorem d3Witness_mem_schwartzBruhat {S : Finset (HeightOneSpectrum (𝓞 F))}
    {B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F)} (ϖ : Uniformizers F)
    (hBo : ∀ v ∈ S, IsOpen (B v)) (hBc : ∀ v ∈ S, IsClosed (B v))
    (hBcp : ∀ v ∈ S, IsCompact (B v))
    (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) :
    d3Witness S B a k ∈ NumberField.AdelicFourier.schwartzBruhat F :=
  NumberField.AdelicFourier.mem_schwartzBruhat_of_mem_pureTensorSet
    (d3Witness_mem_pureTensorSet ϖ hBo hBc hBcp a k)

end M4aD3Glue

end

end Fold_W2cFinSide

section FoldGamma1b

namespace M4aD3Glue

private theorem circleHom_eq_exp (u : ℝ → Circle) (hadd : ∀ a b : ℝ, u (a + b) = u a * u b)
    (hc : Continuous u) :
    ∃ τ : ℝ, ∀ t : ℝ, (u t : ℂ) = Complex.exp (Complex.I * (τ * t)) := by
  set v : ℝ → ℂ := fun t => ((u t : Circle) : ℂ) with hv
  have hvc : Continuous v := continuous_subtype_val.comp hc
  have hvmul : ∀ a b : ℝ, v (a + b) = v a * v b := by
    intro a b
    simp only [hv]
    rw [hadd a b]
    exact Circle.coe_mul _ _
  have hvnorm : ∀ t : ℝ, ‖v t‖ = 1 := fun t => Circle.norm_coe (u t)
  have hvne : ∀ t : ℝ, v t ≠ 0 := fun t => Circle.coe_ne_zero (u t)
  have hv0 : v 0 = 1 := by
    have h := hvmul 0 0
    rw [add_zero] at h
    exact (mul_left_cancel₀ (hvne 0) (by rw [mul_one, ← h])).symm
  set F : ℝ → ℂ := fun x => ∫ t in (0:ℝ)..x, v t with hF
  have hFint : ∀ a b : ℝ, IntervalIntegrable v MeasureTheory.volume a b := fun a b =>
    hvc.intervalIntegrable a b
  have hFderiv : ∀ x : ℝ, HasDerivAt F (v x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right (hFint 0 x)
      (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  obtain ⟨δ, hFδ⟩ : ∃ δ : ℝ, F δ ≠ 0 := by
    have h0 : HasDerivAt F 1 0 := by
      have := hFderiv 0
      rw [hv0] at this
      exact this
    have hs := hasDerivAt_iff_tendsto_slope.mp h0
    have hne : ∀ᶠ x in nhdsWithin 0 {(0:ℝ)}ᶜ, slope F 0 x ≠ 0 :=
      hs.eventually_ne one_ne_zero
    obtain ⟨δ, hδ2⟩ := hne.exists
    refine ⟨δ, fun h0' => hδ2 ?_⟩
    simp [slope, h0', hF0]
  have hkey : ∀ x : ℝ, v x * F δ = F (x + δ) - F x := by
    intro x
    have hadj : F x + (∫ t in x..(x + δ), v t) = F (x + δ) :=
      intervalIntegral.integral_add_adjacent_intervals (hFint 0 x) (hFint x (x + δ))
    have hshift : (∫ t in (0:ℝ)..δ, v (t + x)) = ∫ t in x..(x + δ), v t := by
      have h := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := δ) v x
      rw [h, zero_add, add_comm δ x]
    have hmulstep : (∫ t in (0:ℝ)..δ, v (t + x)) = v x * F δ := by
      have hpt : ∀ t : ℝ, v (t + x) = v x * v t := by
        intro t
        rw [add_comm, hvmul]
      simp only [hpt]
      rw [intervalIntegral.integral_const_mul]
    rw [← hmulstep, hshift, ← hadj]
    ring
  set c : ℂ := (v δ - 1) / F δ with hcdef
  have hvderiv : ∀ x : ℝ, HasDerivAt v (c * v x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => F (y + δ)) (v (x + δ)) x := by
      simpa using (hFderiv (x + δ)).comp_add_const x δ
    have h2 : HasDerivAt (fun y : ℝ => (F (y + δ) - F y) / F δ)
        ((v (x + δ) - v x) / F δ) x := (h1.sub (hFderiv x)).div_const _
    have h3 : (fun y : ℝ => (F (y + δ) - F y) / F δ) = v := by
      funext y
      rw [eq_comm, eq_div_iff hFδ]
      exact hkey y
    rw [h3] at h2
    convert h2 using 1
    rw [hcdef, hvmul x δ]
    field_simp [hFδ]
  have hconst : ∀ x : ℝ, v x = Complex.exp (c * (x : ℂ)) := by
    have hg : ∀ y : ℝ, HasDerivAt (fun z : ℝ => v z * Complex.exp (-c * (z : ℂ))) (0 : ℂ) y := by
      intro y
      have hlin : HasDerivAt (fun z : ℝ => -c * (z : ℂ)) (-c) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-c)
      have he : HasDerivAt (fun z : ℝ => Complex.exp (-c * (z : ℂ)))
          (Complex.exp (-c * (y : ℂ)) * -c) y := by simpa using hlin.cexp
      have hprod := (hvderiv y).mul he
      have hfeq : (fun z : ℝ => v z * Complex.exp (-c * (z : ℂ)))
          = v * fun z : ℝ => Complex.exp (-c * (z : ℂ)) := rfl
      rw [hfeq]
      convert hprod using 1
      all_goals first | rfl | ring
    have hdiff : Differentiable ℝ (fun z : ℝ => v z * Complex.exp (-c * (z : ℂ))) :=
      fun y => (hg y).differentiableAt
    have hz : ∀ y : ℝ, deriv (fun z : ℝ => v z * Complex.exp (-c * (z : ℂ))) y = 0 :=
      fun y => (hg y).deriv
    intro x
    have hcx := is_const_of_deriv_eq_zero hdiff hz x 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hv0] at hcx
    rw [neg_mul, Complex.exp_neg] at hcx
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp hcx
  have hre : c.re = 0 := by
    have h1 := hvnorm 1
    rw [hconst 1, Complex.norm_exp] at h1
    have h2 := (Real.exp_eq_one_iff _).mp h1
    simpa using h2
  refine ⟨c.im, fun t => ?_⟩
  have hct : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  show v t = _
  rw [hconst t]
  congr 1
  conv_lhs => rw [hct]
  ring

end M4aD3Glue

end FoldGamma1b

section FoldGamma1c

namespace M4aD3Glue

private theorem realUnits_char_classification_of_gamma1b
    (γ1b : ∀ (u : ℝ → Circle), (∀ a b : ℝ, u (a + b) = u a * u b) → Continuous u →
      ∃ τ : ℝ, ∀ t : ℝ, (u t : ℂ) = Complex.exp (Complex.I * (τ * t)))
    (χ : ℝˣ →* ℂˣ)
    (hc : Continuous χ) (hu : ∀ x : ℝˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) :
    ∃ (ε : Bool) (τ : ℝ), ∀ x : ℝˣ,
      ((χ x : ℂˣ) : ℂ)
        = (if ε then (Real.sign (x : ℝ) : ℂ) else 1)
          * Complex.exp (Complex.I * (τ * Real.log |(x : ℝ)|)) := by
  set P : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t) with hP
  have hPadd : ∀ a b : ℝ, P (a + b) = P a * P b := by
    intro a b
    apply Units.ext
    simp [hP, Real.exp_add]
  have hPcont : Continuous P := by
    rw [Units.continuous_iff]
    constructor
    · exact Real.continuous_exp.congr fun t => by simp [hP]
    · exact (Real.continuous_exp.comp continuous_neg).congr fun t => by
        simp [hP, Real.exp_neg]
  set u : ℝ → Circle := fun t =>
    ⟨((χ (P t) : ℂˣ) : ℂ), by simp [Submonoid.unitSphere, hu (P t)]⟩ with hudef
  have huadd : ∀ a b : ℝ, u (a + b) = u a * u b := by
    intro a b
    apply Subtype.ext
    rw [Circle.coe_mul]
    simp only [hudef]
    rw [hPadd, map_mul]
    exact Units.val_mul _ _
  have hucont : Continuous u := by
    apply Continuous.subtype_mk
    have h1 : Continuous fun t : ℝ => χ (P t) := hc.comp hPcont
    exact (Units.continuous_iff.mp h1).1
  obtain ⟨τ, hτ⟩ := γ1b u huadd hucont
  have hpos : ∀ x : ℝˣ, 0 < (x : ℝ) →
      ((χ x : ℂˣ) : ℂ) = Complex.exp (Complex.I * (τ * Real.log |(x : ℝ)|)) := by
    intro x hx
    have hxP : x = P (Real.log (x : ℝ)) := by
      apply Units.ext
      simp [hP, Real.exp_log hx]
    rw [hxP]
    have habs : |((P (Real.log (x : ℝ)) : ℝˣ) : ℝ)| = Real.exp (Real.log (x : ℝ)) := by
      simp [hP, abs_of_pos (Real.exp_pos _)]
    rw [habs, Real.log_exp]
    simpa [hudef] using hτ (Real.log (x : ℝ))
  have hν : ((χ (-1 : ℝˣ) : ℂˣ) : ℂ) = 1 ∨ ((χ (-1 : ℝˣ) : ℂˣ) : ℂ) = -1 := by
    have hm : (-1 : ℝˣ) * (-1 : ℝˣ) = 1 := by
      apply Units.ext
      simp
    have h2 : ((χ (-1 : ℝˣ) : ℂˣ) : ℂ) * ((χ (-1 : ℝˣ) : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hm, map_one, Units.val_one]
    exact mul_self_eq_one_iff.mp h2
  have hnegdec : ∀ x : ℝˣ, (x : ℝ) < 0 → x = (-1 : ℝˣ) * P (Real.log |(x : ℝ)|) := by
    intro x hx
    apply Units.ext
    have habs : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (Units.ne_zero x)
    rw [Units.val_mul]
    simp only [hP, Units.val_mk0]
    rw [Real.exp_log habs, abs_of_neg hx]
    simp
  have hχneg : ∀ x : ℝˣ, (x : ℝ) < 0 →
      ((χ x : ℂˣ) : ℂ) = ((χ (-1 : ℝˣ) : ℂˣ) : ℂ)
        * Complex.exp (Complex.I * (τ * Real.log |(x : ℝ)|)) := by
    intro x hx
    have hPpos : (0 : ℝ) < ((P (Real.log |(x : ℝ)|) : ℝˣ) : ℝ) := by
      simp [hP, Real.exp_pos]
    have habs2 : |((P (Real.log |(x : ℝ)|) : ℝˣ) : ℝ)| = |(x : ℝ)| := by
      simp only [hP, Units.val_mk0]
      rw [abs_of_pos (Real.exp_pos _), Real.exp_log (abs_pos.mpr (Units.ne_zero x))]
    have hPv := hpos _ hPpos
    rw [habs2] at hPv
    calc ((χ x : ℂˣ) : ℂ)
        = ((χ ((-1 : ℝˣ) * P (Real.log |(x : ℝ)|)) : ℂˣ) : ℂ) := by
          rw [← hnegdec x hx]
      _ = ((χ (-1 : ℝˣ) : ℂˣ) : ℂ) * ((χ (P (Real.log |(x : ℝ)|)) : ℂˣ) : ℂ) := by
          rw [map_mul, Units.val_mul]
      _ = ((χ (-1 : ℝˣ) : ℂˣ) : ℂ)
          * Complex.exp (Complex.I * (τ * Real.log |(x : ℝ)|)) := by
          rw [hPv]
  rcases hν with h1 | h1
  · refine ⟨false, τ, fun x => ?_⟩
    rcases lt_or_gt_of_ne (Units.ne_zero x : (x : ℝ) ≠ 0) with hx | hx
    · rw [hχneg x hx, h1]
      simp
    · rw [hpos x hx]
      simp
  · refine ⟨true, τ, fun x => ?_⟩
    rcases lt_or_gt_of_ne (Units.ne_zero x : (x : ℝ) ≠ 0) with hx | hx
    · rw [hχneg x hx, h1, Real.sign_of_neg hx]
      simp
    · rw [hpos x hx, Real.sign_of_pos hx]
      simp

end M4aD3Glue

end FoldGamma1c

section FoldGamma1d

namespace M4aD3Glue

private theorem complexUnits_char_classification_of_gamma1b
    (γ1b : ∀ (u : ℝ → Circle), (∀ a b : ℝ, u (a + b) = u a * u b) → Continuous u →
      ∃ τ : ℝ, ∀ t : ℝ, (u t : ℂ) = Complex.exp (Complex.I * (τ * t)))
    (χ : ℂˣ →* ℂˣ)
    (hc : Continuous χ) (hu : ∀ z : ℂˣ, ‖((χ z : ℂˣ) : ℂ)‖ = 1) :
    ∃ (k : ℤ) (τ : ℝ), ∀ z : ℂˣ,
      ((χ z : ℂˣ) : ℂ)
        = (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k)
          * Complex.exp (Complex.I * (τ * Real.log ‖(z : ℂ)‖)) := by
  set Pc : ℝ → ℂˣ := fun t =>
    Units.mk0 ((Real.exp t : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)) with hPc
  have hPcadd : ∀ a b : ℝ, Pc (a + b) = Pc a * Pc b := by
    intro a b
    apply Units.ext
    rw [Units.val_mul]
    simp only [hPc, Units.val_mk0]
    push_cast [Real.exp_add]
    ring
  have hPccont : Continuous Pc := by
    rw [Units.continuous_iff]
    constructor
    · exact (Complex.continuous_ofReal.comp Real.continuous_exp).congr fun t => by simp [hPc]
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).congr
        fun t => by simp [hPc, Real.exp_neg, Complex.ofReal_inv]
  set C1 : ℝ → ℂˣ := fun t =>
    Units.mk0 (Complex.exp ((t : ℂ) * Complex.I)) (Complex.exp_ne_zero _) with hC1
  have hC1add : ∀ a b : ℝ, C1 (a + b) = C1 a * C1 b := by
    intro a b
    apply Units.ext
    rw [Units.val_mul]
    simp only [hC1, Units.val_mk0]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hC1cont : Continuous C1 := by
    have hinner : Continuous fun t : ℝ => (t : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul continuous_const
    rw [Units.continuous_iff]
    constructor
    · exact (Complex.continuous_exp.comp hinner).congr fun t => by simp [hC1]
    · exact (Complex.continuous_exp.comp hinner.neg).congr fun t => by
        simp [hC1, Complex.exp_neg]
  set u₁ : ℝ → Circle := fun t =>
    ⟨((χ (C1 t) : ℂˣ) : ℂ), by simp [Submonoid.unitSphere, hu (C1 t)]⟩ with hu1def
  have hu1add : ∀ a b : ℝ, u₁ (a + b) = u₁ a * u₁ b := by
    intro a b
    apply Subtype.ext
    rw [Circle.coe_mul]
    simp only [hu1def]
    rw [hC1add, map_mul]
    exact Units.val_mul _ _
  have hu1cont : Continuous u₁ := by
    apply Continuous.subtype_mk
    have h1 : Continuous fun t : ℝ => χ (C1 t) := hc.comp hC1cont
    exact (Units.continuous_iff.mp h1).1
  set u₂ : ℝ → Circle := fun t =>
    ⟨((χ (Pc t) : ℂˣ) : ℂ), by simp [Submonoid.unitSphere, hu (Pc t)]⟩ with hu2def
  have hu2add : ∀ a b : ℝ, u₂ (a + b) = u₂ a * u₂ b := by
    intro a b
    apply Subtype.ext
    rw [Circle.coe_mul]
    simp only [hu2def]
    rw [hPcadd, map_mul]
    exact Units.val_mul _ _
  have hu2cont : Continuous u₂ := by
    apply Continuous.subtype_mk
    have h1 : Continuous fun t : ℝ => χ (Pc t) := hc.comp hPccont
    exact (Units.continuous_iff.mp h1).1
  obtain ⟨α, hα⟩ := γ1b u₁ hu1add hu1cont
  obtain ⟨τ, hτ2⟩ := γ1b u₂ hu2add hu2cont
  have h2πC : C1 (2 * Real.pi) = 1 := by
    apply Units.ext
    simp only [hC1, Units.val_mk0, Units.val_one]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hper : Complex.exp (Complex.I * ((α : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
    have h : ((χ (C1 (2 * Real.pi)) : ℂˣ) : ℂ)
        = Complex.exp (Complex.I * ((α : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) := hα (2 * Real.pi)
    rw [h2πC, map_one, Units.val_one] at h
    exact h.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hper
  have hα_eq : α = (n : ℝ) := by
    have h3 : Complex.I * ((α : ℂ) * ((2 * Real.pi : ℝ) : ℂ))
        = Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ))) := by
      rw [hn]
      ring
    have h2 : ((α : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = (n : ℂ) * (2 * (Real.pi : ℂ)) :=
      mul_left_cancel₀ Complex.I_ne_zero h3
    have h5 : α * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
    exact mul_right_cancel₀ (ne_of_gt Real.two_pi_pos) h5
  have hz_norm_pos : ∀ z : ℂˣ, (0 : ℝ) < ‖(z : ℂ)‖ := fun z =>
    norm_pos_iff.mpr (Units.ne_zero z)
  have hdec : ∀ z : ℂˣ, z = C1 (Complex.arg (z : ℂ)) * Pc (Real.log ‖(z : ℂ)‖) := by
    intro z
    apply Units.ext
    rw [Units.val_mul]
    simp only [hC1, hPc, Units.val_mk0]
    rw [Real.exp_log (hz_norm_pos z), mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm
  refine ⟨n, τ, fun z => ?_⟩
  have hsplit : ((χ z : ℂˣ) : ℂ)
      = ((χ (C1 (Complex.arg (z : ℂ))) : ℂˣ) : ℂ)
        * ((χ (Pc (Real.log ‖(z : ℂ)‖)) : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← map_mul, ← hdec z]
  have hC1val : ((χ (C1 (Complex.arg (z : ℂ))) : ℂˣ) : ℂ)
      = Complex.exp (Complex.I * (α * Complex.arg (z : ℂ))) := hα (Complex.arg (z : ℂ))
  have hPcval : ((χ (Pc (Real.log ‖(z : ℂ)‖)) : ℂˣ) : ℂ)
      = Complex.exp (Complex.I * (τ * Real.log ‖(z : ℂ)‖)) := hτ2 (Real.log ‖(z : ℂ)‖)
  have hfrac : (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
      = Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) := by
    rw [div_eq_iff (by exact_mod_cast (hz_norm_pos z).ne' : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0),
      mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm
  have hpow : (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (n : ℤ))
      = Complex.exp ((n : ℂ) * ((Complex.arg (z : ℂ) : ℂ) * Complex.I)) := by
    rw [hfrac]
    exact (Complex.exp_int_mul _ n).symm
  rw [hsplit, hC1val, hPcval, hpow]
  congr 1
  rw [hα_eq]
  push_cast
  ring_nf

end M4aD3Glue

end FoldGamma1d

section FoldGamma2RHelp

open MeasureTheory Set LanglandsTunnell LanglandsTunnell.TateLocal LanglandsTunnell.ArchPlace
open scoped Real

namespace M4aD3Glue

end M4aD3Glue

end FoldGamma2RHelp

section FoldGamma2REval

open MeasureTheory Set LanglandsTunnell LanglandsTunnell.TateLocal LanglandsTunnell.ArchPlace
open scoped Real

namespace M4aD3Glue

private theorem integral_comp_abs_cx' {f : ℝ → ℂ} :
    ∫ x, f |x| = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have eq : ∫ (x : ℝ) in Ioi 0, f |x| = ∫ (x : ℝ) in Ioi 0, f x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun _ hx => ?_)
    rw [abs_eq_self.mpr (le_of_lt (by exact hx))]
  by_cases hf : IntegrableOn (fun x => f |x|) (Ioi 0)
  · have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
    calc
      _ = (∫ x in Iic 0, f |x|) + ∫ x in Ioi 0, f |x| := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi int_Iic hf,
          Iic_union_Ioi, Measure.restrict_univ]
      _ = 2 * ∫ x in Ioi 0, f x := by
        rw [two_mul, eq]
        congr! 1
        rw [← neg_zero, ← integral_comp_neg_Iic, neg_zero]
        refine setIntegral_congr_fun measurableSet_Iic (fun _ hx => ?_)
        rw [abs_eq_neg_self.mpr (by exact hx)]
  · have : ¬ Integrable (fun x => f |x|) := by
      contrapose hf
      exact hf.integrableOn
    rw [← eq, integral_undef hf, integral_undef this, mul_zero]

private theorem exp_I_mul_log' {τ t : ℝ} (ht : 0 < t) :
    Complex.exp (Complex.I * (τ * Real.log t)) = (t : ℂ) ^ (Complex.I * τ) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne')]
  rw [← Complex.ofReal_log ht.le]
  ring_nf

private theorem mellin_gaussian' {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t : ℝ => (Real.exp (-(Real.pi * t ^ 2)) : ℂ)) z
      = (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ (-(z / 2)) * Complex.Gamma (z / 2) := by
  have h1 : (fun t : ℝ => (Real.exp (-(Real.pi * t ^ 2)) : ℂ))
      = fun t : ℝ => (fun u : ℝ => (Real.exp (-(Real.pi * u)) : ℂ)) (t ^ (2 : ℝ)) := by
    funext t
    have hp : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast t 2]
      norm_num
    rw [hp]
  have h2 := mellin_comp_rpow (fun u : ℝ => (Real.exp (-(Real.pi * u)) : ℂ)) z (2 : ℝ)
  have h3 := mellin_comp_mul_left (fun u : ℝ => (Real.exp (-u) : ℂ)) (z / 2) Real.pi_pos
  have h4 : (fun u : ℝ => (Real.exp (-(Real.pi * u)) : ℂ))
      = fun u : ℝ => (fun v : ℝ => (Real.exp (-v) : ℂ)) (Real.pi * u) := by
    funext u; rfl
  have h5 : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (z / 2) = Complex.Gamma (z / 2) := by
    have h6 : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (z / 2)
        = Complex.GammaIntegral (z / 2) := by
      rw [Complex.GammaIntegral_eq_mellin]
    rw [h6, ← Complex.Gamma_eq_integral (by simpa using hz)]
  have hcast : z / ((2 : ℝ) : ℂ) = z / 2 := by norm_num
  rw [h1, h2, hcast, h4, h3, h5]
  rw [Complex.real_smul, smul_eq_mul]
  have habs : |(2 : ℝ)|⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [habs]
  push_cast
  ring

private theorem realZeta_classified_eval (ε : Bool) (τ : ℝ) (χ : ℝˣ →* ℂˣ)
    (hχ : ∀ u : ℝˣ, ((χ u : ℂˣ) : ℂ)
      = (if ε then (Real.sign (u : ℝ) : ℂ) else 1)
        * Complex.exp (Complex.I * (τ * Real.log |(u : ℝ)|)))
    (s : ℂ) (hs : 0 < (s + Complex.I * τ + (if ε then 1 else 0)).re) :
    realZeta volume (realTestFun (if ε then 1 else 0)) χ s
      = Complex.Gammaℝ (s + Complex.I * τ + (if ε then 1 else 0)) := by
  set z : ℂ := s + Complex.I * τ + (if ε then 1 else 0) with hzdef
  set a : ZMod 2 := if ε then 1 else 0 with hadef
  have havN : a.val = if ε then 1 else 0 := by
    cases ε <;> simp [hadef]
    all_goals decide
  have hav : (a.val : ℂ) = if ε then 1 else 0 := by
    rw [havN]; cases ε <;> simp
  have hpt : ∀ x : ℝ, x ≠ 0 →
      realTestFun a x * charExt χ x * ((‖x‖ : ℂ) ^ (s - 1))
        = (((|x| : ℝ) : ℂ) ^ (z - 1)) * (Real.exp (-(Real.pi * |x| ^ 2)) : ℂ) := by
    intro x hx
    have habs0 : (0 : ℝ) < |x| := abs_pos.mpr hx
    have habsC : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast habs0.ne'
    rw [charExt_of_ne_zero χ hx, hχ (Units.mk0 x hx)]
    simp only [realTestFun, Units.val_mk0]
    have hexp : Complex.exp (-(↑Real.pi * (x : ℂ) ^ 2))
        = (Real.exp (-(Real.pi * |x| ^ 2)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast [sq_abs]
      ring_nf
    have hpow : ((x : ℂ) ^ (a.val : ℕ)) * (if ε then ((Real.sign x : ℝ) : ℂ) else 1)
        = ((|x| : ℝ) : ℂ) ^ (a.val : ℕ) := by
      cases ε
      · simp [hadef]
      · simp only [hadef, ite_true]
        have h1 : ((1 : ZMod 2)).val = 1 := by decide
        rw [h1]
        rcases lt_or_gt_of_ne hx with hneg | hpos
        · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
          push_cast
          ring
        · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
          push_cast
          ring
    have hIτ : Complex.exp (Complex.I * (τ * Real.log |x|))
        = ((|x| : ℝ) : ℂ) ^ (Complex.I * τ) := exp_I_mul_log' habs0
    have hnorm : ((‖x‖ : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) := by
      norm_cast
    calc (↑x ^ a.val * Complex.exp (-(↑Real.pi * (x:ℂ) ^ 2)))
          * ((if ε then ((Real.sign x : ℝ) : ℂ) else 1)
              * Complex.exp (Complex.I * (τ * Real.log |↑(Units.mk0 x hx)|)))
          * ((‖x‖ : ℂ) ^ (s - 1))
        = (↑x ^ a.val * (if ε then ((Real.sign x : ℝ) : ℂ) else 1))
          * Complex.exp (Complex.I * (τ * Real.log |x|))
          * ((|x| : ℝ) : ℂ) ^ (s - 1)
          * Complex.exp (-(↑Real.pi * (x:ℂ) ^ 2)) := by
          rw [hnorm]
          simp only [Units.val_mk0]
          ring
      _ = (((|x| : ℝ) : ℂ) ^ (a.val : ℕ)) * (((|x| : ℝ) : ℂ) ^ (Complex.I * τ))
          * (((|x| : ℝ) : ℂ) ^ (s - 1)) * (Real.exp (-(Real.pi * |x| ^ 2)) : ℂ) := by
          rw [hpow, hIτ, hexp]
      _ = ((|x| : ℝ) : ℂ) ^ (z - 1) * (Real.exp (-(Real.pi * |x| ^ 2)) : ℂ) := by
          rw [← Complex.cpow_natCast ((|x| : ℝ) : ℂ) a.val]
          rw [← Complex.cpow_add _ _ habsC, ← Complex.cpow_add _ _ habsC]
          congr 2
          rw [hav, hzdef]
          ring
  have h0ae : ∀ᵐ (x : ℝ) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hcongr : realZeta volume (realTestFun a) χ s
      = ∫ x : ℝ, (fun t : ℝ => ((t : ℂ) ^ (z - 1)) * (Real.exp (-(Real.pi * t ^ 2)) : ℂ)) |x| := by
    simp only [realZeta]
    refine integral_congr_ae (h0ae.mono fun x hx => ?_)
    exact hpt x hx
  rw [hadef] at hcongr
  rw [hcongr, integral_comp_abs_cx'
    (f := fun t : ℝ => ((t : ℂ) ^ (z - 1)) * (Real.exp (-(Real.pi * t ^ 2)) : ℂ))]
  have hmel : (∫ x in Ioi (0:ℝ),
        (fun t : ℝ => ((t : ℂ) ^ (z - 1)) * (Real.exp (-(Real.pi * t ^ 2)) : ℂ)) x)
      = mellin (fun t : ℝ => (Real.exp (-(Real.pi * t ^ 2)) : ℂ)) z := by
    simp only [mellin, smul_eq_mul]
  rw [hmel, mellin_gaussian' hs]
  rw [Complex.Gammaℝ_def, neg_div]
  ring

end M4aD3Glue

end FoldGamma2REval

section FoldGamma2CEval

open Real Set MeasureTheory MeasureTheory.Measure
open LanglandsTunnell LanglandsTunnell.TateLocal LanglandsTunnell.ArchPlace
open scoped ENNReal

namespace M4aD3Glue

private theorem exp_I_mul_log₂ {τ t : ℝ} (ht : 0 < t) :
    Complex.exp (Complex.I * (τ * Real.log t)) = (t : ℂ) ^ (Complex.I * τ) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne')]
  rw [← Complex.ofReal_log ht.le]
  ring_nf

private theorem mellin_gaussian₂ {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t : ℝ => (Real.exp (-(2 * Real.pi * t ^ 2)) : ℂ)) z
      = (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (-(z / 2)) * Complex.Gamma (z / 2) := by
  have h1 : (fun t : ℝ => (Real.exp (-(2 * Real.pi * t ^ 2)) : ℂ))
      = fun t : ℝ => (fun u : ℝ => (Real.exp (-(2 * Real.pi * u)) : ℂ)) (t ^ (2 : ℝ)) := by
    funext t
    have hp : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast t 2]
      norm_num
    rw [hp]
  have h2 := mellin_comp_rpow (fun u : ℝ => (Real.exp (-(2 * Real.pi * u)) : ℂ)) z (2 : ℝ)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h3 := mellin_comp_mul_left (fun u : ℝ => (Real.exp (-u) : ℂ)) (z / 2) h2pi
  have h4 : (fun u : ℝ => (Real.exp (-(2 * Real.pi * u)) : ℂ))
      = fun u : ℝ => (fun v : ℝ => (Real.exp (-v) : ℂ)) (2 * Real.pi * u) := by
    funext u; rfl
  have h5 : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (z / 2) = Complex.Gamma (z / 2) := by
    have h6 : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (z / 2)
        = Complex.GammaIntegral (z / 2) := by
      rw [Complex.GammaIntegral_eq_mellin]
    rw [h6, ← Complex.Gamma_eq_integral (by simpa using hz)]
  have hcast : z / ((2 : ℝ) : ℂ) = z / 2 := by norm_num
  rw [h1, h2, hcast, h4, h3, h5]
  rw [Complex.real_smul, smul_eq_mul]
  have habs : |(2 : ℝ)|⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [habs]
  push_cast
  ring

private theorem conj_pow_mul_pow_mul_phase_zpow {k : ℤ} {z : ℂ} (hz : z ≠ 0) :
    (starRingEnd ℂ z) ^ k.toNat * z ^ (-k).toNat * ((z / ((‖z‖ : ℝ) : ℂ)) ^ k)
      = ((‖z‖ : ℝ) : ℂ) ^ k.natAbs := by
  have hr0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hrC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
    have e1 : ((n : ℤ)).toNat = n := by omega
    have e2 : (-(n : ℤ)).toNat = 0 := by omega
    have e3 : ((n : ℤ)).natAbs = n := by omega
    rw [e1, e2, e3, pow_zero, mul_one, zpow_natCast, ← mul_pow]
    congr 1
    rw [← mul_div_assoc, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj']
    rw [pow_two, mul_div_assoc, div_self hrC, mul_one]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    have e1 : ((-((n : ℤ) + 1))).toNat = 0 := by omega
    have e2 : ((-(-((n : ℤ) + 1)))).toNat = n + 1 := by omega
    have e3 : ((-((n : ℤ) + 1))).natAbs = n + 1 := by omega
    have e4 : (-((n : ℤ) + 1)) = -(((n + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [e1, e2, e3, pow_zero, one_mul, e4, _root_.zpow_neg, zpow_natCast]
    rw [← inv_pow, inv_div, ← mul_pow]
    congr 1
    rw [← mul_div_assoc, mul_comm z ((‖z‖ : ℝ) : ℂ), mul_div_assoc, div_self hz, mul_one]

private theorem complexZeta_classified_eval (k : ℤ) (τ : ℝ) (χ : ℂˣ →* ℂˣ)
    (hχ : ∀ z : ℂˣ, ((χ z : ℂˣ) : ℂ)
      = (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k)
        * Complex.exp (Complex.I * (τ * Real.log ‖(z : ℂ)‖)))
    (s : ℂ) (hs : 0 < (s + (Complex.I * τ + (k.natAbs : ℂ)) / 2).re) :
    complexZeta ((2 : ℝ≥0∞) • volume) (complexTestFun k) χ s
      = (Real.pi : ℂ) * Complex.Gammaℂ (s + (Complex.I * τ + (k.natAbs : ℂ)) / 2) := by
  set ζ : ℂ := s + (Complex.I * τ + (k.natAbs : ℂ)) / 2 with hζ
  set w : ℂ := 2 * ζ with hw
  have hhalf : w / 2 = ζ := by rw [hw]; ring
  have hw_re : 0 < w.re := by
    rw [hw]
    have h2re : (2 * ζ).re = 2 * ζ.re := by
      simp [Complex.mul_re]
    rw [h2re]
    linarith [hs]
  have hpt : ∀ z : ℂ, z ≠ 0 →
      complexTestFun k z * charExt χ z * ((‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2))
        = (((‖z‖ : ℝ) : ℂ) ^ (w - 2)) * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ) := by
    intro z hz
    have hr0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    have hrC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * ((‖z‖ : ℝ) : ℂ) ^ 2))
        = (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    have hIτ : Complex.exp (Complex.I * ((τ : ℝ) * Real.log ‖z‖))
        = ((‖z‖ : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) := exp_I_mul_log₂ hr0
    have hphase := conj_pow_mul_pow_mul_phase_zpow (k := k) hz
    rw [charExt_of_ne_zero χ hz, hχ (Units.mk0 z hz)]
    simp only [complexTestFun, Units.val_mk0]
    calc (starRingEnd ℂ z) ^ k.toNat * z ^ (-k).toNat
          * Complex.exp (-(2 * (Real.pi : ℂ) * ((‖z‖ : ℝ) : ℂ) ^ 2))
          * (((z / ((‖z‖ : ℝ) : ℂ)) ^ k)
              * Complex.exp (Complex.I * ((τ : ℝ) * Real.log ‖z‖)))
          * ((‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2))
        = ((starRingEnd ℂ z) ^ k.toNat * z ^ (-k).toNat * ((z / ((‖z‖ : ℝ) : ℂ)) ^ k))
          * Complex.exp (Complex.I * ((τ : ℝ) * Real.log ‖z‖))
          * ((‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2))
          * Complex.exp (-(2 * (Real.pi : ℂ) * ((‖z‖ : ℝ) : ℂ) ^ 2)) := by
          ring
      _ = (((‖z‖ : ℝ) : ℂ) ^ k.natAbs) * (((‖z‖ : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)))
          * (((‖z‖ : ℝ) : ℂ) ^ ((2 : ℂ) * s - 2))
          * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ) := by
          rw [hphase, hIτ, hexp]
      _ = (((‖z‖ : ℝ) : ℂ) ^ (w - 2)) * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ) := by
          rw [← Complex.cpow_natCast (((‖z‖ : ℝ) : ℂ)) k.natAbs]
          rw [← Complex.cpow_add _ _ hrC, ← Complex.cpow_add _ _ hrC]
          have hexps : (k.natAbs : ℂ) + Complex.I * (τ : ℂ) + ((2 : ℂ) * s - 2) = w - 2 := by
            rw [hw, hζ]
            ring
          rw [hexps]
  have h0ae : ∀ᵐ (z : ℂ) ∂volume, z ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  simp only [complexZeta]
  rw [integral_smul_measure]
  simp only [ENNReal.toReal_ofNat]
  have hcongr : (∫ z : ℂ, complexTestFun k z * charExt χ z * ((‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2)))
      = ∫ z : ℂ, (((‖z‖ : ℝ) : ℂ) ^ (w - 2)) * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ) := by
    refine integral_congr_ae (h0ae.mono fun z hz => ?_)
    exact hpt z hz
  rw [hcongr]
  have hpolar : (∫ z : ℂ, (((‖z‖ : ℝ) : ℂ) ^ (w - 2)) * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ))
      = ((2 * Real.pi : ℝ) : ℂ)
        * mellin (fun t : ℝ => (Real.exp (-(2 * Real.pi * t ^ 2)) : ℂ)) w := by
    calc ∫ z : ℂ, (((‖z‖ : ℝ) : ℂ) ^ (w - 2)) * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℂ)
        = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
            (p.1 : ℂ) * (((|p.1| : ℝ) : ℂ) ^ (w - 2)
              * (Real.exp (-(2 * Real.pi * |p.1| ^ 2)) : ℂ)) := by
          rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
          simp_rw [Complex.norm_polarCoord_symm, Complex.real_smul]
      _ = (∫ r in Ioi (0 : ℝ), (r : ℂ) * (((|r| : ℝ) : ℂ) ^ (w - 2)
            * (Real.exp (-(2 * Real.pi * |r| ^ 2)) : ℂ)))
            * ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℂ) := by
          rw [← setIntegral_prod_mul, volume_eq_prod]
          simp_rw [mul_one]
      _ = (∫ r in Ioi (0 : ℝ), (r : ℂ) * (((|r| : ℝ) : ℂ) ^ (w - 2)
            * (Real.exp (-(2 * Real.pi * |r| ^ 2)) : ℂ)))
            * ((2 * Real.pi : ℝ) : ℂ) := by
          congr 1
          simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
            volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
            sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
      _ = ((2 * Real.pi : ℝ) : ℂ)
            * mellin (fun t : ℝ => (Real.exp (-(2 * Real.pi * t ^ 2)) : ℂ)) w := by
          rw [mul_comm]
          congr 1
          simp only [mellin, smul_eq_mul]
          refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
          rw [Set.mem_Ioi] at hr
          have hrne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
          rw [abs_of_pos hr]
          have h1 : ((r : ℝ) : ℂ) ^ (w - 1) = (r : ℂ) * ((r : ℝ) : ℂ) ^ (w - 2) := by
            rw [show w - 1 = 1 + (w - 2) by ring, Complex.cpow_add _ _ hrne, Complex.cpow_one]
          rw [h1]
          ring
  rw [hpolar, mellin_gaussian₂ hw_re, hhalf, Complex.Gammaℂ_def]
  rw [Complex.real_smul]
  push_cast
  ring

end M4aD3Glue

end FoldGamma2CEval

section FoldGamma2aLegs

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open LanglandsTunnell.TateLocal
open scoped NNReal ENNReal

noncomputable section

namespace M4aD3Glue

section Transport

variable {K L : Type*} [Field K] [Field L]
  [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K] [MeasurableSpace K]
  [TopologicalSpace L] [IsTopologicalRing L] [LocallyCompactSpace L] [MeasurableSpace L]

private theorem mulMeasure_map' (e : L ≃ᵐ K) (h0 : e 0 = 0)
    (hmod : ∀ y : L, modulus (e y) = modulus y) (μ : Measure L) :
    mulMeasure (Measure.map e μ) = Measure.map e (mulMeasure μ) := by
  have hpre : (e : L → K) ⁻¹' {0}ᶜ = ({0}ᶜ : Set L) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h hx
      exact h (hx ▸ h0)
    · intro h he
      exact h (e.injective (he.trans h0.symm))
  unfold mulMeasure
  rw [MeasurableEquiv.restrict_map, hpre]
  set ν : Measure L := μ.restrict {0}ᶜ with hν
  ext A hA
  calc ((Measure.map e ν).withDensity fun x => ((modulus x : ℝ≥0∞))⁻¹) A
      = ∫⁻ x in A, ((modulus x : ℝ≥0∞))⁻¹ ∂(Measure.map e ν) := withDensity_apply _ hA
    _ = ∫⁻ x, ((modulus x : ℝ≥0∞))⁻¹ ∂(Measure.map e (ν.restrict ((e : L → K) ⁻¹' A))) := by
        rw [MeasurableEquiv.restrict_map]
    _ = ∫⁻ y, ((modulus (e y) : ℝ≥0∞))⁻¹ ∂(ν.restrict ((e : L → K) ⁻¹' A)) := by
        rw [lintegral_map_equiv]
    _ = ∫⁻ y, ((modulus y : ℝ≥0∞))⁻¹ ∂(ν.restrict ((e : L → K) ⁻¹' A)) := by
        refine lintegral_congr fun y => ?_
        rw [hmod]
    _ = (ν.withDensity fun y => ((modulus y : ℝ≥0∞))⁻¹) ((e : L → K) ⁻¹' A) :=
        (withDensity_apply _ (hA.preimage e.measurable)).symm
    _ = (Measure.map e (ν.withDensity fun y => ((modulus y : ℝ≥0∞))⁻¹)) A :=
        (MeasurableEquiv.map_apply e A).symm

private theorem localZeta_map' (e : L ≃ᵐ K) (h0 : e 0 = 0)
    (hmod : ∀ y : L, modulus (e y) = modulus y)
    (μ : Measure L) (f : K → ℂ) (χK : Kˣ →* ℂˣ) (χL : Lˣ →* ℂˣ)
    (hχ : ∀ y : L, charExt χK (e y) = charExt χL y) (s : ℂ) :
    localZeta (Measure.map e μ) f χK s = localZeta μ (fun y => f (e y)) χL s := by
  unfold localZeta
  rw [mulMeasure_map' e h0 hmod, integral_map_equiv]
  congr 1
  funext y
  rw [hχ y, hmod y]

end Transport

variable {F : Type} [Field F] [NumberField F]
variable {w : InfinitePlace F} [MeasurableSpace w.Completion] [BorelSpace w.Completion]

private def realPlaceMeasurableEquiv (hv : w.IsReal) : ℝ ≃ᵐ w.Completion :=
  Homeomorph.toMeasurableEquiv
    { toEquiv := (ringEquivRealOfIsReal hv).symm.toEquiv
      continuous_toFun := by
        have h : Isometry (isometryEquivRealOfIsReal hv).symm :=
          (isometryEquivRealOfIsReal hv).symm.isometry
        exact h.continuous
      continuous_invFun := (isometry_extensionEmbeddingOfIsReal hv).continuous }

omit [NumberField F] in
@[scoped simp] private theorem realPlaceMeasurableEquiv_apply (hv : w.IsReal) (y : ℝ) :
    realPlaceMeasurableEquiv hv y = (ringEquivRealOfIsReal hv).symm y := rfl

omit [NumberField F] in
private theorem realPlace_h0 (hv : w.IsReal) : realPlaceMeasurableEquiv hv 0 = 0 := by
  rw [realPlaceMeasurableEquiv_apply]
  exact map_zero _

omit [NumberField F] [MeasurableSpace w.Completion] [BorelSpace w.Completion] in
private theorem realPlace_ne_zero (hv : w.IsReal) {y : ℝ} (hy : y ≠ 0) :
    (ringEquivRealOfIsReal hv).symm y ≠ 0 := fun h =>
  hy (by simpa using congrArg (ringEquivRealOfIsReal hv) h)

omit [NumberField F] in
private theorem realPlace_hmod (hv : w.IsReal) (y : ℝ) :
    modulus (realPlaceMeasurableEquiv hv y) = modulus y := by
  rw [realPlaceMeasurableEquiv_apply]
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, modulus_zero, modulus_zero]
  · have hy' := realPlace_ne_zero hv hy
    rw [modulus_of_ne_zero hy', modulus_of_ne_zero hy]
    rw [NumberField.TateGlobal.ArchMulHaarCompletion.distribHaarChar_completion_of_isReal w hv, pow_one]
    rw [NumberField.TateGlobal.ArchMulHaarReal.distribHaarChar_real]
    have hn := NumberField.TateGlobal.ArchMulHaarCompletion.nnnorm_ringEquivReal hv
      ((ringEquivRealOfIsReal hv).symm y)
    simp only [RingEquiv.apply_symm_apply] at hn
    simp only [Units.val_mk0]
    exact hn.symm

omit [NumberField F] in
private theorem realPlace_hχ (hv : w.IsReal) (χK : (w.Completion)ˣ →* ℂˣ) (y : ℝ) :
    charExt χK (realPlaceMeasurableEquiv hv y)
      = charExt (χK.comp (Units.map
          ((ringEquivRealOfIsReal hv).symm : ℝ →+* w.Completion).toMonoidHom)) y := by
  rw [realPlaceMeasurableEquiv_apply]
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, charExt_zero, charExt_zero]
  · have hy' := realPlace_ne_zero hv hy
    rw [charExt_of_ne_zero _ hy', charExt_of_ne_zero _ hy]
    have harg : Units.mk0 ((ringEquivRealOfIsReal hv).symm y) hy'
        = Units.map ((ringEquivRealOfIsReal hv).symm : ℝ →+* w.Completion).toMonoidHom
            (Units.mk0 y hy) := by
      ext
      simp
    rw [harg]
    rfl

omit [NumberField F] in
private theorem localZeta_realPlace (hv : w.IsReal) (μ : Measure ℝ) (f : w.Completion → ℂ)
    (χK : (w.Completion)ˣ →* ℂˣ) (s : ℂ) :
    localZeta (Measure.map (realPlaceMeasurableEquiv hv) μ) f χK s
      = localZeta μ (fun y => f (realPlaceMeasurableEquiv hv y))
          (χK.comp (Units.map
            ((ringEquivRealOfIsReal hv).symm : ℝ →+* w.Completion).toMonoidHom)) s :=
  localZeta_map' (realPlaceMeasurableEquiv hv) (realPlace_h0 hv) (realPlace_hmod hv) μ f χK _
    (realPlace_hχ hv χK) s

private def complexPlaceMeasurableEquiv (hv : w.IsComplex) : ℂ ≃ᵐ w.Completion :=
  Homeomorph.toMeasurableEquiv
    { toEquiv := (ringEquivComplexOfIsComplex hv).symm.toEquiv
      continuous_toFun := by
        have h : Isometry (isometryEquivComplexOfIsComplex hv).symm :=
          (isometryEquivComplexOfIsComplex hv).symm.isometry
        exact h.continuous
      continuous_invFun := (isometry_extensionEmbedding w).continuous }

omit [NumberField F] in
@[scoped simp] private theorem complexPlaceMeasurableEquiv_apply (hv : w.IsComplex) (y : ℂ) :
    complexPlaceMeasurableEquiv hv y = (ringEquivComplexOfIsComplex hv).symm y := rfl

omit [NumberField F] in
private theorem complexPlace_h0 (hv : w.IsComplex) : complexPlaceMeasurableEquiv hv 0 = 0 := by
  rw [complexPlaceMeasurableEquiv_apply]
  exact map_zero _

omit [NumberField F] [MeasurableSpace w.Completion] [BorelSpace w.Completion] in
private theorem complexPlace_ne_zero (hv : w.IsComplex) {y : ℂ} (hy : y ≠ 0) :
    (ringEquivComplexOfIsComplex hv).symm y ≠ 0 := fun h =>
  hy (by simpa using congrArg (ringEquivComplexOfIsComplex hv) h)

omit [NumberField F] in
private theorem complexPlace_hmod (hv : w.IsComplex) (y : ℂ) :
    modulus (complexPlaceMeasurableEquiv hv y) = modulus y := by
  rw [complexPlaceMeasurableEquiv_apply]
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, modulus_zero, modulus_zero]
  · have hy' := complexPlace_ne_zero hv hy
    rw [modulus_of_ne_zero hy', modulus_of_ne_zero hy]
    rw [NumberField.TateGlobal.ArchMulHaarCompletion.distribHaarChar_completion_of_isComplex w hv]
    rw [NumberField.TateGlobal.ArchMulHaarComplex.distribHaarChar_complex]
    have hn := NumberField.TateGlobal.ArchMulHaarCompletion.nnnorm_ringEquivComplex hv
      ((ringEquivComplexOfIsComplex hv).symm y)
    simp only [RingEquiv.apply_symm_apply] at hn
    simp only [Units.val_mk0]
    rw [hn]

omit [NumberField F] in
private theorem complexPlace_hχ (hv : w.IsComplex) (χK : (w.Completion)ˣ →* ℂˣ) (y : ℂ) :
    charExt χK (complexPlaceMeasurableEquiv hv y)
      = charExt (χK.comp (Units.map
          ((ringEquivComplexOfIsComplex hv).symm : ℂ →+* w.Completion).toMonoidHom)) y := by
  rw [complexPlaceMeasurableEquiv_apply]
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, charExt_zero, charExt_zero]
  · have hy' := complexPlace_ne_zero hv hy
    rw [charExt_of_ne_zero _ hy', charExt_of_ne_zero _ hy]
    have harg : Units.mk0 ((ringEquivComplexOfIsComplex hv).symm y) hy'
        = Units.map ((ringEquivComplexOfIsComplex hv).symm : ℂ →+* w.Completion).toMonoidHom
            (Units.mk0 y hy) := by
      ext
      simp
    rw [harg]
    rfl

omit [NumberField F] in
private theorem localZeta_complexPlace (hv : w.IsComplex) (μ : Measure ℂ) (f : w.Completion → ℂ)
    (χK : (w.Completion)ˣ →* ℂˣ) (s : ℂ) :
    localZeta (Measure.map (complexPlaceMeasurableEquiv hv) μ) f χK s
      = localZeta μ (fun y => f (complexPlaceMeasurableEquiv hv y))
          (χK.comp (Units.map
            ((ringEquivComplexOfIsComplex hv).symm : ℂ →+* w.Completion).toMonoidHom)) s :=
  localZeta_map' (complexPlaceMeasurableEquiv hv) (complexPlace_h0 hv) (complexPlace_hmod hv) μ f
    χK _ (complexPlace_hχ hv χK) s

end M4aD3Glue
end

end FoldGamma2aLegs

/-! ## The pin's private tail (pin `:4993`–`:6347`)

The pin's `FoldAlphaKappa`, `FoldBeta`, `FoldDelta`, `FoldW1Witness` and `FoldSpine` sections: the
`zpow`-orbit separation behind the character classification and the unramifiedness off a cofinite set
(`sq_dist_ge`, `escape_radial`, `eq_one_of_forall_zpow_dist_lt`, `unramified_cofinite_of_continuous`),
the constancy of the local zeta of an indicator (`exists_localZeta_indicator_const`), the peeling of the
infinite product over a subtype (`tprod_subtype_peel`), the witness's three component facts and its
factorisability (`w1_mu`, `w1_nu`, `w1_psi`, `isFactorizable_d3Witness`), the pulled characters and their
Euler terms (`norm_eulerTerm`, `summable_norm_eulerTerm`, `tprod_conv`), the assembly
(`exists_meromorphicOn_eq_partialEulerProduct_core`), the pin's own worked instantiation
(`d3_solution_preview`) and the public `solution`. Every declaration but `solution` is `private`, at the
pin's name, in the pin's namespace nesting (`M4aD3Glue`, `TateGlobal.IdeleCharGlue`); they are what the
headline's proof consumes.

## Port deltas (this range)

* **The wrapper is dropped, as in D1's range**: the pin's `P2MW.S_…` namespace is not carried, so the
  pin's `namespace TateGlobal / namespace IdeleCharGlue` block (pin `:688`) is written
  `namespace NumberField.TateGlobal.IdeleCharGlue` — the port's home for the same declarations. The public
  `solution` (pin `:6348`) sits at the pin's wrapper root; with the wrapper dropped it is
  `NumberField.TateGlobal.solution`, the wrapper-drop convention the port's other `TateGlobal` modules use
  (`TateGlobal.zetaIntegral_meromorphic_continuation_fe`).
* **Four prelude names change spelling** (`D-substitutions.tsv` and D1's handover note):
  `M4aLocalCFT.FujisakiC3.continuous_archUnitHom` → `NumberField.TateGlobal.FujisakiC3.…` (pin `:835`,
  `:841`); `M4aLocalCFT.ValuationOrd.ord` → `IsDiscreteValuationRing.ord`, and its `ord_eq_zero_iff` →
  `IsDiscreteValuationRing.ord_eq_zero_iff` (pin `:1310`, `:1312` — the pin's `ValuationOrd` block is the
  port's `RingTheory/DiscreteValuationRing/Order.lean`); `LocalZetaUnramified.modulus_coe_units_adicCompletion`
  → `NumberField.TateGlobal.WeylPrelude.modulus_coe_units_adicCompletion` (pin `:1305`, a different block of
  the port); `WeilDomain.locallyCompactSpace_normOneIdeles` → `M4aLocalCFT.WeilDomain.…` (pin `:5594`).
  Each is a call-site rename; no statement changed.
* **The two `private scoped instance`s** of pin `:599`, `:601` (`LocallyCompactSpace ℝ≥0ˣ`,
  `LocallyCompactSpace (AdeleRing (𝓞 F) F)ˣ`) are transcribed as the pin has them — `private` and `scoped`
  in `M4aD3Glue`. `ZetaIntegralPrelude` carries its own `scoped` copies in a namespace this module does not
  open, so the two never meet.
* **Library spellings**, as in D1's range: `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` (pin `:5306`, `:5322`,
  `:5328`, `:5360`, `:5366`, `:5388`, `:5394`, `:5406`, `:5424`, `:5450`, `:5452`, `:5458`) and `zpow_neg` →
  `_root_.zpow_neg` (pin `:5396`, `:5430`, `:5440`; the module `open Matrix` makes the bare name ambiguous).
  `if_pos`/`if_neg` do not occur in this range.
* Nothing was re-scoped and no statement was changed; the headline's `sorry` is filled with
  `d3_solution_preview`, which is the pin's own term (`solution`, pin `:6358`).
-/

section FoldAlphaKappa

open MeasureTheory NumberField IsDedekindDomain Topology
open scoped ENNReal NNReal

namespace M4aD3Glue

private lemma sq_dist_ge {w : ℂ} (hw : ‖w‖ = 1) (hlt : ‖w - 1‖ < 1) :
    Real.sqrt 3 * ‖w - 1‖ ≤ ‖w ^ 2 - 1‖ := by
  have hfact : w ^ 2 - 1 = (w + 1) * (w - 1) := by ring
  have hpar := parallelogram_law_with_norm ℝ w 1
  have h3 : Real.sqrt 3 ≤ ‖w + 1‖ := by
    have h3' : 3 ≤ ‖w + 1‖ * ‖w + 1‖ := by
      have hn1 : ‖(1 : ℂ)‖ = 1 := norm_one
      nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
    have : Real.sqrt 3 ≤ Real.sqrt (‖w + 1‖ * ‖w + 1‖) := Real.sqrt_le_sqrt h3'
    rwa [Real.sqrt_mul_self (norm_nonneg _)] at this
  rw [hfact, norm_mul]
  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

private lemma escape_radial {z : ℂˣ} (hgt : 1 < ‖(z : ℂ)‖) :
    ∃ n : ℤ, 1 ≤ ‖((z ^ n : ℂˣ) : ℂ) - 1‖ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hgt
  refine ⟨(n : ℤ), ?_⟩
  have hz : ((z ^ (n : ℤ) : ℂˣ) : ℂ) = (z : ℂ) ^ n := by
    rw [zpow_natCast]; exact Units.val_pow_eq_pow_val z n
  have h1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ ^ n - 1 := by
    have : (2 : ℝ) < ‖(z : ℂ)‖ ^ n := hn
    linarith
  calc (1 : ℝ) ≤ ‖(z : ℂ)‖ ^ n - 1 := h1
    _ = ‖(z : ℂ) ^ n‖ - ‖(1 : ℂ)‖ := by rw [norm_pow, norm_one]
    _ ≤ ‖(z : ℂ) ^ n - 1‖ := norm_sub_norm_le _ _
    _ = ‖((z ^ (n : ℤ) : ℂˣ) : ℂ) - 1‖ := by rw [hz]

private theorem eq_one_of_forall_zpow_dist_lt {z : ℂˣ}
    (h : ∀ n : ℤ, ‖((z ^ n : ℂˣ) : ℂ) - 1‖ < 1) : z = 1 := by
  rcases lt_trichotomy ‖(z : ℂ)‖ 1 with hlt | heq | hgt
  · have h0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    have hgt' : 1 < ‖((z⁻¹ : ℂˣ) : ℂ)‖ := by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact (one_lt_inv₀ h0).mpr hlt
    obtain ⟨n, hn⟩ := escape_radial hgt'
    have hcast : ((z⁻¹ ^ n : ℂˣ) : ℂ) = ((z ^ (-n) : ℂˣ) : ℂ) := by
      rw [_root_.inv_zpow, ← _root_.zpow_neg]
    rw [hcast] at hn
    exact absurd (h (-n)) (not_lt.mpr hn)
  · by_contra hne
    have hd : 0 < ‖(z : ℂ) - 1‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun hh => hne (Units.ext (by simpa using hh))
    have hnpow : ∀ m : ℕ, ‖(z : ℂ) ^ m‖ = 1 := fun m => by rw [norm_pow, heq, one_pow]
    have hlt1 : ∀ m : ℕ, ‖(z : ℂ) ^ m - 1‖ < 1 := by
      intro m
      have hm := h ((m : ℕ) : ℤ)
      rwa [zpow_natCast, Units.val_pow_eq_pow_val] at hm
    have key : ∀ k : ℕ, Real.sqrt 3 ^ k * ‖(z : ℂ) - 1‖ ≤ ‖(z : ℂ) ^ (2 ^ k) - 1‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have step := sq_dist_ge (w := (z : ℂ) ^ (2 ^ k)) (hnpow _) (hlt1 _)
          have hsq : ((z : ℂ) ^ (2 ^ k)) ^ 2 = (z : ℂ) ^ (2 ^ (k + 1)) := by
            rw [← pow_mul, pow_succ]
          calc Real.sqrt 3 ^ (k + 1) * ‖(z : ℂ) - 1‖
              = Real.sqrt 3 * (Real.sqrt 3 ^ k * ‖(z : ℂ) - 1‖) := by ring
            _ ≤ Real.sqrt 3 * ‖(z : ℂ) ^ (2 ^ k) - 1‖ :=
                mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg 3)
            _ ≤ ‖((z : ℂ) ^ (2 ^ k)) ^ 2 - 1‖ := step
            _ = ‖(z : ℂ) ^ (2 ^ (k + 1)) - 1‖ := by rw [hsq]
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖(z : ℂ) - 1‖) hsqrt3
    have h1 : 1 < Real.sqrt 3 ^ k * ‖(z : ℂ) - 1‖ := by
      rw [div_lt_iff₀ hd] at hk
      linarith
    have h2 := hlt1 (2 ^ k)
    have := key k
    linarith
  · obtain ⟨n, hn⟩ := escape_radial hgt
    exact absurd (h n) (not_lt.mpr hn)

private theorem unramified_cofinite_of_continuous (F : Type) [Field F] [NumberField F]
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ NumberField.TateGlobal.IsUnramifiedCharAt χ v}.Finite := by
  classical
  set V : Set ℂˣ := {u : ℂˣ | ‖(u : ℂ) - 1‖ < 1} with hVdef
  have hball : IsOpen {w : ℂ | ‖w - 1‖ < 1} := by
    have hbeq : {w : ℂ | ‖w - 1‖ < 1} = Metric.ball (1 : ℂ) 1 := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [hbeq]; exact Metric.isOpen_ball
  have hVopen : IsOpen V := hball.preimage Units.continuous_val
  have h1V : (1 : ℂˣ) ∈ V := by simp [hVdef]
  have hW : (⇑χ) ⁻¹' V ∈ 𝓝 (1 : (AdeleRing (𝓞 F) F)ˣ) := by
    have := hχc.continuousAt (x := (1 : (AdeleRing (𝓞 F) F)ˣ))
    exact this.preimage_mem_nhds (by rw [map_one]; exact hVopen.mem_nhds h1V)
  rw [(Units.isEmbedding_embedProduct).isInducing.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨O, hO, hOsub⟩ := hW
  have hembed1 : Units.embedProduct (AdeleRing (𝓞 F) F) 1
      = ((1 : AdeleRing (𝓞 F) F), MulOpposite.op (1 : AdeleRing (𝓞 F) F)) := by
    simp [Units.embedProduct]
  rw [hembed1, mem_nhds_prod_iff] at hO
  obtain ⟨P, hP, Q', hQ', hPQ⟩ := hO
  have hQ : MulOpposite.op ⁻¹' Q' ∈ 𝓝 (1 : AdeleRing (𝓞 F) F) := by
    have hcont : Continuous (MulOpposite.op (α := AdeleRing (𝓞 F) F)) :=
      MulOpposite.opHomeomorph.continuous
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hQ')
  set Q : Set (AdeleRing (𝓞 F) F) := MulOpposite.op ⁻¹' Q' with hQdef
  have hPp : P ∈ 𝓝 (((1 : InfiniteAdeleRing F), (1 : FiniteAdeleRing (𝓞 F) F)) :
      InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) := hP
  have hQp : Q ∈ 𝓝 (((1 : InfiniteAdeleRing F), (1 : FiniteAdeleRing (𝓞 F) F)) :
      InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) := hQ
  obtain ⟨Pi, hPi, Pf, hPf, hPsub⟩ := mem_nhds_prod_iff.mp hPp
  obtain ⟨Qi, hQi, Qf, hQf, hQsub⟩ := mem_nhds_prod_iff.mp hQp
  have hOopen : ∀ v : HeightOneSpectrum (𝓞 F),
      IsOpen ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) := fun v =>
    Valued.isOpen_integer _
  have h1sm : (1 : FiniteAdeleRing (𝓞 F) F)
      = RestrictedProduct.structureMap _ _ Filter.cofinite
          (1 : Π v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) := rfl
  rw [h1sm] at hPf hQf
  have hmapP : (RestrictedProduct.structureMap _ _ Filter.cofinite) ⁻¹' Pf
      ∈ 𝓝 (1 : Π v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    Filter.mem_map.mp ((Filter.ext_iff.mp
      (RestrictedProduct.nhds_eq_map_structureMap hOopen
        (1 : Π v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F)) Pf).mp hPf)
  have hmapQ : (RestrictedProduct.structureMap _ _ Filter.cofinite) ⁻¹' Qf
      ∈ 𝓝 (1 : Π v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    Filter.mem_map.mp ((Filter.ext_iff.mp
      (RestrictedProduct.nhds_eq_map_structureMap hOopen
        (1 : Π v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F)) Qf).mp hQf)
  rw [nhds_pi, Filter.mem_pi] at hmapP hmapQ
  obtain ⟨IP, hIPfin, tP, htP, hIPsub⟩ := hmapP
  obtain ⟨IQ, hIQfin, tQ, htQ, hIQsub⟩ := hmapQ
  refine Set.Finite.subset (Set.Finite.union hIPfin hIQfin) ?_
  intro v hv
  by_contra hvT
  apply hv
  intro t htval htinv
  apply eq_one_of_forall_zpow_dist_lt
  intro n
  rw [← map_zpow (NumberField.TateGlobal.localChar χ v) t n]
  have hzpow_mem : ∀ a : (v.adicCompletion F)ˣ,
      ((a : v.adicCompletion F) ∈ v.adicCompletionIntegers F) →
      (((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F) →
      ∀ k : ℤ, ((a ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F)
        ∈ v.adicCompletionIntegers F := by
    intro a ha hai k
    rcases k with m | m
    · simpa [zpow_natCast, Units.val_pow_eq_pow_val] using pow_mem ha m
    · simpa [_root_.zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using pow_mem hai (m + 1)
  have hval' : ((t ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F)
      ∈ v.adicCompletionIntegers F := hzpow_mem t htval htinv n
  have hinv' : (((t ^ n)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
      ∈ v.adicCompletionIntegers F := by
    rw [← _root_.inv_zpow]
    exact hzpow_mem t⁻¹ htinv (by simpa using htval) n
  set s : (v.adicCompletion F)ˣ := t ^ n with hsdef
  set u : (AdeleRing (𝓞 F) F)ˣ :=
    Units.map (NumberField.AdelicLevel.finIncl (𝓞 F) F)
      (NumberField.AdelicLevel.localUnit (𝓞 F) F v s) with hudef
  set yP : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F :=
    Function.update (1 : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F) v
      ⟨(s : v.adicCompletion F), hval'⟩ with hyP
  set yQ : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F :=
    Function.update (1 : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F) v
      ⟨((s⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), hinv'⟩ with hyQ
  have hvIP : v ∉ IP := fun hmem => hvT (Set.mem_union_left _ hmem)
  have hvIQ : v ∉ IQ := fun hmem => hvT (Set.mem_union_right _ hmem)
  have hcoordP : ((u : AdeleRing (𝓞 F) F).2 : FiniteAdeleRing (𝓞 F) F)
      = RestrictedProduct.structureMap _ _ Filter.cofinite yP := by
    ext w
    show (Function.update (1 : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletion F) v
        (s : v.adicCompletion F) w).toCompletion = ((yP w : w.adicCompletion F)).toCompletion
    by_cases hw : w = v
    · subst hw; simp [hyP]
    · simp [hyP, Function.update_of_ne hw]
  have hcoordQ : ((u⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F).2
      = RestrictedProduct.structureMap _ _ Filter.cofinite yQ := by
    have hmapinv : (u⁻¹ : (AdeleRing (𝓞 F) F)ˣ)
        = Units.map (NumberField.AdelicLevel.finIncl (𝓞 F) F)
            (NumberField.AdelicLevel.localUnit (𝓞 F) F v s⁻¹) := by
      rw [hudef, ← map_inv, ← map_inv]
    rw [hmapinv]
    ext w
    show (Function.update (1 : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletion F) v
        ((s⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) w).toCompletion
      = ((yQ w : w.adicCompletion F)).toCompletion
    by_cases hw : w = v
    · subst hw; simp [hyQ]
    · simp [hyQ, Function.update_of_ne hw]
  have hboxP : yP ∈ IP.pi tP := by
    intro w hw
    have hwv : w ≠ v := fun hh => hvIP (hh ▸ hw)
    have h1w : (1 : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F) w ∈ tP w :=
      mem_of_mem_nhds (htP w)
    simpa [hyP, Function.update_of_ne hwv] using h1w
  have hboxQ : yQ ∈ IQ.pi tQ := by
    intro w hw
    have hwv : w ≠ v := fun hh => hvIQ (hh ▸ hw)
    have h1w : (1 : Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F) w ∈ tQ w :=
      mem_of_mem_nhds (htQ w)
    simpa [hyQ, Function.update_of_ne hwv] using h1w
  have hmemP : (u : AdeleRing (𝓞 F) F) ∈ P := by
    apply hPsub
    refine ⟨mem_of_mem_nhds hPi, ?_⟩
    have : (u : AdeleRing (𝓞 F) F).2 ∈ Pf := by
      rw [hcoordP]
      exact hIPsub hboxP
    exact this
  have hmemQ : ((u⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) ∈ Q := by
    apply hQsub
    refine ⟨mem_of_mem_nhds hQi, ?_⟩
    rw [hcoordQ]
    exact hIQsub hboxQ
  have huW : u ∈ (⇑χ) ⁻¹' V := by
    apply hOsub
    show Units.embedProduct _ u ∈ O
    apply hPQ
    refine Set.mem_prod.mpr ⟨hmemP, ?_⟩
    exact hmemQ
  have hloc : NumberField.TateGlobal.localChar χ v s = χ u := by
    simp [NumberField.TateGlobal.localChar, MonoidHom.comp_apply, hudef]
  show ‖((NumberField.TateGlobal.localChar χ v s : ℂˣ) : ℂ) - 1‖ < 1
  rw [hloc]
  exact huW

end M4aD3Glue

end FoldAlphaKappa

section FoldBeta

open MeasureTheory NumberField AutomorphicForm IsDedekindDomain Topology
open scoped ENNReal NNReal

namespace M4aD3Glue

section Beta

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma continuous_localChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ) :
    Continuous (NumberField.TateGlobal.localChar χ v) := by
  letI : DecidableEq (HeightOneSpectrum (𝓞 F)) := Classical.decEq _
  have hj : Continuous (fun x : v.adicCompletion F =>
      (RestrictedProduct.inclusion
        (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
        (fun w => w.adicCompletionIntegers F)
        (Filter.le_principal_iff.mpr
          ((Set.finite_singleton v).compl_mem_cofinite))
        (⟨Function.update 1 v x, by
            rw [Filter.eventually_principal]
            intro w hw
            have hwv : w ≠ v := by simpa [Set.mem_compl_iff] using hw
            rw [Function.update_of_ne hwv]
            exact one_mem _⟩ :
          RestrictedProduct (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
            (fun w => w.adicCompletionIntegers F)
            (Filter.principal ({v} : Set (HeightOneSpectrum (𝓞 F)))ᶜ)) :
        FiniteAdeleRing (𝓞 F) F)) := by
    exact Continuous.comp
      ((RestrictedProduct.isOpenEmbedding_inclusion_principal
        (fun w => Valued.isOpen_integer _) _).continuous)
      ((RestrictedProduct.isEmbedding_coe_of_principal.continuous_iff).mpr
        ((continuous_update v).comp (continuous_const.prodMk continuous_id)))
  have hlU : Continuous (NumberField.AdelicLevel.localUnit (𝓞 F) F v) := by
    rw [Units.continuous_iff]
    constructor
    · exact hj.comp Units.continuous_val
    · exact hj.comp Units.continuous_coe_inv
  have hfI : Continuous (NumberField.AdelicLevel.finIncl (𝓞 F) F) := by
    show Continuous (fun x : FiniteAdeleRing (𝓞 F) F => ((1 : NumberField.InfiniteAdeleRing F), x))
    exact continuous_const.prodMk continuous_id
  have hmap : Continuous (Units.map (NumberField.AdelicLevel.finIncl (𝓞 F) F)) := hfI.units_map _
  show Continuous (⇑χ ∘ ⇑(Units.map (NumberField.AdelicLevel.finIncl (𝓞 F) F)) ∘
    ⇑(NumberField.AdelicLevel.localUnit (𝓞 F) F v))
  exact hχc.comp (hmap.comp hlU)

private theorem exists_localZeta_indicator_const
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ)
    (hmod : ∀ u : (v.adicCompletion F)ˣ,
      (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F →
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F →
      LanglandsTunnell.TateLocal.modulus ((u : v.adicCompletion F)) = 1)
    (hcomp : IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    ∃ B : Set (v.adicCompletion F), IsClopen B ∧ IsCompact B ∧
      ∃ C : ℂ, C ≠ 0 ∧ ∀ s : ℂ,
        LanglandsTunnell.TateLocal.localZeta μ (B.indicator 1)
          (NumberField.TateGlobal.localChar χ v) s = C := by
  classical
  have hcont := continuous_localChar F v χ hχc
  set χloc := NumberField.TateGlobal.localChar χ v with hχldef
  set V : Set ℂˣ := {u : ℂˣ | ‖(u : ℂ) - 1‖ < 1} with hVdef
  have hball : IsOpen {w : ℂ | ‖w - 1‖ < 1} := by
    have hbeq : {w : ℂ | ‖w - 1‖ < 1} = Metric.ball (1 : ℂ) 1 := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [hbeq]; exact Metric.isOpen_ball
  have hVopen : IsOpen V := hball.preimage Units.continuous_val
  have h1V : (1 : ℂˣ) ∈ V := by simp [hVdef]
  have hW : (⇑χloc) ⁻¹' V ∈ 𝓝 (1 : (v.adicCompletion F)ˣ) := by
    have := hcont.continuousAt (x := (1 : (v.adicCompletion F)ˣ))
    exact this.preimage_mem_nhds (by rw [map_one]; exact hVopen.mem_nhds h1V)
  rw [(Units.isEmbedding_embedProduct).isInducing.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨O, hO, hOsub⟩ := hW
  have hembed1 : Units.embedProduct (v.adicCompletion F) 1
      = ((1 : v.adicCompletion F), MulOpposite.op (1 : v.adicCompletion F)) := by
    simp [Units.embedProduct]
  rw [hembed1, mem_nhds_prod_iff] at hO
  obtain ⟨P, hP, Q', hQ', hPQ⟩ := hO
  have hQn : MulOpposite.op ⁻¹' Q' ∈ 𝓝 (1 : v.adicCompletion F) := by
    have hcop : Continuous (MulOpposite.op (α := v.adicCompletion F)) :=
      MulOpposite.opHomeomorph.continuous
    exact hcop.continuousAt.preimage_mem_nhds (by simpa using hQ')
  obtain ⟨γP, hγP⟩ := Valued.mem_nhds.mp hP
  obtain ⟨γQ, hγQ⟩ := Valued.mem_nhds.mp hQn
  set γ₀ := min (min γP.val γQ.val) 1 with hγdef
  have hγ₀pos : 0 < γ₀ :=
    lt_min (lt_min (Units.zero_lt γP) (Units.zero_lt γQ)) zero_lt_one
  set B : Set (v.adicCompletion F) := {y | Valued.v.restrict (y - 1) < γ₀} with hBdef
  have hγ₀P : γ₀ ≤ ↑γP := (min_le_left _ _).trans (min_le_left _ _)
  have hγ₀Q : γ₀ ≤ ↑γQ := (min_le_left _ _).trans (min_le_right _ _)
  have hγ₀1 : γ₀ ≤ 1 := min_le_right _ _
  have h1B : (1 : v.adicCompletion F) ∈ B := by
    simp only [hBdef, Set.mem_ofPred_eq, sub_self, map_zero]
    exact hγ₀pos
  have hvone : ∀ {a : v.adicCompletion F}, a ∈ B → Valued.v.restrict a = 1 := by
    intro a ha
    have hlt : Valued.v.restrict (a - 1) < 1 := lt_of_lt_of_le ha hγ₀1
    have hrw : a = 1 + (a - 1) := by ring
    rw [hrw]
    exact Valuation.map_one_add_of_lt _ hlt
  have hvone' : ∀ {a : v.adicCompletion F}, a ∈ B → Valued.v a = 1 := by
    intro a ha
    exact (Valuation.restrict_eq_one_iff _).mp (hvone ha)
  have hne0 : ∀ {a : v.adicCompletion F}, a ∈ B → a ≠ 0 := by
    intro a ha h0
    have := hvone ha
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hBmul : ∀ {a b : v.adicCompletion F}, a ∈ B → b ∈ B → a * b ∈ B := by
    intro a b ha hb
    have key : a * b - 1 = a * (b - 1) + (a - 1) := by ring
    simp only [hBdef, Set.mem_ofPred_eq] at ha hb ⊢
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ha)
    rw [map_mul, hvone (show a ∈ B from ha), one_mul]
    exact hb
  have hBinv : ∀ {a : v.adicCompletion F}, a ∈ B → a⁻¹ ∈ B := by
    intro a ha
    have ha0 := hne0 ha
    have key : a⁻¹ - 1 = -(a⁻¹ * (a - 1)) := by
      field_simp
      ring
    simp only [hBdef, Set.mem_ofPred_eq] at ha ⊢
    rw [key, Valuation.map_neg, map_mul, map_inv₀,
      hvone (show a ∈ B from ha), inv_one, one_mul]
    exact ha
  have hBopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro y₀ hy₀
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 γ₀ (ne_of_gt hγ₀pos), fun y hy => ?_⟩
    simp only [Units.val_mk0] at hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [hBdef, Set.mem_ofPred_eq] at hy₀ ⊢
    have key : y - 1 = (y - y₀) + (y₀ - 1) := by ring
    rw [key]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hy hy₀)
  have hBclosed : IsClosed B := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y₀ hy₀
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 γ₀ (ne_of_gt hγ₀pos), fun y hy => ?_⟩
    simp only [Units.val_mk0] at hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [hBdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy₀ ⊢
    have hneq : Valued.v.restrict (y₀ - 1) ≠ Valued.v.restrict (y - y₀) :=
      ne_of_gt (lt_of_lt_of_le hy hy₀)
    have key : y - 1 = (y₀ - 1) + (y - y₀) := by ring
    rw [key, Valuation.map_add_of_distinct_val _ hneq]
    exact le_max_of_le_left hy₀
  have hBsubO : B ⊆ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    intro a ha
    rw [SetLike.mem_coe, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    rw [hvone' (show a ∈ B from ha)]
  have hBcompact : IsCompact B := hcomp.of_isClosed_subset hBclosed hBsubO
  have hzpow : ∀ (y : v.adicCompletion F) (hy : y ∈ B) (hy0 : y ≠ 0) (n : ℤ),
      ((Units.mk0 y hy0 ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ B := by
    intro y hy hy0 n
    have hpow : ∀ k : ℕ, ((Units.mk0 y hy0 ^ (k : ℤ) : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) ∈ B := by
      intro k
      induction k with
      | zero => simpa using h1B
      | succ k ih =>
        have hstep : ((Units.mk0 y hy0 ^ ((k + 1 : ℕ) : ℤ) : (v.adicCompletion F)ˣ) :
            v.adicCompletion F)
            = ((Units.mk0 y hy0 ^ (k : ℤ) : (v.adicCompletion F)ˣ) :
              v.adicCompletion F) * y := by
          push_cast
          rw [zpow_add_one₀ (Units.ne_zero _)]
          simp
        rw [hstep]
        exact hBmul ih hy
    cases n with
    | ofNat k => exact hpow k
    | negSucc k =>
      have hinv : ((Units.mk0 y hy0 ^ (Int.negSucc k) : (v.adicCompletion F)ˣ) :
          v.adicCompletion F)
          = (((Units.mk0 y hy0 ^ ((k + 1 : ℕ) : ℤ) : (v.adicCompletion F)ˣ) :
            v.adicCompletion F))⁻¹ := by
        rw [Int.negSucc_eq, _root_.zpow_neg]
        push_cast
        simp
      rw [hinv]
      exact hBinv (hpow (k + 1))
  have htriv : ∀ (y : v.adicCompletion F) (hy : y ∈ B) (hy0 : y ≠ 0),
      χloc (Units.mk0 y hy0) = 1 := by
    intro y hy hy0
    refine eq_one_of_forall_zpow_dist_lt (z := χloc (Units.mk0 y hy0)) ?_
    intro n
    rw [← map_zpow]
    have hun : (Units.mk0 y hy0 ^ n) ∈ (⇑χloc) ⁻¹' V := by
      apply hOsub
      apply hPQ
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · apply hγP
        simp only [Set.mem_ofPred_eq]
        exact lt_of_lt_of_le (hzpow y hy hy0 n) hγ₀P
      · show MulOpposite.op (((Units.mk0 y hy0 ^ n)⁻¹ : (v.adicCompletion F)ˣ) :
          v.adicCompletion F) ∈ Q'
        have hmem : (((Units.mk0 y hy0 ^ n)⁻¹ : (v.adicCompletion F)ˣ) :
            v.adicCompletion F) ∈ MulOpposite.op ⁻¹' Q' := by
          apply hγQ
          simp only [Set.mem_ofPred_eq]
          rw [← _root_.zpow_neg]
          exact lt_of_lt_of_le (hzpow y hy hy0 (-n)) hγ₀Q
        exact hmem
    simpa [hVdef] using hun
  refine ⟨B, ⟨hBclosed, hBopen⟩, hBcompact, (((μ B).toReal : ℝ) : ℂ), ?_, ?_⟩
  · have hpos : 0 < μ B := hBopen.measure_pos μ ⟨1, h1B⟩
    have hfin : μ B < ⊤ := hBcompact.measure_lt_top
    exact_mod_cast ne_of_gt (ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hfin))
  · intro s
    unfold LanglandsTunnell.TateLocal.localZeta
    have hBmeas : MeasurableSet B := hBopen.measurableSet
    have hptw : ∀ x : v.adicCompletion F,
        B.indicator 1 x * LanglandsTunnell.TateLocal.charExt χloc x
          * ((LanglandsTunnell.TateLocal.modulus x : ℝ) : ℂ) ^ s
        = B.indicator (fun _ => (1 : ℂ)) x := by
      intro x
      by_cases hx : x ∈ B
      · have hx0 := hne0 hx
        have hvx := hvone' (show x ∈ B from hx)
        have hmem1 : ((Units.mk0 x hx0 : (v.adicCompletion F)ˣ) : v.adicCompletion F)
            ∈ v.adicCompletionIntegers F := by
          rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
          simp [hvx]
        have hmem2 : (((Units.mk0 x hx0)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
            ∈ v.adicCompletionIntegers F := by
          rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
          simp [map_inv₀, hvx]
        have hmodx := hmod (Units.mk0 x hx0) hmem1 hmem2
        simp only [Units.val_mk0] at hmodx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          LanglandsTunnell.TateLocal.charExt_of_ne_zero χloc hx0, htriv x hx hx0, hmodx]
        norm_num
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hptw)]
    rw [MeasureTheory.integral_indicator hBmeas, MeasureTheory.setIntegral_const]
    have hB0 : B ⊆ ({0}ᶜ : Set (v.adicCompletion F)) := fun a ha => hne0 ha
    have hν : LanglandsTunnell.TateLocal.mulMeasure μ B = μ B := by
      unfold LanglandsTunnell.TateLocal.mulMeasure
      rw [MeasureTheory.withDensity_apply _ hBmeas]
      have hcongr : ∀ x ∈ B,
          ((LanglandsTunnell.TateLocal.modulus x : ℝ≥0∞))⁻¹ = 1 := by
        intro x hx
        have hx0 := hne0 hx
        have hvx := hvone' (show x ∈ B from hx)
        have hmem1 : ((Units.mk0 x hx0 : (v.adicCompletion F)ˣ) : v.adicCompletion F)
            ∈ v.adicCompletionIntegers F := by
          rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
          simp [hvx]
        have hmem2 : (((Units.mk0 x hx0)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
            ∈ v.adicCompletionIntegers F := by
          rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
          simp [map_inv₀, hvx]
        have hmodx := hmod (Units.mk0 x hx0) hmem1 hmem2
        simp only [Units.val_mk0] at hmodx
        rw [hmodx]
        simp
      rw [MeasureTheory.setLIntegral_congr_fun hBmeas
        (fun x hx => hcongr x hx)]
      rw [MeasureTheory.setLIntegral_one, MeasureTheory.Measure.restrict_apply hBmeas]
      rw [Set.inter_eq_self_of_subset_left hB0]
    have hνr : (LanglandsTunnell.TateLocal.mulMeasure μ).real B = (μ B).toReal := by
      unfold MeasureTheory.Measure.real
      rw [hν]
    rw [hνr]
    simp [Complex.real_smul]

end Beta

end M4aD3Glue

end FoldBeta

section FoldDelta

namespace M4aD3Glue

section Delta
variable {ι : Type*}

private theorem mulIndicator_one_add (U : Set ι) (a : ι → ℂ) :
    Set.mulIndicator U (fun i => 1 + a i) = fun i => 1 + Set.indicator U a i := by
  funext i
  by_cases h : i ∈ U
  · simp [Set.mulIndicator_of_mem h, Set.indicator_of_mem h]
  · simp [Set.mulIndicator_of_notMem h, Set.indicator_of_notMem h]

private theorem summable_norm_indicator {a : ι → ℂ} (hsum : Summable fun i => ‖a i‖) (U : Set ι) :
    Summable fun i => ‖Set.indicator U a i‖ := by
  have h1 : (fun i => ‖Set.indicator U a i‖) = Set.indicator U fun i => ‖a i‖ := by
    funext i
    by_cases h : i ∈ U
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rw [h1]
  exact hsum.indicator U

private theorem tprod_subtype_peel (a : ι → ℂ) (hsum : Summable fun i => ‖a i‖)
    (S T : Set ι) (hST : S ⊆ T) (hfin : (T \ S).Finite) :
    ∏' i : {i // i ∉ S}, (1 + a i)
      = (∏ i ∈ hfin.toFinset, (1 + a i)) * ∏' i : {i // i ∉ T}, (1 + a i) := by
  have hsplit : Set.mulIndicator {i | i ∉ S} (fun i => 1 + a i)
      = fun i => Set.mulIndicator (T \ S) (fun i => 1 + a i) i
          * Set.mulIndicator {i | i ∉ T} (fun i => 1 + a i) i := by
    funext i
    by_cases hiT : i ∈ T
    · by_cases hiS : i ∈ S
      · have h1 : i ∉ {i | i ∉ S} := by simp [hiS]
        have h2 : i ∉ T \ S := by simp [hiS]
        have h3 : i ∉ {i | i ∉ T} := by simp [hiT]
        simp [Set.mulIndicator_of_notMem, h1, h2, h3]
      · have h1 : i ∈ {i | i ∉ S} := by simp [hiS]
        have h2 : i ∈ T \ S := ⟨hiT, hiS⟩
        have h3 : i ∉ {i | i ∉ T} := by simp [hiT]
        simp [Set.mulIndicator_of_mem, Set.mulIndicator_of_notMem, h1, h2, h3]
    · have hiS : i ∉ S := fun h => hiT (hST h)
      have h1 : i ∈ {i | i ∉ S} := by simp [hiS]
      have h2 : i ∉ T \ S := by simp [hiT]
      have h3 : i ∈ {i | i ∉ T} := by simp [hiT]
      simp [Set.mulIndicator_of_mem, Set.mulIndicator_of_notMem, h1, h2, h3]
  have hm1 : Multipliable (Set.mulIndicator (T \ S) fun i => 1 + a i) := by
    rw [mulIndicator_one_add]
    exact multipliable_one_add_of_summable (summable_norm_indicator hsum _)
  have hm2 : Multipliable (Set.mulIndicator {i | i ∉ T} fun i => 1 + a i) := by
    rw [mulIndicator_one_add]
    exact multipliable_one_add_of_summable (summable_norm_indicator hsum _)
  have h0 : (∏' i : {i // i ∉ S}, (1 + a i))
      = ∏' i : ι, Set.mulIndicator {i | i ∉ S} (fun i => 1 + a i) i :=
    tprod_subtype {i | i ∉ S} fun i => 1 + a i
  rw [h0]
  simp only [hsplit]
  rw [hm1.tprod_mul hm2]
  congr 1
  · have h1 : ∀ b ∉ hfin.toFinset, Set.mulIndicator (T \ S) (fun i => 1 + a i) b = 1 := by
      intro b hb
      exact Set.mulIndicator_of_notMem (fun hmem => hb (hfin.mem_toFinset.mpr hmem)) _
    rw [tprod_eq_prod h1]
    exact Finset.prod_congr rfl fun i hi =>
      Set.mulIndicator_of_mem (hfin.mem_toFinset.mp hi) _
  · exact (tprod_subtype {i | i ∉ T} fun i => 1 + a i).symm

end Delta

end M4aD3Glue

end FoldDelta

section FoldW1Witness

open MeasureTheory NumberField IsDedekindDomain AutomorphicForm
open NumberField.AdelicFourier NumberField.StandardAddChar
open MeasureTheory.Measure
open scoped NNReal

namespace M4aD3Glue

section Instances
variable (F : Type) [Field F] [NumberField F]

private scoped instance : LocallyCompactSpace ℝ≥0ˣ := inferInstance

private scoped instance : LocallyCompactSpace (AdeleRing (𝓞 F) F)ˣ := by
  haveI := M4aLocalCFT.WeilDomain.locallyCompactSpace_normOneIdeles F
  exact (M4aLocalCFT.FujisakiC3.idelesSplit F).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance

end Instances

section Witnesses
variable (F : Type) [Field F] [NumberField F]

private theorem w1_mu :
    letI : MeasurableSpace (AdeleRing (𝓞 F) F) := borel _
    haveI : BorelSpace (AdeleRing (𝓞 F) F) := ⟨rfl⟩
    ∃ μ : Measure (AdeleRing (𝓞 F) F), μ.IsAddHaarMeasure ∧ μ (AdelicBox.adelicBox F) = 1 := by
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := borel _
  haveI : BorelSpace (AdeleRing (𝓞 F) F) := ⟨rfl⟩
  obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts (AdeleRing (𝓞 F) F)) := inferInstance
  set μ₀ : Measure (AdeleRing (𝓞 F) F) := addHaarMeasure K₀
  have htop : μ₀ (AdelicBox.adelicBox F) < ⊤ := AdelicBox.measure_adelicBox_lt_top F μ₀
  have hpos : 0 < μ₀ (AdelicBox.adelicBox F) := AdelicBox.measure_adelicBox_pos F μ₀
  refine ⟨(μ₀ (AdelicBox.adelicBox F))⁻¹ • μ₀, ?_, ?_⟩
  · exact Measure.IsAddHaarMeasure.smul (μ := μ₀)
      (cpos := ENNReal.inv_ne_zero.mpr htop.ne) (ctop := ENNReal.inv_ne_top.mpr hpos.ne')
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' htop.ne]

private theorem w1_nu :
    letI : MeasurableSpace (AdeleRing (𝓞 F) F)ˣ := borel _
    haveI : BorelSpace (AdeleRing (𝓞 F) F)ˣ := ⟨rfl⟩
    ∃ ν : Measure (AdeleRing (𝓞 F) F)ˣ, ν.IsHaarMeasure := by
  letI : MeasurableSpace (AdeleRing (𝓞 F) F)ˣ := borel _
  haveI : BorelSpace (AdeleRing (𝓞 F) F)ˣ := ⟨rfl⟩
  obtain ⟨K₁⟩ : Nonempty (TopologicalSpace.PositiveCompacts (AdeleRing (𝓞 F) F)ˣ) := inferInstance
  exact ⟨Measure.haarMeasure K₁, inferInstance⟩

private theorem w1_psi :
    ∃ ψ : AddChar (AdeleRing (𝓞 F) F) ℂ, IsGlobalAddChar F ψ ∧
      ∀ x : InfiniteAdeleRing F,
        ψ (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ) := by
  have hstd := NumberField.StandardAddChar.isGlobalAddChar_stdAddChar F
  obtain ⟨a, ha0, hatr⟩ :=
    NumberField.AdelicFourier.exists_ne_zero_apply_eq_fourierChar_trace_of_isGlobalAddChar F hstd
  refine ⟨(stdAddChar F).compAddMonoidHom
    (AddMonoidHom.mulLeft (algebraMap F (AdeleRing (𝓞 F) F) a)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α
    show stdAddChar F (algebraMap F (AdeleRing (𝓞 F) F) a
      * algebraMap F (AdeleRing (𝓞 F) F) α) = 1
    rw [← map_mul]
    exact hstd.principalInvariant (a * α)
  · exact hstd.continuous.comp (continuous_const_mul _)
  · intro h1
    apply hstd.nontrivial
    ext y
    have h2 : stdAddChar F (algebraMap F (AdeleRing (𝓞 F) F) a
        * (algebraMap F (AdeleRing (𝓞 F) F) a⁻¹ * y)) = 1 := by
      have h3 := DFunLike.congr_fun h1 (algebraMap F (AdeleRing (𝓞 F) F) a⁻¹ * y)
      rwa [AddChar.one_apply] at h3
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul] at h2
    simpa using h2
  · intro x
    have h1 : (stdAddChar F).compAddMonoidHom
        (AddMonoidHom.mulLeft (algebraMap F (AdeleRing (𝓞 F) F) a)) (x, 0)
        = stdAddChar F (algebraMap F (InfiniteAdeleRing F) a * x, 0) :=
      congrArg (stdAddChar F) (Prod.ext rfl (mul_zero _))
    exact h1.trans (hatr x)

end Witnesses

end M4aD3Glue

end FoldW1Witness

section FoldSpine

open MeasureTheory NumberField AutomorphicForm IsDedekindDomain NumberField.AdelicBox
open NumberField.TateGlobal NumberField.AdelicFourier
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open LanglandsTunnell.TateLocal LanglandsTunnell.ArchPlace
open M4aD3Glue
open Classical
open scoped NNReal ENNReal

noncomputable section

namespace NumberField.TateGlobal.IdeleCharGlue

variable {F : Type} [Field F] [NumberField F]

private local instance (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
private local instance (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
private local instance (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
private local instance (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
private local instance : MeasurableSpace (AdeleRing (𝓞 F) F) := borel _
private local instance : BorelSpace (AdeleRing (𝓞 F) F) := ⟨rfl⟩
private local instance : MeasurableSpace (AdeleRing (𝓞 F) F)ˣ := borel _
private local instance : BorelSpace (AdeleRing (𝓞 F) F)ˣ := ⟨rfl⟩

private noncomputable abbrev archRealEquiv {w : InfinitePlace F} (hv : w.IsReal) : ℝ ≃ᵐ w.Completion :=
  M4aD3Glue.realPlaceMeasurableEquiv hv

private noncomputable abbrev archCxEquiv {w : InfinitePlace F} (hv : w.IsComplex) : ℂ ≃ᵐ w.Completion :=
  M4aD3Glue.complexPlaceMeasurableEquiv hv

private def archMeas (w : InfinitePlace F) : Measure w.Completion :=
  if hw : w.IsReal then Measure.map (archRealEquiv hw) volume
  else Measure.map (archCxEquiv (not_isReal_iff_isComplex.mp hw)) ((2 : ℝ≥0∞) • volume)

omit [NumberField F] in
private theorem archMeas_real {w : InfinitePlace F} (hw : w.IsReal) :
    archMeas w = Measure.map (archRealEquiv hw) volume := by
  rw [archMeas, dite_eq_left hw]

omit [NumberField F] in
private theorem archMeas_cx {w : InfinitePlace F} (hw : w.IsComplex) :
    archMeas w = Measure.map (archCxEquiv hw) ((2 : ℝ≥0∞) • volume) := by
  have hnr : ¬ w.IsReal := not_isReal_iff_isComplex.mpr hw
  rw [archMeas, dite_eq_right hnr]

private scoped instance (w : InfinitePlace F) : (archMeas w).IsAddHaarMeasure := by
  by_cases hw : w.IsReal
  · rw [archMeas_real hw]
    show (Measure.map ((ringEquivRealOfIsReal hw).symm.toAddEquiv) volume).IsAddHaarMeasure
    exact ((ringEquivRealOfIsReal hw).symm.toAddEquiv).isAddHaarMeasure_map volume
      ((isometryEquivRealOfIsReal hw).symm.isometry.continuous)
      ((isometry_extensionEmbeddingOfIsReal hw).continuous)
  · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    rw [archMeas_cx hwc]
    haveI h2 : ((2 : ℝ≥0∞) • (volume : Measure ℂ)).IsAddHaarMeasure :=
      Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num)
    show (Measure.map ((ringEquivComplexOfIsComplex hwc).symm.toAddEquiv)
      ((2 : ℝ≥0∞) • volume)).IsAddHaarMeasure
    exact ((ringEquivComplexOfIsComplex hwc).symm.toAddEquiv).isAddHaarMeasure_map _
      ((isometryEquivComplexOfIsComplex hwc).symm.isometry.continuous)
      ((isometry_extensionEmbedding w).continuous)

private def archFactor (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) (w : InfinitePlace F) :
    w.Completion → ℂ :=
  if hw : w.IsReal then
    fun z => realTestFun (a ⟨w, hw⟩) (ringEquivRealOfIsReal hw z)
  else
    fun z => complexTestFun (k ⟨w, not_isReal_iff_isComplex.mp hw⟩)
      (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw) z)

omit [NumberField F] in
private theorem archFactor_real (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) {w : InfinitePlace F} (hw : w.IsReal) :
    archFactor a k w = fun z => realTestFun (a ⟨w, hw⟩) (ringEquivRealOfIsReal hw z) := by
  rw [archFactor, dite_eq_left hw]

omit [NumberField F] in
private theorem archFactor_cx (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) {w : InfinitePlace F} (hw : w.IsComplex) :
    archFactor a k w
      = fun z => complexTestFun (k ⟨w, hw⟩) (ringEquivComplexOfIsComplex hw z) := by
  have hnr : ¬ w.IsReal := not_isReal_iff_isComplex.mpr hw
  rw [archFactor, dite_eq_right hnr]

private theorem prod_places_split (f : InfinitePlace F → ℂ) :
    ∏ w, f w
      = (∏ w : {w : InfinitePlace F // w.IsReal}, f w.1)
        * ∏ w : {w : InfinitePlace F // w.IsComplex}, f w.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace F => w.IsReal) f]
  congr 1
  exact Fintype.prod_equiv
    (Equiv.subtypeEquivRight fun w => (not_isReal_iff_isComplex (w := w)))
    (fun w => f w.1) (fun w => f w.1) (fun w => rfl)

private theorem archGauss_coord (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) (x : InfiniteAdeleRing F) :
    archGaussTensor F a k (InfiniteAdeleRing.ringEquiv_mixedSpace F x)
      = ∏ w, archFactor a k w (x w) := by
  rw [archGaussTensor_eq_prod, prod_places_split (fun w => archFactor a k w (x w))]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [archFactor_real a k w.2]
    rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [archFactor_cx a k w.2]
    rfl

private theorem isFactorizable_d3Witness
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (B : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F))
    (a : {w : InfinitePlace F // w.IsReal} → ZMod 2)
    (k : {w : InfinitePlace F // w.IsComplex} → ℤ) :
    IsFactorizableStandardOutside (d3Witness T B a k) T (archFactor a k)
      (fun v => (B v).indicator 1) := by
  intro x
  by_cases hx : x ∈ integralOutside T
  · rw [Set.indicator_of_mem hx]
    show archGaussTensor F a k (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        * finBoxIndicator T B x.2
      = (∏ w, archFactor a k w (x.1 w))
        * ∏ v ∈ T, (B v).indicator 1 ((x.2 : FiniteAdeleRing (𝓞 F) F) v)
    rw [archGauss_coord]
    congr 1
    by_cases hall : ∀ v ∈ T, (x.2 : FiniteAdeleRing (𝓞 F) F) v ∈ B v
    · have hmem : (x.2 : FiniteAdeleRing (𝓞 F) F) ∈ finBox T B :=
        ⟨hall, fun v hv => hx v hv⟩
      rw [finBoxIndicator, Set.indicator_of_mem hmem]
      exact (Finset.prod_eq_one fun v hv => by
        rw [Set.indicator_of_mem (hall v hv)]; rfl).symm
    · push Not at hall
      obtain ⟨v0, hv0T, hv0B⟩ := hall
      have hnmem : (x.2 : FiniteAdeleRing (𝓞 F) F) ∉ finBox T B := fun hmem =>
        hv0B (hmem.1 v0 hv0T)
      rw [finBoxIndicator, Set.indicator_of_notMem hnmem]
      exact (Finset.prod_eq_zero hv0T (by
        rw [Set.indicator_of_notMem hv0B])).symm
  · rw [Set.indicator_of_notMem hx]
    have hnmem : (x.2 : FiniteAdeleRing (𝓞 F) F) ∉ finBox T B := by
      intro hmem
      exact hx fun v hv => hmem.2 v hv
    show archGaussTensor F a k (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        * finBoxIndicator T B x.2 = 0
    rw [finBoxIndicator, Set.indicator_of_notMem hnmem, mul_zero]

private theorem continuous_unitsMap {M N : Type} [Monoid M] [Monoid N]
    [TopologicalSpace M] [TopologicalSpace N] (f : M →* N) (hf : Continuous f) :
    Continuous (Units.map f) :=
  Units.continuous_iff.mpr ⟨hf.comp Units.continuous_val, hf.comp Units.continuous_coe_inv⟩

private def pulledRealChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) {w : InfinitePlace F} (hw : w.IsReal) :
    ℝˣ →* ℂˣ :=
  (archLocalChar χ w).comp (Units.map
    ((ringEquivRealOfIsReal hw).symm : ℝ →+* w.Completion).toMonoidHom)

private def pulledCxChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) {w : InfinitePlace F} (hw : w.IsComplex) :
    ℂˣ →* ℂˣ :=
  (archLocalChar χ w).comp (Units.map
    ((ringEquivComplexOfIsComplex hw).symm : ℂ →+* w.Completion).toMonoidHom)

private theorem continuous_pulledRealChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ)
    {w : InfinitePlace F} (hw : w.IsReal) : Continuous (pulledRealChar χ hw) := by
  refine ((hχc.comp (NumberField.TateGlobal.FujisakiC3.continuous_archUnitHom w)).comp
    (continuous_unitsMap _ ?_))
  exact (isometryEquivRealOfIsReal hw).symm.isometry.continuous

private theorem continuous_pulledCxChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ)
    {w : InfinitePlace F} (hw : w.IsComplex) : Continuous (pulledCxChar χ hw) := by
  refine ((hχc.comp (NumberField.TateGlobal.FujisakiC3.continuous_archUnitHom w)).comp
    (continuous_unitsMap _ ?_))
  exact (isometryEquivComplexOfIsComplex hw).symm.isometry.continuous

private theorem norm_pulledRealChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ)
    (hχu : IsUnitaryChar (𝓞 F) F χ) {w : InfinitePlace F} (hw : w.IsReal) (x : ℝˣ) :
    ‖((pulledRealChar χ hw x : ℂˣ) : ℂ)‖ = 1 :=
  hχu _

private theorem norm_pulledCxChar (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ)
    (hχu : IsUnitaryChar (𝓞 F) F χ) {w : InfinitePlace F} (hw : w.IsComplex) (z : ℂˣ) :
    ‖((pulledCxChar χ hw z : ℂˣ) : ℂ)‖ = 1 :=
  hχu _

private def invGR (r : ℂ) : ℂ → ℂ := fun s =>
  (Real.pi : ℂ) ^ ((s + r) / 2) * (Complex.Gamma ((s + r) / 2))⁻¹

private def invGC (r : ℂ) : ℂ → ℂ := fun s =>
  (Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (s + r) * (Complex.Gamma (s + r))⁻¹)

private theorem pi_cx_ne_zero : (Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast Real.pi_ne_zero

private theorem two_pi_cx_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero pi_cx_ne_zero

private theorem gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m => ?_
  intro h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private theorem differentiable_invGR (r : ℂ) : Differentiable ℂ (invGR r) := by
  refine Differentiable.mul ?_ ?_
  · exact Differentiable.const_cpow ((differentiable_id.add_const r).div_const 2)
      (Or.inl pi_cx_ne_zero)
  · exact Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const r).div_const 2)

private theorem differentiable_invGC (r : ℂ) : Differentiable ℂ (invGC r) := by
  refine Differentiable.const_mul (Differentiable.mul ?_ ?_) _
  · exact Differentiable.const_mul
      (Differentiable.const_cpow (differentiable_id.add_const r) (Or.inl two_pi_cx_ne_zero)) _
  · exact Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const r)

private theorem Gammaℝ_mul_invGR (r s : ℂ) (hre : 0 < (s + r).re) :
    Complex.Gammaℝ (s + r) * invGR r s = 1 := by
  have hΓ : Complex.Gamma ((s + r) / 2) ≠ 0 := by
    refine gamma_ne_zero_of_re_pos ?_
    rw [show (s + r) / 2 = (s + r) * (2⁻¹ : ℂ) by ring, Complex.mul_re]
    have h1 : ((2⁻¹ : ℂ)).re = 2⁻¹ := by norm_num
    have h2 : ((2⁻¹ : ℂ)).im = 0 := by norm_num
    rw [h1, h2, mul_zero, sub_zero]
    positivity
  have hpow : (Real.pi : ℂ) ^ (-(s + r) / 2) * (Real.pi : ℂ) ^ ((s + r) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ pi_cx_ne_zero,
      show -(s + r) / 2 + (s + r) / 2 = 0 by ring, Complex.cpow_zero]
  have hΓc : Complex.Gamma ((s + r) / 2) * (Complex.Gamma ((s + r) / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hΓ
  show (Real.pi : ℂ) ^ (-(s + r) / 2) * Complex.Gamma ((s + r) / 2)
      * ((Real.pi : ℂ) ^ ((s + r) / 2) * (Complex.Gamma ((s + r) / 2))⁻¹) = 1
  calc (Real.pi : ℂ) ^ (-(s + r) / 2) * Complex.Gamma ((s + r) / 2)
        * ((Real.pi : ℂ) ^ ((s + r) / 2) * (Complex.Gamma ((s + r) / 2))⁻¹)
      = ((Real.pi : ℂ) ^ (-(s + r) / 2) * (Real.pi : ℂ) ^ ((s + r) / 2))
        * (Complex.Gamma ((s + r) / 2) * (Complex.Gamma ((s + r) / 2))⁻¹) := by ring
    _ = 1 := by rw [hpow, hΓc, one_mul]

private theorem piGammaℂ_mul_invGC (r s : ℂ) (hre : 0 < (s + r).re) :
    ((Real.pi : ℂ) * Complex.Gammaℂ (s + r)) * invGC r s = 1 := by
  have hΓ : Complex.Gamma (s + r) ≠ 0 := gamma_ne_zero_of_re_pos hre
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(s + r)) * (2 * (Real.pi : ℂ)) ^ (s + r) = 1 := by
    rw [← Complex.cpow_add _ _ two_pi_cx_ne_zero,
      show -(s + r) + (s + r) = 0 by ring, Complex.cpow_zero]
  have hΓc : Complex.Gamma (s + r) * (Complex.Gamma (s + r))⁻¹ = 1 :=
    mul_inv_cancel₀ hΓ
  show ((Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-(s + r)) * Complex.Gamma (s + r)))
      * ((Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (s + r)
        * (Complex.Gamma (s + r))⁻¹)) = 1
  calc ((Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-(s + r)) * Complex.Gamma (s + r)))
        * ((Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (s + r)
          * (Complex.Gamma (s + r))⁻¹))
      = ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) * ((2 : ℂ) * (2 : ℂ)⁻¹)
        * ((2 * (Real.pi : ℂ)) ^ (-(s + r)) * (2 * (Real.pi : ℂ)) ^ (s + r))
        * (Complex.Gamma (s + r) * (Complex.Gamma (s + r))⁻¹) := by ring
    _ = 1 := by
        rw [mul_inv_cancel₀ pi_cx_ne_zero, mul_inv_cancel₀ h2ne, hpow, hΓc]
        norm_num

private theorem differentiable_finset_prod {ι : Type} (t : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ t, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun s => ∏ i ∈ t, g i s) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have h1 : (fun s => ∏ i ∈ insert a t, g i s)
          = fun s => g a s * ∏ i ∈ t, g i s := by
        funext s
        rw [Finset.prod_insert ha]
      rw [h1]
      exact (hg a (Finset.mem_insert_self a t)).mul
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem norm_eulerTerm (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχu : IsUnitaryChar (𝓞 F) F χ)
    (ϖ : (v : HeightOneSpectrum (𝓞 F)) → (v.adicCompletion F)ˣ)
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    ‖((localChar χ v (ϖ v) : ℂˣ) : ℂ) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖
      = ‖ShellBound.baseFam F s.re v‖ := by
  rw [norm_mul]
  have h1 : ‖((localChar χ v (ϖ v) : ℂˣ) : ℂ)‖ = 1 := by
    rw [localChar_apply]
    exact hχu _
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    lt_trans Nat.zero_lt_one (ShellBound.one_lt_absNorm v)
  rw [h1, one_mul, Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re,
    ShellBound.norm_baseFam]

private theorem summable_norm_eulerTerm (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ)
    (hχu : IsUnitaryChar (𝓞 F) F χ)
    (ϖ : (v : HeightOneSpectrum (𝓞 F)) → (v.adicCompletion F)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : HeightOneSpectrum (𝓞 F) =>
      ‖-(((localChar χ v (ϖ v) : ℂˣ) : ℂ) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))‖ := by
  refine (ShellBound.summable_norm_baseFam hs).congr fun v => ?_
  rw [norm_neg, norm_eulerTerm χ hχu ϖ v s]

omit [NumberField F] in
private theorem tprod_conv (W : Finset (HeightOneSpectrum (𝓞 F)))
    (t : HeightOneSpectrum (𝓞 F) → ℂ) :
    (∏' v : {v // v ∉ W}, (1 - t v.1))
      = ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ (↑W : Set (HeightOneSpectrum (𝓞 F)))},
          (1 + -(t v.1)) :=
  tprod_congr fun _ => sub_eq_add_neg _ _

private theorem exists_meromorphicOn_eq_partialEulerProduct_core
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ϖ : (v : HeightOneSpectrum (𝓞 F)) → (v.adicCompletion F)ˣ)
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion F) = Multiplicative.ofAdd (-1 : ℤ))
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ) (hχu : IsUnitaryChar (𝓞 F) F χ)
    (hχF : IsIdeleClassChar (𝓞 F) F χ)
    (hα : {v : HeightOneSpectrum (𝓞 F) | ¬ IsUnramifiedCharAt χ v}.Finite)
    (hclassR : ∀ (w : InfinitePlace F) (hw : w.IsReal), ∃ (ε : Bool) (τ : ℝ), ∀ x : ℝˣ,
      ((pulledRealChar χ hw x : ℂˣ) : ℂ)
        = (if ε then (Real.sign (x : ℝ) : ℂ) else 1)
          * Complex.exp (Complex.I * (τ * Real.log |(x : ℝ)|)))
    (hclassC : ∀ (w : InfinitePlace F) (hw : w.IsComplex), ∃ (k : ℤ) (τ : ℝ), ∀ z : ℂˣ,
      ((pulledCxChar χ hw z : ℂˣ) : ℂ)
        = (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k)
          * Complex.exp (Complex.I * (τ * Real.log ‖(z : ℂ)‖)))
    (hβ : ∀ (v : HeightOneSpectrum (𝓞 F)) (μ : Measure (v.adicCompletion F)),
      μ.IsAddHaarMeasure →
      ∃ B : Set (v.adicCompletion F), IsClopen B ∧ IsCompact B ∧
        ∃ C : ℂ, C ≠ 0 ∧ ∀ s : ℂ,
          localZeta μ (B.indicator 1) (localChar χ v) s = C)
    (hevalR : ∀ {w : InfinitePlace F} (hw : w.IsReal) (ε : Bool) (τ : ℝ)
      (χw : (w.Completion)ˣ →* ℂˣ),
      (∀ x : ℝˣ,
        ((χw.comp (Units.map
            ((ringEquivRealOfIsReal hw).symm : ℝ →+* w.Completion).toMonoidHom) x : ℂˣ) : ℂ)
          = (if ε then (Real.sign (x : ℝ) : ℂ) else 1)
            * Complex.exp (Complex.I * (τ * Real.log |(x : ℝ)|))) →
      ∀ s : ℂ, 0 < (s + Complex.I * τ + (if ε then 1 else 0)).re →
      localZeta (Measure.map (archRealEquiv hw) volume)
          (fun z => realTestFun (if ε then (1 : ZMod 2) else 0) (ringEquivRealOfIsReal hw z))
          χw s
        = Complex.Gammaℝ (s + Complex.I * τ + (if ε then 1 else 0)))
    (hevalC : ∀ {w : InfinitePlace F} (hw : w.IsComplex) (k : ℤ) (τ : ℝ)
      (χw : (w.Completion)ˣ →* ℂˣ),
      (∀ z : ℂˣ,
        ((χw.comp (Units.map
            ((ringEquivComplexOfIsComplex hw).symm : ℂ →+* w.Completion).toMonoidHom) z : ℂˣ) : ℂ)
          = (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k)
            * Complex.exp (Complex.I * (τ * Real.log ‖(z : ℂ)‖))) →
      ∀ s : ℂ, 0 < (s + (Complex.I * τ + (k.natAbs : ℂ)) / 2).re →
      localZeta (Measure.map (archCxEquiv hw) ((2 : ℝ≥0∞) • volume))
          (fun z => complexTestFun k (ringEquivComplexOfIsComplex hw z))
          χw s
        = (Real.pi : ℂ) * Complex.Gammaℂ (s + (Complex.I * τ + (k.natAbs : ℂ)) / 2))
    (hδpeel : ∀ (a : HeightOneSpectrum (𝓞 F) → ℂ),
      (Summable fun v => ‖a v‖) → ∀ (U W : Set (HeightOneSpectrum (𝓞 F))), U ⊆ W →
      ∀ (hfin : (W \ U).Finite),
      (∏' v : {v // v ∉ U}, (1 + a v))
        = (∏ v ∈ hfin.toFinset, (1 + a v)) * ∏' v : {v // v ∉ W}, (1 + a v))
    (hw1mu : ∃ μAd : Measure (AdeleRing (𝓞 F) F),
      μAd.IsAddHaarMeasure ∧ μAd (adelicBox F) = 1)
    (hw1nu : ∃ ν : Measure (AdeleRing (𝓞 F) F)ˣ, ν.IsHaarMeasure)
    (hw1psi : ∃ ψ : AddChar (AdeleRing (𝓞 F) F) ℂ, IsGlobalAddChar F ψ ∧
      ∀ x : InfiniteAdeleRing F,
        ψ (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ)) :
    ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
      ∀ s : ℂ, 1 < s.re →
        L s = (∏' v : {v // v ∉ S},
          (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
            * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹ := by
  classical
  set T : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ hα.toFinset with hT
  have hST : (↑S : Set (HeightOneSpectrum (𝓞 F))) ⊆ ↑T := by
    intro v hv
    simp only [hT, Finset.coe_union, Set.mem_union]
    exact Or.inl hv
  have hunramT : ∀ v ∉ T, IsUnramifiedCharAt χ v := by
    intro v hvT
    by_contra hram
    refine hvT ?_
    simp only [hT, Finset.mem_union]
    exact Or.inr (hα.mem_toFinset.mpr hram)
  obtain ⟨μAd, hμAdH, hμAdBox⟩ := hw1mu
  obtain ⟨ν, hνH⟩ := hw1nu
  obtain ⟨ψ, hψG, hψinf⟩ := hw1psi
  haveI := hμAdH
  haveI := hνH
  set μf : (v : HeightOneSpectrum (𝓞 F)) → Measure (v.adicCompletion F) := fun v =>
    Measure.addHaarMeasure (Classical.choice
      (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts (v.adicCompletion F))))
    with hμf
  haveI hμfH : ∀ v, (μf v).IsAddHaarMeasure := fun v =>
    Measure.isAddHaarMeasure_addHaarMeasure _
  choose εR τR hclR using hclassR
  choose kC τC hclC using hclassC
  set aM : {w : InfinitePlace F // w.IsReal} → ZMod 2 := fun wR =>
    if εR wR.1 wR.2 then 1 else 0 with haM
  set kM : {w : InfinitePlace F // w.IsComplex} → ℤ := fun wC => kC wC.1 wC.2 with hkM
  choose Bv hBclopen hBcpt Cv hCne hCval using fun v => hβ v (μf v) (hμfH v)
  have hBo : ∀ v ∈ T, IsOpen (Bv v) := fun v _ => (hBclopen v).2
  have hBc : ∀ v ∈ T, IsClosed (Bv v) := fun v _ => (hBclopen v).1
  have hBcp : ∀ v ∈ T, IsCompact (Bv v) := fun v _ => hBcpt v
  have hfact := isFactorizable_d3Witness T Bv aM kM
  have hfSB : d3Witness T Bv aM kM ∈ schwartzBruhat F :=
    d3Witness_mem_schwartzBruhat (NumberField.TateGlobal.G2Proof.unifOf ϖ hϖ) hBo hBc hBcp aM kM
  obtain ⟨c, hc0, hG2⟩ :=
    NumberField.TateGlobal.zetaIntegral_mul_eulerFactors_eq F ν T μf archMeas ϖ hϖ
  obtain ⟨Z, hZmero, hZeq, _hZfe⟩ :=
    NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe F ν μAd hμAdBox
      ψ hψG hψinf hfSB hχc hχu hχF
  set rR : {w : InfinitePlace F // w.IsReal} → ℂ := fun wR =>
    Complex.I * ((τR wR.1 wR.2 : ℝ) : ℂ) + (if εR wR.1 wR.2 then 1 else 0) with hrR
  set rC : {w : InfinitePlace F // w.IsComplex} → ℂ := fun wC =>
    (Complex.I * ((τC wC.1 wC.2 : ℝ) : ℂ) + ((kC wC.1 wC.2).natAbs : ℂ)) / 2 with hrC
  have hrR_re : ∀ wR, 0 ≤ (rR wR).re := by
    intro wR
    show (0:ℝ) ≤ (Complex.I * ((τR wR.1 wR.2 : ℝ) : ℂ)
      + (if εR wR.1 wR.2 then 1 else 0)).re
    rw [Complex.add_re]
    have hIτ : (Complex.I * ((τR wR.1 wR.2 : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hIτ, zero_add]
    by_cases hε : εR wR.1 wR.2 <;> simp [hε]
  have hrC_re : ∀ wC, 0 ≤ (rC wC).re := by
    intro wC
    show (0:ℝ) ≤ ((Complex.I * ((τC wC.1 wC.2 : ℝ) : ℂ)
      + ((kC wC.1 wC.2).natAbs : ℂ)) / 2).re
    have h2 : ((Complex.I * ((τC wC.1 wC.2 : ℝ) : ℂ) + ((kC wC.1 wC.2).natAbs : ℂ)) / 2)
        = (Complex.I * ((τC wC.1 wC.2 : ℝ) : ℂ) + ((kC wC.1 wC.2).natAbs : ℂ)) * (2⁻¹ : ℂ) := by
      ring
    rw [h2, Complex.mul_re]
    have hIτ : (Complex.I * ((τC wC.1 wC.2 : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    have h2inv : ((2⁻¹ : ℂ)).im = 0 := by
      norm_num
    rw [Complex.add_re, hIτ, zero_add, h2inv, mul_zero, sub_zero]
    have hk : (((kC wC.1 wC.2).natAbs : ℂ)).re = ((kC wC.1 wC.2).natAbs : ℝ) := by
      simp
    have h2r : ((2⁻¹ : ℂ)).re = (2⁻¹ : ℝ) := by
      norm_num
    rw [hk, h2r]
    positivity
  have hreR : ∀ (s : ℂ), 1 < s.re → ∀ wR, 0 < (s + rR wR).re := by
    intro s hs wR
    rw [Complex.add_re]
    have := hrR_re wR
    linarith
  have hreC : ∀ (s : ℂ), 1 < s.re → ∀ wC, 0 < (s + rC wC).re := by
    intro s hs wC
    rw [Complex.add_re]
    have := hrC_re wC
    linarith
  have harchR : ∀ (s : ℂ), 1 < s.re → ∀ (wR : {w : InfinitePlace F // w.IsReal}),
      localZeta (archMeas wR.1) (archFactor aM kM wR.1) (archLocalChar χ wR.1) s
        = Complex.Gammaℝ (s + rR wR) := by
    intro s hs wR
    have hre0 : 0 < (s + Complex.I * ((τR wR.1 wR.2 : ℝ) : ℂ)
        + (if εR wR.1 wR.2 then 1 else 0)).re := by
      rw [add_assoc]
      exact hreR s hs wR
    have h := hevalR wR.2 (εR wR.1 wR.2) (τR wR.1 wR.2) (archLocalChar χ wR.1)
      (hclR wR.1 wR.2) s hre0
    rw [add_assoc] at h
    rw [archMeas_real wR.2, archFactor_real aM kM wR.2]
    exact h
  have harchC : ∀ (s : ℂ), 1 < s.re → ∀ (wC : {w : InfinitePlace F // w.IsComplex}),
      localZeta (archMeas wC.1) (archFactor aM kM wC.1) (archLocalChar χ wC.1) s
        = (Real.pi : ℂ) * Complex.Gammaℂ (s + rC wC) := by
    intro s hs wC
    have hre0 : 0 < (s + (Complex.I * ((τC wC.1 wC.2 : ℝ) : ℂ)
        + ((kC wC.1 wC.2).natAbs : ℂ)) / 2).re := hreC s hs wC
    have h := hevalC wC.2 (kC wC.1 wC.2) (τC wC.1 wC.2) (archLocalChar χ wC.1)
      (hclC wC.1 wC.2) s hre0
    rw [archMeas_cx wC.2, archFactor_cx aM kM wC.2]
    exact h
  have harchprod : ∀ (s : ℂ), 1 < s.re →
      (∏ w, localZeta (archMeas w) (archFactor aM kM w) (archLocalChar χ w) s)
        = (∏ wR : {w : InfinitePlace F // w.IsReal}, Complex.Gammaℝ (s + rR wR))
          * ∏ wC : {w : InfinitePlace F // w.IsComplex},
              (Real.pi : ℂ) * Complex.Gammaℂ (s + rC wC) := by
    intro s hs
    rw [prod_places_split
      (fun w => localZeta (archMeas w) (archFactor aM kM w) (archLocalChar χ w) s)]
    congr 1
    · exact Finset.prod_congr rfl fun wR _ => harchR s hs wR
    · exact Finset.prod_congr rfl fun wC _ => harchC s hs wC
  set CT : ℂ := ∏ v ∈ T, Cv v with hCT
  have hCTne : CT ≠ 0 := by
    rw [hCT]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => hCne v
  set Dinv : ℂ → ℂ := fun s =>
    (((c : ℝ) : ℂ) * CT)⁻¹
      * ((∏ wR : {w : InfinitePlace F // w.IsReal}, invGR (rR wR) s)
        * ∏ wC : {w : InfinitePlace F // w.IsComplex}, invGC (rC wC) s) with hDinv
  set TScorr : ℂ → ℂ := fun s =>
    ∏ v ∈ T \ S, (1 - ((localChar χ v (ϖ v) : ℂˣ) : ℂ)
      * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) with hTS
  set L : ℂ → ℂ := fun s => Z s * Dinv s * (TScorr s)⁻¹ with hL
  have hNne : ∀ v : HeightOneSpectrum (𝓞 F), ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 :=
    fun v => Nat.cast_ne_zero.mpr
      (lt_trans Nat.zero_lt_one (ShellBound.one_lt_absNorm v)).ne'
  refine ⟨L, ?_, ?_⟩
  ·
    have hDdiff : Differentiable ℂ Dinv := by
      rw [hDinv]
      refine Differentiable.const_mul (Differentiable.mul ?_ ?_) _
      · exact differentiable_finset_prod _ _ fun wR _ => differentiable_invGR (rR wR)
      · exact differentiable_finset_prod _ _ fun wC _ => differentiable_invGC (rC wC)
    have hTSdiff : Differentiable ℂ TScorr := by
      rw [hTS]
      refine differentiable_finset_prod _ _ fun v _ => ?_
      refine (differentiable_const (1 : ℂ)).sub ?_
      exact Differentiable.const_mul
        (Differentiable.const_cpow differentiable_neg (Or.inl (hNne v))) _
    rw [hL]
    exact (hZmero.mul
        ((hDdiff.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn)).mul
      (((hTSdiff.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn).inv)
  ·
    intro s hs
    have hkey := hG2 (d3Witness T Bv aM kM) (archFactor aM kM)
      (fun v => (Bv v).indicator 1) hfact χ hχc hχu hunramT s hs
    rw [harchprod s hs] at hkey
    have hfinprod : (∏ v ∈ T, localZeta (μf v) ((Bv v).indicator 1) (localChar χ v) s)
        = CT := by
      rw [hCT]
      exact Finset.prod_congr rfl fun v _ => hCval v s
    rw [hfinprod] at hkey
    set PR : ℂ := ∏ wR : {w : InfinitePlace F // w.IsReal},
      Complex.Gammaℝ (s + rR wR) with hPR
    set PC : ℂ := ∏ wC : {w : InfinitePlace F // w.IsComplex},
      (Real.pi : ℂ) * Complex.Gammaℂ (s + rC wC) with hPC
    set PRi : ℂ := ∏ wR : {w : InfinitePlace F // w.IsReal}, invGR (rR wR) s with hPRi
    set PCi : ℂ := ∏ wC : {w : InfinitePlace F // w.IsComplex}, invGC (rC wC) s with hPCi
    have hPRcancel : PR * PRi = 1 := by
      rw [hPR, hPRi, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun wR _ => Gammaℝ_mul_invGR (rR wR) s (hreR s hs wR)
    have hPCcancel : PC * PCi = 1 := by
      rw [hPC, hPCi, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun wC _ => piGammaℂ_mul_invGC (rC wC) s (hreC s hs wC)
    have hcne : ((c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hc0.ne'
    have hDR : Dinv s * (((c : ℝ) : ℂ) * (PR * PC) * CT) = 1 := by
      rw [hDinv]
      calc (((c : ℝ) : ℂ) * CT)⁻¹ * (PRi * PCi) * (((c : ℝ) : ℂ) * (PR * PC) * CT)
          = ((((c : ℝ) : ℂ) * CT)⁻¹ * (((c : ℝ) : ℂ) * CT))
            * ((PR * PRi) * (PC * PCi)) := by ring
        _ = 1 := by
            rw [inv_mul_cancel₀ (mul_ne_zero hcne hCTne), hPRcancel, hPCcancel]
            norm_num
    have hsum := summable_norm_eulerTerm χ hχu ϖ hs
    have hTSfin : ((↑T : Set (HeightOneSpectrum (𝓞 F))) \ ↑S).Finite :=
      Set.Finite.subset T.finite_toSet Set.sdiff_subset
    have hpeel := hδpeel (fun v => -(((localChar χ v (ϖ v) : ℂˣ) : ℂ)
        * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) hsum ↑S ↑T hST hTSfin
    have hconvS := tprod_conv S (fun v => ((localChar χ v (ϖ v) : ℂˣ) : ℂ)
        * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))
    have hconvT := tprod_conv T (fun v => ((localChar χ v (ϖ v) : ℂˣ) : ℂ)
        * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))
    have htofin : hTSfin.toFinset = T \ S := by
      ext v
      simp [Finset.mem_sdiff]
    have hTSeq : (∏ v ∈ hTSfin.toFinset, (1 + -(((localChar χ v (ϖ v) : ℂˣ) : ℂ)
        * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)))) = TScorr s := by
      rw [htofin, hTS]
      exact Finset.prod_congr rfl fun v _ => by rw [← sub_eq_add_neg]
    have hsplit : (∏' v : {v // v ∉ S},
        (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
          * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))
        = TScorr s * (∏' v : {v // v ∉ T},
            (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
              * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s))) := by
      rw [hconvS, hpeel, hTSeq, hconvT]
    have hzD : zetaIntegral ν (d3Witness T Bv aM kM) χ s * Dinv s
        = (∏' v : {v // v ∉ T},
            (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
              * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹ := by
      have h1 : zetaIntegral ν (d3Witness T Bv aM kM) χ s * Dinv s
          * (∏' v : {v // v ∉ T},
              (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
                * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s))) = 1 := by
        calc zetaIntegral ν (d3Witness T Bv aM kM) χ s * Dinv s
              * (∏' v : {v // v ∉ T},
                  (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
                    * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))
            = Dinv s * (zetaIntegral ν (d3Witness T Bv aM kM) χ s
              * ∏' v : {v // v ∉ T},
                  (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
                    * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s))) := by ring
          _ = Dinv s * (((c : ℝ) : ℂ) * (PR * PC) * CT) := by rw [hkey]
          _ = 1 := hDR
      exact eq_inv_of_mul_eq_one_left h1
    rw [hL]
    show Z s * Dinv s * (TScorr s)⁻¹ = _
    rw [hZeq s hs, hzD, hsplit, mul_inv]
    ring

private theorem d3_solution_preview
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ϖ : (v : HeightOneSpectrum (𝓞 F)) → (v.adicCompletion F)ˣ)
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion F) = Multiplicative.ofAdd (-1 : ℤ))
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ) (hχu : IsUnitaryChar (𝓞 F) F χ)
    (hχF : IsIdeleClassChar (𝓞 F) F χ) :
    ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
      ∀ s : ℂ, 1 < s.re →
        L s = (∏' v : {v // v ∉ S},
          (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ)
            * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹ := by
  refine exists_meromorphicOn_eq_partialEulerProduct_core S ϖ hϖ χ hχc hχu hχF
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·
    exact M4aD3Glue.unramified_cofinite_of_continuous F χ hχc
  ·
    exact fun w hw => M4aD3Glue.realUnits_char_classification_of_gamma1b
      (fun u hadd hcont => M4aD3Glue.circleHom_eq_exp u hadd hcont)
      (pulledRealChar χ hw) (continuous_pulledRealChar χ hχc hw)
      (norm_pulledRealChar χ hχu hw)
  ·
    exact fun w hw => M4aD3Glue.complexUnits_char_classification_of_gamma1b
      (fun u hadd hcont => M4aD3Glue.circleHom_eq_exp u hadd hcont)
      (pulledCxChar χ hw) (continuous_pulledCxChar χ hχc hw)
      (norm_pulledCxChar χ hχu hw)
  ·
    intro v μ hμ
    haveI := hμ
    refine M4aD3Glue.exists_localZeta_indicator_const F v μ χ hχc ?_ ?_
    ·
      intro u hu hui
      rw [NumberField.TateGlobal.WeylPrelude.modulus_coe_units_adicCompletion]
      have hzero : IsDiscreteValuationRing.ord (v.adicCompletionIntegers F)
          (Additive.ofMul u) = 0 := by
        rw [IsDiscreteValuationRing.ord_eq_zero_iff]
        refine ⟨Units.mk ⟨(u : v.adicCompletion F), hu⟩
          ⟨((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), hui⟩
          (Subtype.ext (by simp)) (Subtype.ext (by simp)), Units.ext rfl⟩
      rw [hzero]
      simp
    ·
      exact NumberField.isCompactAdicCompletionIntegers F v
  ·
    intro w hw ε τ χw hχw s hs
    have h1 := M4aD3Glue.localZeta_realPlace hw volume
      (fun z => realTestFun (if ε then (1 : ZMod 2) else 0) (ringEquivRealOfIsReal hw z)) χw s
    have h2 : (fun y : ℝ => realTestFun (if ε then (1 : ZMod 2) else 0)
        (ringEquivRealOfIsReal hw (M4aD3Glue.realPlaceMeasurableEquiv hw y)))
        = realTestFun (if ε then (1 : ZMod 2) else 0) := by
      funext y
      rw [show (M4aD3Glue.realPlaceMeasurableEquiv hw y : w.Completion)
        = (ringEquivRealOfIsReal hw).symm y from rfl, RingEquiv.apply_symm_apply]
    rw [h2] at h1
    rw [← LanglandsTunnell.TateLocal.realZeta_eq_localZeta] at h1
    rw [M4aD3Glue.realZeta_classified_eval ε τ _ hχw s hs] at h1
    exact h1
  ·
    intro w hw k τ χw hχw s hs
    have h1 := M4aD3Glue.localZeta_complexPlace hw ((2 : ℝ≥0∞) • volume)
      (fun z => complexTestFun k (ringEquivComplexOfIsComplex hw z)) χw s
    have h2 : (fun y : ℂ => complexTestFun k
        (ringEquivComplexOfIsComplex hw (M4aD3Glue.complexPlaceMeasurableEquiv hw y)))
        = complexTestFun k := by
      funext y
      rw [show (M4aD3Glue.complexPlaceMeasurableEquiv hw y : w.Completion)
        = (ringEquivComplexOfIsComplex hw).symm y from rfl, RingEquiv.apply_symm_apply]
    rw [h2] at h1
    rw [← LanglandsTunnell.TateLocal.complexZeta_eq_localZeta] at h1
    rw [M4aD3Glue.complexZeta_classified_eval k τ _ hχw s hs] at h1
    exact h1
  ·
    exact fun a hsum U W hsub hfin => M4aD3Glue.tprod_subtype_peel a hsum U W hsub hfin
  ·
    exact M4aD3Glue.w1_mu F
  ·
    exact M4aD3Glue.w1_nu F
  ·
    exact M4aD3Glue.w1_psi F

end NumberField.TateGlobal.IdeleCharGlue

end

end FoldSpine

open NumberField.AdelicHaar Filter Topology
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

namespace NumberField

namespace TateGlobal

theorem exists_meromorphicOn_eq_partialEulerProduct (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ϖ : (v : HeightOneSpectrum (𝓞 F)) → (v.adicCompletion F)ˣ)
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion F) = Multiplicative.ofAdd (-1 : ℤ))
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (hχc : Continuous χ) (hχu : IsUnitaryChar (𝓞 F) F χ)
    (hχF : IsIdeleClassChar (𝓞 F) F χ) :
    ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
      ∀ s : ℂ, 1 < s.re →
        L s = (∏' v : {v // v ∉ S},
          (1 - ((localChar χ v.1 (ϖ v.1) : ℂˣ) : ℂ) * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹ :=
  NumberField.TateGlobal.IdeleCharGlue.d3_solution_preview S ϖ hϖ χ hχc hχu hχF

end TateGlobal
end NumberField

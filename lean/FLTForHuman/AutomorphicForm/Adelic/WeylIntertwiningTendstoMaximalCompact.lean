/-
The Weyl intertwining integral at `s = 1/2`, at a maximal-compact element.

The previous set's two rows prove `(s - 1/2) * (W(φ s, k) - W(φ s, 1)) → 0` for `k` archimedean-supported
at one place and for the local Weyl element at a finite place. This module lifts them to an arbitrary
`k` in the maximal compact at a finite set `S`:

* `…_of_mem_maximalCompactAt_singleton` (480): `k ∈ maximalCompactAt K {v}`, by the `FinOneKit`
  decomposition of `k` into an archimedean-supported part and a local Weyl translate — the `atPlace`
  dictionary (`atPlace`, `atPlace_mem`, `atPlace_entry`, `atPlace_unipotentGL2`), the
  `weylIntertwiningIntegral` translate laws, and the previous set's local-Weyl row;
* `…_of_mem_maximalCompactAt_empty` (168): `k ∈ maximalCompactAt K ∅` is archimedean-supported
  everywhere, and the `archSupportedAt` row applies;
* `…_sub_apply_one_…_of_flat_family` (123) and `…_of_mem_maximalCompact` (85): the difference
  `W(φ s, k) - W(φ s, 1)` itself tends to `0` after multiplication by `(s - 1/2)` for `k` in the
  maximal compact at an arbitrary finite set, by splitting `k` at its support and applying the two
  rows above.

Transcribed from the four pins below (pinned `aa2d8b3`, 480 + 168 + 123 + 85 `S_` lines).

## The rows

* `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton` — 480 pin `S_` lines.
* `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty` — 168 pin `S_` lines.
* `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_flat_family` — 123 pin `S_` lines.
* `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact` — 85 pin `S_` lines.
* `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family` — 253 pin `S_` lines (SET-AF116): the same difference for a merely `IsArchKFinite` family, with no flat-family hypothesis — the pin's `ConstFromConstK` block (`hasProd_of_hasProd_inv`) plus the family reduction. It is the general form of the four rows above, and its proof opens with the `of_flat_family` row.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_flat_family.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact.lean>

spec-pin: Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton.lean
spec-pin: P2M/Sol/S_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton.lean
spec-pin: Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty.lean
spec-pin: P2M/Sol/S_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty.lean
spec-pin: Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_flat_family.lean
spec-pin: P2M/Sol/S_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_flat_family.lean
spec-pin: Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact.lean
spec-pin: P2M/Sol/S_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact.lean
spec-pin: Theorems/Thm_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family.lean
spec-pin: P2M/Sol/S_AutomorphicForm_tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family.lean

## The surface, and what is imported

The pin's four `S_` files state 21 public declarations: the 480 row's `FinOneKit` block (16), the
123 row's general `weylIntertwiningIntegral_mul_right`, and the four headlines. Of the `FinOneKit`
block nine are already public in the port and are imported rather than re-proved — `atPlace`
(`MaximalCompactFactors.lean:116`), `atPlace_entry` (`WeylTranslateValues.lean:443`, in
`AutomorphicForm.BRUHATW`), `glArch_atPlace`, `finComponent_atPlace_self`,
`finComponent_atPlace_of_ne`, `localEmbed_entries_integral` (`MaximalCompactFactors.lean`),
`hasProd_of_hasProd_inv` (`RankinSelbergEulerProduct.lean:977`, in `RankinSelberg.EulerUnfold`) and
the two promotions `finEntry_eq` and `adelicGL2_ext`. This module *declares* twelve: the seven
`FinOneKit` helpers the port lacks, the 123 row's `weylIntertwiningIntegral_mul_right`, and the four
headlines. The 168 row's `A6Kit` block is pin-`private`; two of its three helpers are the imports
`adelicGL2_ext` and `ElemLR.glArch_ext`, so only `eq_one_of_forall_archComponent_eq_one` is written.

## Port deltas

Only the first changes a proof; the rest are the port's names.

* `atPlace` is **referenced, not re-declared**. The pin's `FinOneKit.atPlace` (`…singleton:77`) is a
  monoid hom `GL₂(K_v) →* GL₂(𝔸)`, the port's `AutomorphicForm.atPlace` is the same
  `finEmbed ∘ localEmbed` as a plain function, so `FinOneKit.atPlace_apply` (`:81`) still states the
  pin's text (`rfl` on both sides). The only proof-level consequence is that `atPlace` has no
  `map_mul`: the pin's `:437` (`hkvA`) and `:455` (`hkvB`) rewrite chains `map_mul, map_mul …`
  become the local `hAt_mul` (one `map_mul` per factor), and `:395` (`hWinv`) needs the definition
  exposed with `show`.
* `atPlace_entry` (`…singleton:96`) is the port's `BRUHATW.atPlace_entry`, stated for that
  namespace's reducible `abbrev`; `:144` and `:159` bridge with
  `show atPlace v β = BRUHATW.atPlace F v β from rfl` before the rewrite (the port's `atPlace` is a
  semireducible `def`, which `rw` does not unfold at implicit transparency).
* `FinOneKit.atPlace_mem` (`:127`) cannot be the port's `atPlace_mem`
  (`MaximalCompactFactors.lean:150`, a *different* statement — it takes `k ∈ adelicMaximalCompact`
  and splits the `v`-component off), so the pin's copy is written in the `FinOneKit` namespace and
  the two call sites (`:383`, `:393` of the pin) qualify it. `FinOneKit.atPlace_mem_adelicBorel`,
  `atPlace_unipotentGL2`, `weylIntertwiningIntegral_unipotentGL2` and the two
  `weylIntertwiningIntegral_mul_right` copies have no port namesake.
* `A6Kit.glInfinite_ext` (`…empty:35`) → `AutomorphicForm.ElemLR.glArch_ext`
  (`ArchCasimir.lean:717`, the same statement up to the binder spelling); `A6Kit.adelicGL2_ext`
  (`:43`) → the promotion `AutomorphicForm.adelicGL2_ext` (`MaximalCompactFactors.lean:102`).
* Renamed premises: `hasProd_of_hasProd_inv` → `RankinSelberg.EulerUnfold.hasProd_of_hasProd_inv`;
  `hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta`,
  `multipliable_differentiableOn_tprod_ne_zero_eulerProduct_of_norm_le_one` and
  `dedekindZeta_ne_zero_of_one_lt_re` → their `NumberField.ZetaEuler.*` homes.
* The pin's per-file `attribute [-instance]` / `[-simp]` blocks and its `namespace P2MW.S_…` stage
  labels are not transcribed: the port has no such instances to demote, and the stage namespace is
  replaced by the `FinOneKit`/`A6Kit` inner namespaces (the pin's only inner labels here).
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchKFinite
public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.EtaFamily
public import FLTForHuman.AutomorphicForm.Adelic.EulerProductMeromorphic
public import FLTForHuman.AutomorphicForm.Adelic.FiniteIntegralConjugation
public import FLTForHuman.AutomorphicForm.Adelic.InducedSection
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionKRegular
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionMaximalCompact
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionSpan
public import FLTForHuman.AutomorphicForm.Adelic.MaximalCompactFactors
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergEulerProduct
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntegrable
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwining
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningTendsto
public import FLTForHuman.AutomorphicForm.Adelic.WeylTranslateValues
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.RowIsometry
public import FLTForHuman.EisensteinGeneral.ArchIntegralBound
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicModulus
public import FLTForHuman.NumberTheory.LSeries.DedekindZetaEuler
public import FLTForHuman.NumberTheory.LSeries.DedekindZetaEulerProduct
public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.RegularizedZeta
public import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

set_option autoImplicit false
-- The rows' statements bind `letI := adeleBorel`; the pin's `letI` is load-bearing.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel
open NumberField.InfinitePlace NumberField.AdelicHaar Filter Topology
open scoped Classical NNReal nonZeroDivisors

namespace AutomorphicForm

/-! ## The `FinOneKit` prelude

The 480 row's pin-public block. Of its sixteen declarations nine are already public in the port and
are imported instead of re-proved — `atPlace` (`MaximalCompactFactors.lean:116`, the same
`finEmbed ∘ localEmbed`; the pin states it as a monoid hom, the port as the plain function, and every
use site's application form is identical), `atPlace_entry`, `glArch_atPlace`,
`finComponent_atPlace_self`, `finComponent_atPlace_of_ne`, `localEmbed_entries_integral`,
`hasProd_of_hasProd_inv` (`RankinSelberg.EulerUnfold`) and the two promotions `finEntry_eq` and
`adelicGL2_ext`. The seven the port lacks are written here at the pin's names. -/

namespace FinOneKit

open AdelicDock

variable {F : Type} [Field F] [NumberField F]

theorem atPlace_apply (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) (v.adicCompletion F)) :
    atPlace v g = finEmbed (𝓞 F) F (localEmbed (𝓞 F) F v g) := rfl

theorem splice_self_apply (v : HeightOneSpectrum (𝓞 F)) (a : FiniteAdeleRing (𝓞 F) F) :
    splice (𝓞 F) F v a (a v) = a := by
  apply Subtype.ext
  funext w
  by_cases hw : w = v
  · subst hw; exact splice_apply_self _ _ _ _ _
  · exact splice_apply_of_ne _ _ _ _ _ hw

theorem atPlace_mem (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) (v.adicCompletion F))
    (hg : ∀ i j, (g : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j ∈ v.adicCompletionIntegers F)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin 2) (v.adicCompletion F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j
      ∈ v.adicCompletionIntegers F) :
    atPlace v g ∈ adelicMaximalCompact F := by
  refine ⟨?_, fun w => ?_⟩
  · rw [atPlace, glFin_finEmbed, mem_finiteIntegralGL2_iff]
    refine ⟨localEmbed_entries_integral v g hg, fun i j => ?_⟩
    rw [← map_inv]
    exact localEmbed_entries_integral v g⁻¹ hg' i j
  · rw [glArch_atPlace, map_one]
    exact isRowIsometry_one

theorem atPlace_mem_adelicBorel (v : HeightOneSpectrum (𝓞 F)) (β : GL (Fin 2) (v.adicCompletion F))
    (hβ : (β : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) 1 0 = 0) :
    atPlace v β ∈ adelicBorel (𝓞 F) F := by
  show ((atPlace v β : AdelicGL2 (𝓞 F) F) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 0 = 0
  -- the port's `atPlace_entry` is `BRUHATW`'s, stated for that namespace's (reducible) `abbrev`
  rw [show atPlace v β = BRUHATW.atPlace F v β from rfl]
  rw [BRUHATW.atPlace_entry, hβ]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) 1 0) = 0 := by simp
  have h2 : ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) 1 0) = 0 := by simp
  rw [h1, h2]
  have : splice (𝓞 F) F v (0 : FiniteAdeleRing (𝓞 F) F) 0 = 0 := by
    have := splice_self_apply v (0 : FiniteAdeleRing (𝓞 F) F)
    exact this
  rw [this]
  rfl

theorem atPlace_unipotentGL2 (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    atPlace v (unipotentGL2 x)
      = unipotentGL2 (((0 : InfiniteAdeleRing F), splice (𝓞 F) F v 0 x) : AdeleRing (𝓞 F) F) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [show atPlace v (unipotentGL2 x) = BRUHATW.atPlace F v (unipotentGL2 x) from rfl]
  rw [BRUHATW.atPlace_entry, unipotentGL2_coe, unipotentGL2_coe]
  have hs1 : splice (𝓞 F) F v (1 : FiniteAdeleRing (𝓞 F) F) 1 = 1 := by
    have := splice_self_apply v (1 : FiniteAdeleRing (𝓞 F) F); exact this
  have hs0 : splice (𝓞 F) F v (0 : FiniteAdeleRing (𝓞 F) F) 0 = 0 := by
    have := splice_self_apply v (0 : FiniteAdeleRing (𝓞 F) F); exact this
  fin_cases i <;> fin_cases j <;> simp [hs1, hs0] <;> rfl

theorem weylIntertwiningIntegral_unipotentGL2
    (f : AdelicGL2 (𝓞 F) F → ℂ) (X : AdeleRing (𝓞 F) F) :
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) f (unipotentGL2 X)
      = weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) f 1 := by
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  haveI : BorelSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.borelSpace_adeleBorel (𝓞 F) F
  haveI : (adelicAddHaar (𝓞 F) F).IsAddHaarMeasure :=
    NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar (𝓞 F) F
  simp only [weylIntertwiningIntegral, mul_one]
  have h : ∀ y : AdeleRing (𝓞 F) F,
      (adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 y * unipotentGL2 X = (adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 (X + y) := by
    intro y; rw [add_comm, unipotentGL2_add, mul_assoc]
  simp_rw [h]
  exact integral_add_left_eq_self (μ := adelicAddHaar (𝓞 F) F) (fun y => f ((adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 y)) X

theorem weylIntertwiningIntegral_mul_right {_inst : MeasurableSpace (AdeleRing (𝓞 F) F)}
    (ν : Measure (AdeleRing (𝓞 F) F)) (f : AdelicGL2 (𝓞 F) F → ℂ) (g k : AdelicGL2 (𝓞 F) F) :
    weylIntertwiningIntegral (𝓞 F) F ν f (g * k) = weylIntertwiningIntegral (𝓞 F) F ν (fun h => f (h * k)) g := by
  simp only [weylIntertwiningIntegral, mul_assoc]

end FinOneKit

open FinOneKit AdelicDock

theorem tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton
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
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g))
      (_hφflat : ∀ (s s' : ℂ) (k : AdelicGL2 (𝓞 F) F),
          glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
          φ s k = φ s' k)
      (v : HeightOneSpectrum (𝓞 F)) (kv : AdelicGL2 (𝓞 F) F)
      (_hkv : kv ∈ maximalCompactAt F {v}) (_hkv' : glArch (𝓞 F) F kv = 1),
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    Tendsto (fun s : ℂ => (s - 1 / 2) *
        (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) kv
          - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol hφflat v kv hkv hkv'
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  haveI : BorelSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.borelSpace_adeleBorel (𝓞 F) F
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hU

  have hN : ∀ v : HeightOneSpectrum (𝓞 F), (1 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
    intro v
    have h1 : 1 < Ideal.absNorm v.asIdeal := by
      rw [Nat.one_lt_iff_ne_zero_and_ne_one]
      exact ⟨by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot,
        by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top⟩
    exact_mod_cast h1
  have hNC : ∀ v : HeightOneSpectrum (𝓞 F), (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ≠ 0 := fun v => by
    exact_mod_cast (lt_trans zero_lt_one (hN v)).ne'
  have h1u : IsUnitaryChar (𝓞 F) F (1 : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) := fun x => by simp
  have hO0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2an : ∀ x : ℂ, AnalyticAt ℂ (fun s : ℂ => 2 * s) x := fun x => analyticAt_const.mul analyticAt_id
  have h21an : ∀ x : ℂ, AnalyticAt ℂ (fun s : ℂ => 2 * s + 1) x := fun x =>
    (h2an x).add analyticAt_const
  let FS : Finset (HeightOneSpectrum (𝓞 F)) → ℂ → ℂ := fun S w =>
    ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))
  have hFSdiff : ∀ S, Differentiable ℂ (FS S) := by
    intro S w
    show DifferentiableAt ℂ (fun w : ℂ => ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))) w
    refine DifferentiableAt.fun_finsetProd (fun v _ => ?_)
    exact (differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow (Or.inl (hNC v)))
  have hFSan : ∀ S (x : ℂ), AnalyticAt ℂ (FS S) x := fun S x => (hFSdiff S).analyticAt x
  have hFSne : ∀ S (w : ℂ), 0 < w.re → FS S w ≠ 0 := by
    intro S w hw
    show (∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))) ≠ 0
    refine Finset.prod_ne_zero_iff.mpr (fun v _ => ?_)
    have hpos : 0 < Ideal.absNorm v.asIdeal := by exact_mod_cast (lt_trans zero_lt_one (hN v))
    have hlt : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (hN v) (by linarith)
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨Rζ, hRζd, hRζ1, hRζeq, -⟩ :=
    NumberField.exists_differentiable_eq_sub_one_mul_dedekindZeta_and_apply_neg_two_mul_add_one_eq_zero F
  have hRζan : ∀ x : ℂ, AnalyticAt ℂ Rζ x := fun x => hRζd.analyticAt x
  let ζc : ℂ → ℂ := fun w => Rζ w / (w - 1)
  have hζc_eq : ∀ w : ℂ, 1 < w.re → ζc w = NumberField.dedekindZeta F w := by
    intro w hw
    have hw1 : w - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hw; norm_num at hw
    simp only [ζc, hRζeq w hw]
    field_simp
  have hζcan : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ ζc w := fun w hw =>
    (hRζan w).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw)
  have hζcne : ∀ w : ℂ, 1 < w.re → ζc w ≠ 0 := fun w hw => by
    rw [hζc_eq w hw]; exact NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F hw
  have hpartial : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (w : ℂ), 1 < w.re →
      NumberField.dedekindZeta F w * FS S w ≠ 0 ∧
      (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
          (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-w))) = (NumberField.dedekindZeta F w * FS S w)⁻¹ := by
    intro S w hw
    have hFSw : FS S w ≠ 0 := hFSne S w (by linarith)
    have hζ : NumberField.dedekindZeta F w ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F hw
    have hne : NumberField.dedekindZeta F w * FS S w ≠ 0 := mul_ne_zero hζ hFSw
    refine ⟨hne, ?_⟩
    have hall := NumberField.ZetaEuler.hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta F w hw
    set f : HeightOneSpectrum (𝓞 F) → ℂ := fun v => (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹
      with hf_def
    obtain ⟨hmul1, -, -⟩ :=
      NumberField.ZetaEuler.multipliable_differentiableOn_tprod_ne_zero_eulerProduct_of_norm_le_one
      F S (fun _ => 1) (fun _ => by simp)
    have hm : Multipliable (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} => f v.1) := by
      simpa only [hf_def, one_mul] using hmul1 w hw
    have hb : HasProd (f ∘ (↑) : ((↑S : Set (HeightOneSpectrum (𝓞 F)))ᶜ : Set _) → ℂ)
        (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, f v.1) := hm.hasProd
    have hS := Finset.hasProd S f
    have hfull := hS.mul_compl hb
    have hall' : HasProd f (NumberField.dedekindZeta F w) := hall
    have huniq := hall'.unique hfull
    have hprodS : ∏ b ∈ S, f b = (FS S w)⁻¹ := by
      simp only [hf_def, Finset.prod_inv_distrib]
      rfl
    have hval : (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, f v.1) =
        NumberField.dedekindZeta F w * FS S w := by
      rw [hprodS] at huniq
      field_simp at huniq
      exact huniq.symm
    have hcompl : HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} =>
        (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹)
        (NumberField.dedekindZeta F w * FS S w) := by
      rw [← hval]; exact hm.hasProd
    exact (RankinSelberg.EulerUnfold.hasProd_of_hasProd_inv _ hne hcompl).tprod_eq
  obtain ⟨T, ϖ₁, hϖ₁, R, hRmero, hRdiff, hRid⟩ :=
    AutomorphicForm.exists_meromorphicOn_partialEulerProduct_mul_weylIntertwiningIntegral_eq_mul
      F hα 1 1 h1u h1u φ hφ hφK hφf hφjc hφhol 1
  have hloc : ∀ (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ),
      ((NumberField.TateGlobal.localChar (1 * 1⁻¹ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) v u : ℂˣ) : ℂ) = 1 := by
    intro v u
    simp [NumberField.TateGlobal.localChar]
  simp only [hloc, one_mul] at hRid
  have hRan : ∀ x : ℂ, 0 < x.re → AnalyticAt ℂ R x := fun x hx => hRdiff.analyticAt (hO0.mem_nhds hx)
  have hM1 : ∀ s : ℂ, 1 / 2 < s.re →
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1 =
        (NumberField.dedekindZeta F (2 * s) * FS T (2 * s)) *
          ((NumberField.dedekindZeta F (2 * s + 1) * FS T (2 * s + 1))⁻¹ * R s) := by
    intro s hs
    have h2s : 1 < (2 * s).re := by simp; linarith
    have h2s1 : 1 < (2 * s + 1).re := by simp; linarith
    obtain ⟨hA, hP2s⟩ := hpartial T (2 * s) h2s
    obtain ⟨hB, hP2s1⟩ := hpartial T (2 * s + 1) h2s1
    have hid := hRid s hs
    rw [hP2s, hP2s1] at hid
    rw [← hid, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  let J : ℂ → ℂ := fun s => Rζ (2 * s) / 2 * FS T (2 * s) / (ζc (2 * s + 1) * FS T (2 * s + 1)) * R s
  have hJeq : ∀ s : ℂ, 1 / 2 < s.re →
      J s = (s - 1 / 2) * weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1 := by
    intro s hs
    have h2s : 1 < (2 * s).re := by simp; linarith
    have h2s1 : 1 < (2 * s + 1).re := by simp; linarith
    have hz : NumberField.dedekindZeta F (2 * s) ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F h2s
    have hz1 : NumberField.dedekindZeta F (2 * s + 1) ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F h2s1
    have hf1 : FS T (2 * s + 1) ≠ 0 := hFSne T _ (by linarith)
    have hf2 : FS T (2 * s) ≠ 0 := hFSne T _ (by linarith)
    have hR2s : Rζ (2 * s) = (2 * s - 1) * NumberField.dedekindZeta F (2 * s) := hRζeq _ h2s
    rw [hM1 s hs]
    simp only [J, hζc_eq _ h2s1, hR2s]
    field_simp
  have hx : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hre2 : 1 < (2 * (1 / 2 : ℂ) + 1).re := by norm_num
  have h2ne : (2 * (1 / 2 : ℂ) + 1) ≠ 1 := by norm_num
  have hJan : AnalyticAt ℂ J (1 / 2) := by
    have hRζ2 : AnalyticAt ℂ (fun s : ℂ => Rζ (2 * s)) (1 / 2) := (hRζan _).comp_of_eq (h2an _) rfl
    have hFS2 : AnalyticAt ℂ (fun s : ℂ => FS T (2 * s)) (1 / 2) := (hFSan T _).comp_of_eq (h2an _) rfl
    have hFS21 : AnalyticAt ℂ (fun s : ℂ => FS T (2 * s + 1)) (1 / 2) := (hFSan T _).comp_of_eq (h21an _) rfl
    have hζ21 : AnalyticAt ℂ (fun s : ℂ => ζc (2 * s + 1)) (1 / 2) := (hζcan _ h2ne).comp_of_eq (h21an _) rfl
    exact (((hRζ2.div analyticAt_const two_ne_zero).mul hFS2).div (hζ21.mul hFS21)
      (mul_ne_zero (hζcne _ hre2) (hFSne T _ (by norm_num)))).mul (hRan _ hx)
  set κ : ℂ := J (1 / 2) with hκ
  have hT1lim : Tendsto (fun s : ℂ => (s - 1 / 2) *
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1)
      (𝓝[U] (1 / 2 : ℂ)) (𝓝 κ) :=
    (hJan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall (fun s hs => hJeq s hs))

  have hkvK : kv ∈ adelicMaximalCompact F := maximalCompactAt_le F {v} hkv
  set g : GL (Fin 2) (v.adicCompletion F) := finComponent (𝓞 F) F v (glFin (𝓞 F) F kv) with hgdef
  have hkv_eq : kv = atPlace v g := by
    apply adelicGL2_ext
    · rw [hkv', glArch_atPlace]
    · intro w
      by_cases hw : w = v
      · subst hw; rw [finComponent_atPlace_self]
      · rw [finComponent_atPlace_of_ne _ _ hw]
        exact (mem_maximalCompactAt_iff.mp hkv).2 w (by simpa using hw)
  have hkf := mem_finiteIntegralGL2_iff.mp hkvK.1
  have hgint : ∀ i j, (g : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j ∈ v.adicCompletionIntegers F := by
    intro i j; rw [hgdef, finComponent_apply]; exact hkf.1 i j v
  have hgint' : ∀ i j, ((g⁻¹ : GL (Fin 2) (v.adicCompletion F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j
      ∈ v.adicCompletionIntegers F := by
    intro i j
    rw [hgdef, ← map_inv, ← map_inv, finComponent_apply]
    exact (mem_finiteIntegralGL2_iff.mp ((adelicMaximalCompact F).inv_mem hkvK).1).1 i j v
  obtain ⟨β, x, hβ10, hβint, hβint', hxint, hcase⟩ :=
    AutomorphicForm.exists_borel_mul_gl2Weyl_mul_unipotentGL2_eq_of_integral F v g hgint hgint'

  set Bβ : AdelicGL2 (𝓞 F) F := atPlace v β with hBβdef
  set W : AdelicGL2 (𝓞 F) F := atPlace v gl2Weyl with hWdef
  set Nx : AdelicGL2 (𝓞 F) F := atPlace v (unipotentGL2 x) with hNxdef
  have hBβ : Bβ ∈ adelicBorel (𝓞 F) F := atPlace_mem_adelicBorel v β hβ10
  have hWint : ∀ i j, ((gl2Weyl : GL (Fin 2) (v.adicCompletion F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j
      ∈ v.adicCompletionIntegers F := by
    intro i j; rw [gl2Weyl_val]; fin_cases i <;> fin_cases j <;> simp
  have hWK : W ∈ adelicMaximalCompact F := by
    refine FinOneKit.atPlace_mem v gl2Weyl hWint ?_
    rw [gl2Weyl_inv]; exact hWint
  have hNint : ∀ i j, ((unipotentGL2 x : GL (Fin 2) (v.adicCompletion F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j
      ∈ v.adicCompletionIntegers F := by
    intro i j; rw [unipotentGL2_coe]; fin_cases i <;> fin_cases j <;> simp [hxint]
  have hNint' : ∀ i j, (((unipotentGL2 x)⁻¹ : GL (Fin 2) (v.adicCompletion F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j
      ∈ v.adicCompletionIntegers F := by
    have hinv : ((unipotentGL2 x)⁻¹ : GL (Fin 2) (v.adicCompletion F)) = unipotentGL2 (-x) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← unipotentGL2_add, neg_add_cancel, unipotentGL2_zero]
    intro i j; rw [hinv, unipotentGL2_coe]; fin_cases i <;> fin_cases j <;> simp [hxint]
  have hNxK : Nx ∈ adelicMaximalCompact F := FinOneKit.atPlace_mem v _ hNint hNint'
  have hWeq : (AdelicDock.finEmbed (𝓞 F) F (AdelicDock.localEmbed (𝓞 F) F v gl2Weyl)) = W := rfl
  have hWinv : W⁻¹ = W := by
    rw [hWdef]
    show (finEmbed (𝓞 F) F (localEmbed (𝓞 F) F v gl2Weyl))⁻¹
      = finEmbed (𝓞 F) F (localEmbed (𝓞 F) F v gl2Weyl)
    rw [← map_inv, ← map_inv, gl2Weyl_inv]

  -- The port's `atPlace` is the plain function `finEmbed ∘ localEmbed`, not the pin's monoid hom, so
  -- its multiplicativity is one `map_mul` per factor rather than a single `map_mul` in a `rw` chain.
  have hAt_mul : ∀ a b : GL (Fin 2) (v.adicCompletion F),
      atPlace v (a * b) = atPlace v a * atPlace v b := by
    intro a b
    show finEmbed (𝓞 F) F (localEmbed (𝓞 F) F v (a * b))
      = finEmbed (𝓞 F) F (localEmbed (𝓞 F) F v a) * finEmbed (𝓞 F) F (localEmbed (𝓞 F) F v b)
    rw [map_mul, map_mul]

  have hNx_unip := atPlace_unipotentGL2 v x
  have hMN : ∀ (f : AdelicGL2 (𝓞 F) F → ℂ),
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) f Nx
        = weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) f 1 := by
    intro f
    rw [hNxdef, hNx_unip]
    exact weylIntertwiningIntegral_unipotentGL2 f _

  have hTR : ∀ s : ℂ, IsInducedSection (𝓞 F) F (etaFst 1 α hα (-s)) (etaSnd 1 α hα (-s))
      (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s)) := fun s =>
    AutomorphicForm.isInducedSection_etaFst_etaSnd_neg_weylIntertwiningIntegral F hα 1 1 s (φ s) (hφ s)
  let fb : ℂ → ℂ := fun s =>
    ((etaFst 1 α hα (-s) (borelDiagFst (⟨Bβ, hBβ⟩ : ↥(adelicBorel (𝓞 F) F))) : ℂˣ) : ℂ)
      * ((etaSnd 1 α hα (-s) (borelDiagSnd (⟨Bβ, hBβ⟩ : ↥(adelicBorel (𝓞 F) F))) : ℂˣ) : ℂ)
  have hfb : ∀ (s : ℂ) (h : AdelicGL2 (𝓞 F) F),
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) (Bβ * h)
        = fb s * weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) h :=
    fun s h => hTR s Bβ hBβ h
  set A₁ : ℝ := ((α (borelDiagFst (⟨Bβ, hBβ⟩ : ↥(adelicBorel (𝓞 F) F))) : ℝˣ) : ℝ) with hA₁
  set A₂ : ℝ := ((α (borelDiagSnd (⟨Bβ, hBβ⟩ : ↥(adelicBorel (𝓞 F) F))) : ℝˣ) : ℝ) with hA₂
  have hfeq : ∀ s : ℂ, fb s = ((A₁ : ℂ)) ^ (-s + 1 / 2) * ((A₂ : ℂ)) ^ (-(-s + 1 / 2)) := by
    intro s
    simp only [fb, etaFst_apply, etaSnd_apply, MonoidHom.one_apply, one_mul, cpowChar_apply_val, hA₁, hA₂]
  have hfcont : Continuous fb := by
    have : fb = fun s : ℂ => ((A₁ : ℂ)) ^ (-s + 1 / 2) * ((A₂ : ℂ)) ^ (-(-s + 1 / 2)) := funext hfeq
    rw [this]
    refine Continuous.mul ?_ ?_
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (hα _).ne'))
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (hα _).ne'))
  have hf12 : fb (1 / 2) = 1 := by
    rw [hfeq]
    have e : (-(1 / 2 : ℂ) + 1 / 2) = 0 := by ring
    rw [e, neg_zero, Complex.cpow_zero, Complex.cpow_zero, one_mul]
  have hTf : Tendsto fb (𝓝[U] (1 / 2 : ℂ)) (𝓝 1) := by
    have := (hfcont.tendsto (1 / 2 : ℂ)).mono_left (nhdsWithin_le_nhds (s := U))
    rwa [hf12] at this

  rcases hcase with hgA | hgB
  ·
    have hkvA : kv = Bβ * (W * Nx) := by
      rw [hkv_eq, hgA, hAt_mul, hAt_mul, mul_assoc]
    obtain ⟨hψ, hψK, hψf, hψjc, hψhol, hψflat⟩ :=
      AutomorphicForm.flat_family_comp_mul_of_mem_adelicMaximalCompact F hα φ hφ hφK hφf hφjc hφhol hφflat Nx hNxK
    have hWE := AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_localWeyl_sub_nhds_zero_of_flat_family
      F hα (fun s h => φ s (h * Nx)) hψ hψK hψf hψjc hψhol hψflat v
    rw [hWeq] at hWE
    have hlim1 := hTf.mul hWE
    have hlim2 := (hTf.sub_const 1).mul hT1lim
    rw [mul_zero] at hlim1
    rw [sub_self, zero_mul] at hlim2
    have hsum := hlim1.add hlim2
    rw [add_zero] at hsum
    refine hsum.congr (fun s => ?_)
    rw [hkvA, hfb s, weylIntertwiningIntegral_mul_right (adelicAddHaar (𝓞 F) F) (φ s) W Nx,
      ← hMN (φ s), ← one_mul Nx, weylIntertwiningIntegral_mul_right (adelicAddHaar (𝓞 F) F) (φ s) 1 Nx, one_mul]
    ring
  ·
    have hkvB : kv = Bβ * (W * (Nx * W)) := by
      rw [hkv_eq, hgB, gl2Weyl_inv, hAt_mul, hAt_mul, hAt_mul, mul_assoc, mul_assoc]
    have hNWK : Nx * W ∈ adelicMaximalCompact F := (adelicMaximalCompact F).mul_mem hNxK hWK
    obtain ⟨hψ, hψK, hψf, hψjc, hψhol, hψflat⟩ :=
      AutomorphicForm.flat_family_comp_mul_of_mem_adelicMaximalCompact F hα φ hφ hφK hφf hφjc hφhol hφflat (Nx * W) hNWK
    have hWE1 := AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_localWeyl_sub_nhds_zero_of_flat_family
      F hα (fun s h => φ s (h * (Nx * W))) hψ hψK hψf hψjc hψhol hψflat v
    have hWE2 := AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_localWeyl_sub_nhds_zero_of_flat_family
      F hα φ hφ hφK hφf hφjc hφhol hφflat v
    rw [hWeq] at hWE1 hWE2

    have hbase : ∀ s : ℂ, weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (fun h => φ s (h * (Nx * W))) 1
        = weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) W := by
      intro s
      rw [← weylIntertwiningIntegral_mul_right, one_mul,
        weylIntertwiningIntegral_mul_right (adelicAddHaar (𝓞 F) F) (φ s) Nx W, hMN,
        ← weylIntertwiningIntegral_mul_right, one_mul]
    have hlim1 := hTf.mul hWE1
    have hlim2 := hTf.mul hWE2
    have hlim3 := (hTf.sub_const 1).mul hT1lim
    rw [mul_zero] at hlim1 hlim2
    rw [sub_self, zero_mul] at hlim3
    have hsum := (hlim1.add hlim2).add hlim3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr (fun s => ?_)
    rw [hkvB, hfb s, weylIntertwiningIntegral_mul_right (adelicAddHaar (𝓞 F) F) (φ s) W (Nx * W), hbase s]
    ring

/-! ## The `A6Kit` prelude

The 168 row's pin-private block. The pin states three helpers here; `adelicGL2_ext` is the promotion
`AutomorphicForm.adelicGL2_ext` (`MaximalCompactFactors.lean:102`) and `glInfinite_ext` is
`AutomorphicForm.ElemLR.glArch_ext` (`ArchCasimir.lean:717`, the same statement up to the binder
spelling), so only the third is written. -/

namespace A6Kit

variable {F : Type} [Field F] [NumberField F]

private theorem eq_one_of_forall_archComponent_eq_one {k : AdelicGL2 (𝓞 F) F} (hk : k ∈ maximalCompactAt F ∅)
    (h : ∀ w : InfinitePlace F, archComponent F w (glArch (𝓞 F) F k) = 1) : k = 1 := by
  rw [mem_maximalCompactAt_iff] at hk
  refine adelicGL2_ext ?_ (fun v => ?_)
  · rw [map_one]
    exact ElemLR.glArch_ext fun w => by rw [h w, map_one]
  · rw [map_one, map_one]
    exact hk.2 v (Finset.notMem_empty v)

end A6Kit

theorem tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty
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
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g))
      (_hφflat : ∀ (s s' : ℂ) (k : AdelicGL2 (𝓞 F) F),
          glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
          φ s k = φ s' k)
      (kinf : AdelicGL2 (𝓞 F) F) (_hkinf : kinf ∈ maximalCompactAt F ∅),
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    Tendsto (fun s : ℂ => (s - 1 / 2) *
        (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) kinf
          - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol hφflat kinf hkinf
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  classical

  let supp : AdelicGL2 (𝓞 F) F → Finset (InfinitePlace F) :=
    fun k => Finset.univ.filter (fun w => archComponent F w (glArch (𝓞 F) F k) ≠ 1)

  suffices hmain : ∀ (N : ℕ) (k : AdelicGL2 (𝓞 F) F), k ∈ maximalCompactAt F ∅ → (supp k).card ≤ N →
      Tendsto (fun s : ℂ => (s - 1 / 2) *
          (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
            - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) from
    hmain _ kinf hkinf le_rfl
  intro N
  induction N with
  | zero =>
    intro k hk hcard
    have hsupp : supp k = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have hall : ∀ w : InfinitePlace F, archComponent F w (glArch (𝓞 F) F k) = 1 := by
      intro w
      by_contra hw
      have : w ∈ supp k := Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩
      rw [hsupp] at this
      exact Finset.notMem_empty w this
    have hk1 : k = 1 := A6Kit.eq_one_of_forall_archComponent_eq_one hk hall
    subst hk1
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun s => ?_)
    simp only [sub_self, mul_zero]
  | succ N ih =>
    intro k hk hcard

    by_cases hsmall : (supp k).card ≤ N
    · exact ih k hk hsmall
    have hne : (supp k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.card_empty] at hsmall
      exact hsmall (Nat.zero_le N)
    obtain ⟨w, hw⟩ := hne
    obtain ⟨k₁, k₂, hk12, -, hk1f, hk1a, -, hk1iso, hk2, hk2w⟩ :=
      AutomorphicForm.exists_eq_mul_archSupportedAt_of_mem_maximalCompactAt_empty F k hk w

    have hsupp2 : supp k₂ ⊆ (supp k).erase w := by
      intro w' hw'
      have hw'2 : archComponent F w' (glArch (𝓞 F) F k₂) ≠ 1 := (Finset.mem_filter.1 hw').2
      have hne' : w' ≠ w := fun h => hw'2 (h ▸ hk2w)
      refine Finset.mem_erase.2 ⟨hne', Finset.mem_filter.2 ⟨Finset.mem_univ w', ?_⟩⟩
      rw [hk12, map_mul, map_mul, hk1a w' hne', one_mul]
      exact hw'2
    have hcard2 : (supp k₂).card ≤ N := by
      have h1 := Finset.card_le_card hsupp2
      rw [Finset.card_erase_of_mem hw] at h1
      omega
    have ih2 := ih k₂ hk2 hcard2

    have hk2K : k₂ ∈ adelicMaximalCompact F := maximalCompactAt_le F ∅ hk2
    obtain ⟨hψ, hψK, hψf, hψjc, hψhol, hψflat⟩ :=
      AutomorphicForm.flat_family_comp_mul_of_mem_adelicMaximalCompact F hα φ hφ hφK hφf hφjc hφhol hφflat k₂ hk2K

    have hA5 := AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_archSupportedAt
      F hα (fun s h => φ s (h * k₂)) hψ hψK hψf hψjc hψhol hψflat w k₁ hk1f hk1a (hk1iso w)

    have hMk : ∀ s, weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (fun h => φ s (h * k₂)) k₁
        = weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k := by
      intro s
      simp only [weylIntertwiningIntegral, hk12, mul_assoc]
    have hM1 : ∀ s, weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (fun h => φ s (h * k₂)) 1
        = weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k₂ := by
      intro s
      simp only [weylIntertwiningIntegral, mul_one]
    have hsum := hA5.add ih2
    rw [add_zero] at hsum
    refine hsum.congr fun s => ?_
    rw [hMk, hM1]
    ring

/-! ## The difference rows -/

theorem weylIntertwiningIntegral_mul_right
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {_inst : MeasurableSpace (AdeleRing R K)} (ν : Measure (AdeleRing R K)) (f : AdelicGL2 R K → ℂ) (g k : AdelicGL2 R K) :
    weylIntertwiningIntegral R K ν f (g * k) = weylIntertwiningIntegral R K ν (fun h => f (h * k)) g := by
  simp only [weylIntertwiningIntegral, mul_assoc]

theorem tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_flat_family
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
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g))
      (_hφflat : ∀ (s s' : ℂ) (k : AdelicGL2 (𝓞 F) F),
          glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
          φ s k = φ s' k),
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    ∀ k : AdelicGL2 (𝓞 F) F, glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
      (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
      Tendsto (fun s : ℂ => (s - 1 / 2) *
          (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
            - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  classical
  intro α hα

  have main : ∀ (S : Finset (HeightOneSpectrum (𝓞 F)))
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g))
      (_hφflat : ∀ (s s' : ℂ) (k : AdelicGL2 (𝓞 F) F),
          glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
          φ s k = φ s' k)
      (k : AdelicGL2 (𝓞 F) F), k ∈ maximalCompactAt F S →
      letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
      Tendsto (fun s : ℂ => (s - 1 / 2) *
          (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
            - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro φ hφ hφK hφf hφjc hφhol hφflat k hk
      exact AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty
        F hα φ hφ hφK hφf hφjc hφhol hφflat k hk
    | insert v S' hv IH =>
      intro φ hφ hφK hφf hφjc hφhol hφflat k hk
      obtain ⟨k', kv, hk', hkv, hkv', rfl, hcomm⟩ :=
        AutomorphicForm.exists_mem_maximalCompactAt_erase_mul_eq_of_mem_maximalCompactAt F (insert v S') v
          (Finset.mem_insert_self v S') k hk
      rw [Finset.erase_insert hv] at hk'
      have hk'K : k' ∈ adelicMaximalCompact F := maximalCompactAt_le F S' hk'

      obtain ⟨hψ, hψK, hψf, hψjc, hψhol, hψflat⟩ :=
        AutomorphicForm.flat_family_comp_mul_of_mem_adelicMaximalCompact F hα φ hφ hφK hφf hφjc hφhol hφflat k' hk'K
      have hA := AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton
        F hα (fun s h => φ s (h * k')) hψ hψK hψf hψjc hψhol hψflat v kv hkv hkv'
      have hB := IH φ hφ hφK hφf hφjc hφhol hφflat k' hk'
      have hsum := hA.add hB
      rw [add_zero] at hsum
      refine hsum.congr (fun s => ?_)
      rw [hcomm, weylIntertwiningIntegral_mul_right, ← one_mul k',
        weylIntertwiningIntegral_mul_right (adelicAddHaar (𝓞 F) F) (φ s) 1 k', one_mul]
      ring

  intro φ hφ hφK hφf hφjc hφhol hφflat k hkf hka
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  have hkK : k ∈ adelicMaximalCompact F := mem_adelicMaximalCompact_iff.mpr ⟨hkf, hka⟩
  obtain ⟨S₀, hS₀⟩ :=
    AutomorphicForm.exists_forall_apply_mul_eq_of_mem_maximalCompactAway_of_flat_family F hα φ hφ hφK hφf hφjc hφhol hφflat
  obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ :=
    AutomorphicForm.exists_mem_maximalCompactAt_mul_mem_maximalCompactAway_eq F S₀ k hkK
  have hcut : ∀ s : ℂ, weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) (k₁ * k₂)
      = weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k₁ := by
    intro s
    simp only [weylIntertwiningIntegral]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    show φ s ((adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 x * (k₁ * k₂)) = φ s ((adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 x * k₁)
    rw [← mul_assoc]
    exact hS₀ s _ k₂ hk₂
  simp_rw [hcut]
  exact main S₀ φ hφ hφK hφf hφjc hφhol hφflat k₁ hk₁

theorem tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact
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
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    ∀ k : AdelicGL2 (𝓞 F) F, glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
      (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
      Tendsto (fun s : ℂ => (s - 1 / 2) *
          (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
            - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  have h1u : IsUnitaryChar (𝓞 F) F (1 : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) := fun x => by simp

  obtain ⟨n, c, ψ, hcd, hψ, hψK, hψf, hψjc, hψhol, hψflat, hsum⟩ :=
    AutomorphicForm.exists_flat_isInducedSection_sum_eq_of_differentiable_family F hα 1 1 φ hφ hφK hφf hφjc hφhol
  have hψc : ∀ i s, Continuous (ψ i s) := fun i s =>
    (hψjc i).comp (Continuous.prodMk continuous_const continuous_id)
  have hflat := fun i =>
    AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_flat_family
      F hα (ψ i) (hψ i) (hψK i) (hψf i) (hψjc i) (hψhol i) (hψflat i)

  have hM : ∀ s : ℂ, 1 / 2 < s.re → ∀ g : AdelicGL2 (𝓞 F) F,
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) g
        = ∑ i, c i s * weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (ψ i s) g := by
    intro s hs g
    have hint : ∀ i, Integrable (fun x : AdeleRing (𝓞 F) F =>
        ψ i s ((adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 x * g)) (adelicAddHaar (𝓞 F) F) := fun i =>
      AutomorphicForm.weylIntertwiningIntegrand_integrable_of_re_gt_half F hα 1 1 h1u h1u s hs (ψ i s) (hψ i s)
        (hψc i s) g
    simp only [weylIntertwiningIntegral]
    have hfun : (fun x : AdeleRing (𝓞 F) F => φ s ((adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 x * g))
        = fun x => ∑ i, c i s * ψ i s ((adelicWeyl (𝓞 F) F)⁻¹ * unipotentGL2 x * g) :=
      funext (fun x => hsum s _)
    rw [hfun, integral_finsetSum _ (fun i _ => (hint i).const_mul (c i s))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact integral_const_mul _ _

  intro k hkf hka
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ =>
    (((hcd i).continuous.tendsto (1 / 2 : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {s : ℂ | 1 / 2 < s.re}))).mul (hflat i k hkf hka))
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine hlim.congr' ?_
  refine eventually_nhdsWithin_of_forall (fun s hs => ?_)
  beta_reduce
  rw [hM s hs k, hM s hs 1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring
/-! ### The general family row (SET-AF116)

The four rows above assume a **flat** family. This one drops that: for a family that is only
`IsArchKFinite` (with the smoothness and holomorphy hypotheses), the same vanishing holds for `k` in the
maximal compact at an arbitrary finite set. The pin's `ConstFromConstK` block supplies the product
identity, and the flat reduction is the `of_flat_family` row above. -/

theorem tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family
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
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    ∀ g : AdelicGL2 (𝓞 F) F,
      Tendsto (fun s : ℂ => (s - 1 / 2) *
          (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) g
            - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hU

  have hN : ∀ v : HeightOneSpectrum (𝓞 F), (1 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
    intro v
    have h1 : 1 < Ideal.absNorm v.asIdeal := by
      rw [Nat.one_lt_iff_ne_zero_and_ne_one]
      exact ⟨by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot,
        by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top⟩
    exact_mod_cast h1
  have hNC : ∀ v : HeightOneSpectrum (𝓞 F), (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ≠ 0 := fun v => by
    exact_mod_cast (lt_trans zero_lt_one (hN v)).ne'
  have h1u : IsUnitaryChar (𝓞 F) F (1 : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) := fun x => by simp
  have hO0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2an : ∀ x : ℂ, AnalyticAt ℂ (fun s : ℂ => 2 * s) x := fun x => analyticAt_const.mul analyticAt_id
  have h21an : ∀ x : ℂ, AnalyticAt ℂ (fun s : ℂ => 2 * s + 1) x := fun x =>
    (h2an x).add analyticAt_const
  let FS : Finset (HeightOneSpectrum (𝓞 F)) → ℂ → ℂ := fun S w =>
    ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))
  have hFSdiff : ∀ S, Differentiable ℂ (FS S) := by
    intro S w
    show DifferentiableAt ℂ (fun w : ℂ => ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))) w
    refine DifferentiableAt.fun_finsetProd (fun v _ => ?_)
    exact (differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow (Or.inl (hNC v)))
  have hFSan : ∀ S (x : ℂ), AnalyticAt ℂ (FS S) x := fun S x => (hFSdiff S).analyticAt x
  have hFSne : ∀ S (w : ℂ), 0 < w.re → FS S w ≠ 0 := by
    intro S w hw
    show (∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))) ≠ 0
    refine Finset.prod_ne_zero_iff.mpr (fun v _ => ?_)
    have hpos : 0 < Ideal.absNorm v.asIdeal := by exact_mod_cast (lt_trans zero_lt_one (hN v))
    have hlt : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (hN v) (by linarith)
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨Rζ, hRζd, hRζ1, hRζeq, -⟩ :=
    NumberField.exists_differentiable_eq_sub_one_mul_dedekindZeta_and_apply_neg_two_mul_add_one_eq_zero F
  have hRζan : ∀ x : ℂ, AnalyticAt ℂ Rζ x := fun x => hRζd.analyticAt x
  let ζc : ℂ → ℂ := fun w => Rζ w / (w - 1)
  have hζc_eq : ∀ w : ℂ, 1 < w.re → ζc w = NumberField.dedekindZeta F w := by
    intro w hw
    have hw1 : w - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hw; norm_num at hw
    simp only [ζc, hRζeq w hw]
    field_simp
  have hζcan : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ ζc w := fun w hw =>
    (hRζan w).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw)
  have hζcne : ∀ w : ℂ, 1 < w.re → ζc w ≠ 0 := fun w hw => by
    rw [hζc_eq w hw]; exact NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F hw
  have hpartial : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (w : ℂ), 1 < w.re →
      NumberField.dedekindZeta F w * FS S w ≠ 0 ∧
      (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
          (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-w))) = (NumberField.dedekindZeta F w * FS S w)⁻¹ := by
    intro S w hw
    have hFSw : FS S w ≠ 0 := hFSne S w (by linarith)
    have hζ : NumberField.dedekindZeta F w ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F hw
    have hne : NumberField.dedekindZeta F w * FS S w ≠ 0 := mul_ne_zero hζ hFSw
    refine ⟨hne, ?_⟩
    have hall := NumberField.ZetaEuler.hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta F w hw
    set f : HeightOneSpectrum (𝓞 F) → ℂ := fun v => (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹
      with hf_def
    obtain ⟨hmul1, -, -⟩ :=
      NumberField.ZetaEuler.multipliable_differentiableOn_tprod_ne_zero_eulerProduct_of_norm_le_one
      F S (fun _ => 1) (fun _ => by simp)
    have hm : Multipliable (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} => f v.1) := by
      simpa only [hf_def, one_mul] using hmul1 w hw
    have hb : HasProd (f ∘ (↑) : ((↑S : Set (HeightOneSpectrum (𝓞 F)))ᶜ : Set _) → ℂ)
        (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, f v.1) := hm.hasProd
    have hS := Finset.hasProd S f
    have hfull := hS.mul_compl hb
    have hall' : HasProd f (NumberField.dedekindZeta F w) := hall
    have huniq := hall'.unique hfull
    have hprodS : ∏ b ∈ S, f b = (FS S w)⁻¹ := by
      simp only [hf_def, Finset.prod_inv_distrib]
      rfl
    have hval : (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, f v.1) =
        NumberField.dedekindZeta F w * FS S w := by
      rw [hprodS] at huniq
      field_simp at huniq
      exact huniq.symm
    have hcompl : HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} =>
        (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹)
        (NumberField.dedekindZeta F w * FS S w) := by
      rw [← hval]; exact hm.hasProd
    exact (RankinSelberg.EulerUnfold.hasProd_of_hasProd_inv _ hne hcompl).tprod_eq
  obtain ⟨T, ϖ₁, hϖ₁, R, hRmero, hRdiff, hRid⟩ :=
    AutomorphicForm.exists_meromorphicOn_partialEulerProduct_mul_weylIntertwiningIntegral_eq_mul
      F hα 1 1 h1u h1u φ hφ hφK hφf hφjc hφhol 1
  have hloc : ∀ (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ),
      ((NumberField.TateGlobal.localChar (1 * 1⁻¹ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) v u : ℂˣ) : ℂ) = 1 := by
    intro v u
    simp [NumberField.TateGlobal.localChar]
  simp only [hloc, one_mul] at hRid
  have hRan : ∀ x : ℂ, 0 < x.re → AnalyticAt ℂ R x := fun x hx => hRdiff.analyticAt (hO0.mem_nhds hx)
  have hM1 : ∀ s : ℂ, 1 / 2 < s.re →
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1 =
        (NumberField.dedekindZeta F (2 * s) * FS T (2 * s)) *
          ((NumberField.dedekindZeta F (2 * s + 1) * FS T (2 * s + 1))⁻¹ * R s) := by
    intro s hs
    have h2s : 1 < (2 * s).re := by simp; linarith
    have h2s1 : 1 < (2 * s + 1).re := by simp; linarith
    obtain ⟨hA, hP2s⟩ := hpartial T (2 * s) h2s
    obtain ⟨hB, hP2s1⟩ := hpartial T (2 * s + 1) h2s1
    have hid := hRid s hs
    rw [hP2s, hP2s1] at hid
    rw [← hid, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  let J : ℂ → ℂ := fun s => Rζ (2 * s) / 2 * FS T (2 * s) / (ζc (2 * s + 1) * FS T (2 * s + 1)) * R s
  have hJeq : ∀ s : ℂ, 1 / 2 < s.re →
      J s = (s - 1 / 2) * weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1 := by
    intro s hs
    have h2s : 1 < (2 * s).re := by simp; linarith
    have h2s1 : 1 < (2 * s + 1).re := by simp; linarith
    have hz : NumberField.dedekindZeta F (2 * s) ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F h2s
    have hz1 : NumberField.dedekindZeta F (2 * s + 1) ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F h2s1
    have hf1 : FS T (2 * s + 1) ≠ 0 := hFSne T _ (by linarith)
    have hf2 : FS T (2 * s) ≠ 0 := hFSne T _ (by linarith)
    have hR2s : Rζ (2 * s) = (2 * s - 1) * NumberField.dedekindZeta F (2 * s) := hRζeq _ h2s
    rw [hM1 s hs]
    simp only [J, hζc_eq _ h2s1, hR2s]
    field_simp
  have hx : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hre2 : 1 < (2 * (1 / 2 : ℂ) + 1).re := by norm_num
  have h2ne : (2 * (1 / 2 : ℂ) + 1) ≠ 1 := by norm_num
  have hJan : AnalyticAt ℂ J (1 / 2) := by
    have hRζ2 : AnalyticAt ℂ (fun s : ℂ => Rζ (2 * s)) (1 / 2) := (hRζan _).comp_of_eq (h2an _) rfl
    have hFS2 : AnalyticAt ℂ (fun s : ℂ => FS T (2 * s)) (1 / 2) := (hFSan T _).comp_of_eq (h2an _) rfl
    have hFS21 : AnalyticAt ℂ (fun s : ℂ => FS T (2 * s + 1)) (1 / 2) := (hFSan T _).comp_of_eq (h21an _) rfl
    have hζ21 : AnalyticAt ℂ (fun s : ℂ => ζc (2 * s + 1)) (1 / 2) := (hζcan _ h2ne).comp_of_eq (h21an _) rfl
    exact (((hRζ2.div analyticAt_const two_ne_zero).mul hFS2).div (hζ21.mul hFS21)
      (mul_ne_zero (hζcne _ hre2) (hFSne T _ (by norm_num)))).mul (hRan _ hx)
  set κ : ℂ := J (1 / 2) with hκ
  have hT1lim : Tendsto (fun s : ℂ => (s - 1 / 2) *
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1)
      (𝓝[U] (1 / 2 : ℂ)) (𝓝 κ) :=
    (hJan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall (fun s hs => hJeq s hs))

  have hK :=
    AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact
      F hα φ hφ hφK hφf hφjc hφhol
  have hTR : ∀ s : ℂ, IsInducedSection (𝓞 F) F (etaFst 1 α hα (-s)) (etaSnd 1 α hα (-s))
      (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s)) := fun s =>
    AutomorphicForm.isInducedSection_etaFst_etaSnd_neg_weylIntertwiningIntegral F hα 1 1 s (φ s) (hφ s)

  intro g
  obtain ⟨b, k, hb, hkf, hka, rfl⟩ := AutomorphicForm.exists_mem_adelicBorel_mul_eq F g

  let f : ℂ → ℂ := fun s =>
    ((etaFst 1 α hα (-s) (borelDiagFst (⟨b, hb⟩ : ↥(adelicBorel (𝓞 F) F))) : ℂˣ) : ℂ)
      * ((etaSnd 1 α hα (-s) (borelDiagSnd (⟨b, hb⟩ : ↥(adelicBorel (𝓞 F) F))) : ℂˣ) : ℂ)
  have hfb : ∀ s : ℂ, weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) (b * k)
      = f s * weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k := by
    intro s
    exact hTR s b hb k
  set A₁ : ℝ := ((α (borelDiagFst (⟨b, hb⟩ : ↥(adelicBorel (𝓞 F) F))) : ℝˣ) : ℝ) with hA₁
  set A₂ : ℝ := ((α (borelDiagSnd (⟨b, hb⟩ : ↥(adelicBorel (𝓞 F) F))) : ℝˣ) : ℝ) with hA₂
  have hA₁pos : 0 < A₁ := hα _
  have hA₂pos : 0 < A₂ := hα _
  have hfeq : ∀ s : ℂ, f s = ((A₁ : ℂ)) ^ (-s + 1 / 2) * ((A₂ : ℂ)) ^ (-(-s + 1 / 2)) := by
    intro s
    simp only [f, etaFst_apply, etaSnd_apply, MonoidHom.one_apply, one_mul,
      cpowChar_apply_val, hA₁, hA₂]
  have hfcont : Continuous f := by
    have : f = fun s : ℂ => ((A₁ : ℂ)) ^ (-s + 1 / 2) * ((A₂ : ℂ)) ^ (-(-s + 1 / 2)) := funext hfeq
    rw [this]
    refine Continuous.mul ?_ ?_
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hA₁pos.ne'))
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hA₂pos.ne'))
  have hf12 : f (1 / 2) = 1 := by
    rw [hfeq]
    have e : (-(1 / 2 : ℂ) + 1 / 2) = 0 := by ring
    rw [e, neg_zero, Complex.cpow_zero, Complex.cpow_zero, one_mul]
  have hTf : Tendsto f (𝓝[U] (1 / 2 : ℂ)) (𝓝 1) := by
    have := (hfcont.tendsto (1 / 2 : ℂ)).mono_left (nhdsWithin_le_nhds (s := U))
    rwa [hf12] at this

  have hlim1 := hTf.mul (hK k hkf hka)
  have hlim2 := (hTf.sub_const 1).mul hT1lim
  rw [mul_zero] at hlim1
  rw [sub_self, zero_mul] at hlim2
  have hsum := hlim1.add hlim2
  rw [add_zero] at hsum
  refine hsum.congr (fun s => ?_)
  rw [hfb s]
  ring

end AutomorphicForm

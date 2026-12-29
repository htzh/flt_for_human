/-
The partial Euler product times the Weyl intertwining integral, at `s = 1/2`.

For a family `φ` of induced sections that is only `IsArchKFinite` (plus `IsKfSmooth`, joint continuity
and holomorphy), the product of the outside-`S` Euler factors of `ζ(2s)` with the Weyl intertwining
integral of `φ s` has a limit as `s → 1/2` along `Re s > 1/2`, for every `g`; and the limit is nonzero
whenever `φ(1/2)` is nonnegative on the finite-integral row-isometry points and does not vanish there.

Two mechanisms meet: the Weyl integral's own `(s - 1/2)`-regularisation (already in the port:
`tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family` and
the positivity bound `exists_pos_eventually_le_re_sub_one_half_mul_…`), and the meromorphic continuation
of the Euler product times the integral at `1/2`. The pin's own engine is the local
`constPos` bookkeeping that turns the product into a single limit.

## The rows

* `AutomorphicForm.exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family` — 304 pin `S_` lines.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family.lean>

## Port deltas

* **Imported, not restated.** The pin's `LocintFromConstPos.hasProd_of_hasProd_inv` (`S_:36–43`, used at
  `S_:175`) is already public in the port as
  `AutomorphicForm.RankinSelberg.EulerUnfold.hasProd_of_hasProd_inv`
  (`RankinSelbergEulerProduct.lean:977`): byte-identical body, the port's namespace. This module imports
  it and writes no `LocintFromConstPos` block (a second declaration of that name is forbidden). The
  headline is the pin's `solution` (`S_:47`) verbatim; only its `sorry` body is replaced by the pin's
  proof (`S_:75–304`).
* **Names moved into `NumberField.ZetaEuler` (proof terms only — no statement is touched).** The port's
  homes of the pin's three `NumberField.…` Dedekind-zeta calls:
  `NumberField.multipliable_differentiableOn_tprod_ne_zero_eulerProduct_of_norm_le_one` (`S_:153`) →
  `NumberField.ZetaEuler.…`; `NumberField.hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta` (`S_:150`)
  → `NumberField.ZetaEuler.…`; `NumberField.dedekindZeta_ne_zero_of_one_lt_re` (`S_:132`, `:139`,
  `:147`, `:210`, `:212`, `:253`) → `NumberField.ZetaEuler.…`. The `tprod` step at `S_:175` names the
  import above.
* **Not carried: the pin's dead `hhalf` (`S_:89–93`).** The `NeBot` instance for
  `𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2)` is bound and never consumed anywhere in the pin's proof; carrying
  it verbatim prints a deprecation warning for `Complex.closure_setOf_lt_re`, and this module has to be
  silent. Its removal changes no goal.
* **Not carried: the pin's prelude walls.** `P2M.Util`'s `p2m_*` macros and the pin's
  `attribute [-instance]` / `attribute [-simp]` blocks (`S_:21–26`), as in every sibling transcript.

spec-pin: Theorems/Thm_AutomorphicForm_exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.ConstantTerm
public import FLTForHuman.AutomorphicForm.Adelic.EulerProductMeromorphic
public import FLTForHuman.AutomorphicForm.Adelic.FactorizableTestFn
public import FLTForHuman.AutomorphicForm.Adelic.LsXi
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergEulerProduct
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningIntegralBound
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningTendstoMaximalCompact
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.Set
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicHaar.GeneralLinear
public import FLTForHuman.NumberTheory.LSeries.DedekindZetaEuler
public import FLTForHuman.NumberTheory.LSeries.DedekindZetaEulerProduct
public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.RegularizedZeta
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar Filter Topology
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

namespace AutomorphicForm

theorem exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family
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
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S →
      ∃ ρ : ℂ,
      (∀ g : AdelicGL2 (𝓞 F) F,
        Tendsto (fun s : ℂ =>
            (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
                (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s)))) *
              weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) g)
          (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 ρ)) ∧
      ((∀ k : AdelicGL2 (𝓞 F) F, glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
          0 ≤ (φ (1 / 2) k).re ∧ (φ (1 / 2) k).im = 0) →
        (∃ k : AdelicGL2 (𝓞 F) F, glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F ∧
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) ∧
          φ (1 / 2) k ≠ 0) →
        ρ ≠ 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F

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

  have hRζne : ∀ w : ℂ, 1 < w.re → Rζ w ≠ 0 := by
    intro w hw
    have hw1 : w - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hw; norm_num at hw
    rw [hRζeq w hw]
    exact mul_ne_zero hw1 (NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F hw)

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

  have hC1 :=
    AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol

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
  have hT1 : Tendsto (fun s : ℂ => (s - 1 / 2) *
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1)
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 κ) :=
    (hJan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall (fun s hs => hJeq s hs))

  have hTg : ∀ g : AdelicGL2 (𝓞 F) F, Tendsto (fun s : ℂ => (s - 1 / 2) *
      weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) g)
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 κ) := by
    intro g
    have h := (hC1 g).add hT1
    rw [zero_add] at h
    refine h.congr (fun s => ?_)
    ring

  refine ⟨∅, fun S _ => ?_⟩
  let Q : ℂ → ℂ := fun s => 2 / (Rζ (2 * s) * FS S (2 * s))
  have hQeq : ∀ s : ℂ, 1 / 2 < s.re →
      (∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
          (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s)))) = Q s * (s - 1 / 2) := by
    intro s hs
    have h2s : 1 < (2 * s).re := by simp; linarith
    obtain ⟨hA, hP⟩ := hpartial S (2 * s) h2s
    have hz : NumberField.dedekindZeta F (2 * s) ≠ 0 :=
      NumberField.ZetaEuler.dedekindZeta_ne_zero_of_one_lt_re F h2s
    have hf : FS S (2 * s) ≠ 0 := hFSne S _ (by linarith)
    have h2s1 : (2 * s - 1) ≠ 0 := by
      intro h
      have : s.re = 1 / 2 := by
        have := congrArg Complex.re h; simp at this; linarith
      linarith
    rw [hP]
    simp only [Q, hRζeq _ h2s]
    field_simp
  have hQan : AnalyticAt ℂ Q (1 / 2) := by
    have hRζ2 : AnalyticAt ℂ (fun s : ℂ => Rζ (2 * s)) (1 / 2) := (hRζan _).comp_of_eq (h2an _) rfl
    have hFS2 : AnalyticAt ℂ (fun s : ℂ => FS S (2 * s)) (1 / 2) := (hFSan S _).comp_of_eq (h2an _) rfl
    refine analyticAt_const.div (hRζ2.mul hFS2) (mul_ne_zero ?_ (hFSne S _ (by norm_num)))
    have e : (2 : ℂ) * (1 / 2) = 1 := by norm_num
    rw [e]; exact hRζ1
  have hQne : Q (1 / 2) ≠ 0 := by
    have e : (2 : ℂ) * (1 / 2) = 1 := by norm_num
    simp only [Q, e]
    exact div_ne_zero two_ne_zero (mul_ne_zero hRζ1 (hFSne S 1 (by norm_num)))
  refine ⟨Q (1 / 2) * κ, fun g => ?_, fun hpos hex => ?_⟩
  ·
    have hTQ : Tendsto Q (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 (Q (1 / 2))) :=
      hQan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ((hTQ.mul (hTg g)).congr' ?_)
    refine eventually_nhdsWithin_of_forall (fun s hs => ?_)
    beta_reduce
    rw [hQeq s hs]
    ring
  ·
    obtain ⟨δ, hδ, hev⟩ :=
      AutomorphicForm.exists_pos_eventually_le_re_sub_one_half_mul_weylIntertwiningIntegral_one_of_nonneg_of_isArchKFinite_family
        F hα φ hφ hφK hφf hφjc hφhol hpos hex

    have hray : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 / 2 : ℝ)) (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝 (1 / 2 : ℝ)) (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.tendsto _
        have e : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
        rw [e] at this
        exact this.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall (fun σ hσ => ?_)
        show (1 / 2 : ℝ) < (σ : ℂ).re
        simpa using hσ
    have hreal : Tendsto (fun σ : ℝ => (((σ : ℂ) - 1 / 2) *
        weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ (σ : ℂ)) 1).re)
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 κ.re) :=
      (Complex.continuous_re.tendsto κ).comp (hT1.comp hray)
    have hκre : δ ≤ κ.re := ge_of_tendsto hreal hev
    have hκ0 : κ ≠ 0 := by
      intro h; rw [h] at hκre; simp at hκre; linarith
    exact mul_ne_zero hQne hκ0

end AutomorphicForm

/-
  The Rankin–Selberg `L`-function: meromorphic continuation, its pole at `s = 1`, and its Euler
    product.

    A Hecke eigensystem that is arithmetically a genuine cusp form has a meromorphic continuation of
    `∑_v`-free product to a half-plane, with a simple pole at `s = 1` (meromorphic order `-1`), analytic
    on the real interval `(1, ∞)`, and equal on a right half-plane to the `S`-cut Euler product of the
    local factors.  The second row removes the dependence on the particular `S`: one finite set `S₁`
    works for every larger `S`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean` and `P2M/Sol/S_AutomorphicForm_exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean`.
  `Theorems/Thm_AutomorphicForm_exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean` and `P2M/Sol/S_AutomorphicForm_exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean`.

  ## Port deltas

  * `open scoped Topology` is added at file level: v4.34 makes `𝓝` a `scoped[Topology] notation`
    (`Mathlib/Topology/Defs/Filter.lean`), which the pin's `open Topology` (`S_`-file `:40`/`:31`)
    no longer activates.  `open scoped Classical` is the pin's own file-level device, needed by the
    *statement* of `hasProd_subtype_notMem_of_subset`: `T \ S` on a `Finset` is `SDiff (Finset β)`,
    i.e. it needs a `DecidableEq` instance in the statement.
  * `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` (drift table), one site in `pole_of_pole0`.
  * `pole0_of_rsrep_gen` (pin `S_`-file `:315`) has the *statement of the first row*; it is therefore
    proved by `exact` at the row and moved after it (the pin declares it before its `solution`).
  * The pin's `attribute [-instance]`/`attribute [-simp]` blocks, its `open Deep.NTSupply` and its
    `set_option`/`maxHeartbeats` lines are build hygiene and are not transcribed.
  * The pin's outer `P2MW.S_<label>` wrapper namespace is dropped (port convention); the inner
    `RS10P`/`RS10B`/`RS40M` blocks keep the pin's names, and `RS40S_rsRep_simple` sits at the root
    as in the pin (the pin states it directly in `P2MW.S_…`).

  spec-pin: Theorems/Thm_AutomorphicForm_exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean
  spec-pin: Theorems/Thm_AutomorphicForm_exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.CarrierPins
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SmoothRealization
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.GenuineRealization
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.Set
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.RowIsometry
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonIntegral
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergQuotientIntegral
public import FLTForHuman.AutomorphicForm.Adelic.ConstantTerm
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwining
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.FactorizableTestFn
public import FLTForHuman.AutomorphicForm.Adelic.InducedSection
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.ArchKFinite
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicHaar.GeneralLinear
public import FLTForHuman.NumberTheory.AdelicHaar.Adele
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite
public import FLTForHuman.LanglandsTunnell.RankinSelberg.Euler
public import FLTForHuman.RepTheory.LocalLanglands.UnramifiedWhittaker
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.IsotypicConstituentDetermination
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SatakeConsequence
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergTestDataProduct
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent AutomorphicForm.SmoothCusp
open scoped NNReal

attribute [local instance] NumberField.AdelicHaar.glBorel

noncomputable section

namespace RankinSelbergMeromorphic

end RankinSelbergMeromorphic

-- The pin's file-level `open scoped Classical`: the `T \ S` of `hasProd_subtype_notMem_of_subset`
-- needs a `DecidableEq` instance in the *statement*.
open scoped Classical

-- v4.34 drift: the pin's `open Topology` gets `𝓝` from `Topology.Defs.Filter`'s
-- `scoped[Topology] notation "𝓝" => nhds`, which v4.34 requires `open scoped Topology` to activate.
open scoped Topology

/-! ## The pin's `RS10P` block

The positivity of the modulus character on the idele class group: this is the `hα` hypothesis of
the product row, stated at the pin's `RS10P.modulus_pos` (pin `:51`). -/

namespace RS10P

variable {K : Type} [Field K] [NumberField K]

theorem modulus_pos (t : (AdeleRing (𝓞 K) K)ˣ) :
    0 < ((((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 K) K))).toHomUnits t : ℝˣ) : ℝ) := by
  show 0 < ((distribHaarChar (AdeleRing (𝓞 K) K) t : ℝ≥0) : ℝ)
  exact NNReal.coe_pos.2 (distribHaarChar_pos)

end RS10P

/-! ## The pin's `RS40S` engine

The shell surgery: from the product row's test-data package, the quotient
`Λ = A(z - 1/2) / ((z - 1) · C · J(z - 1/2) · ζi(z - 1/2))` in normal form has a simple pole at
`1`, is analytic on `(1, ∞)` and equals the `S`-cut Euler product on a right half-plane (pin `:59`,
231 lines). -/

theorem RS40S_rsRep_simple
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.toRawCentral R)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) R.centralChar V)
    (hRV : R.toFun ∈ V ⊓ levelInvariantSubmodule K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.level ⊓ archCutSubmodule K tys) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ¬ v.asIdeal ∣ Θ.level ∧ v ∉ R.exceptionalSet) ∧
      ∃ σ₀ : ℝ, ∃ Λ : ℂ → ℂ,
        (∃ a : ℝ, a < 1 ∧ MeromorphicOn Λ {s : ℂ | a < s.re}) ∧
        meromorphicOrderAt Λ 1 = -1 ∧
        (∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ)) ∧
        ∀ s : ℂ, σ₀ < s.re →
          HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
            ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹
                (Θ.a v.1) (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹) (Λ s) := by
  obtain ⟨S, f, φ, w, e₁, e₂, a, σ₀, C, 𝓕, A, L, ζi, hS, -, -, -, -, -, -, -, -, -, ha, hσ₀, hC,
    hA, hAI, hA0, hJ, hJpos, hζ, hζne, hζpos, hL, hprod⟩ :=
    AutomorphicForm.RankinSelberg.exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self K RS10P.modulus_pos c u d₁ d₂ T hc hd₁ hd hcov Θ R hR tys V hV hRV

  set J : ℂ → ℂ := fun s : ℂ => RankinSelberg.sPartIntegral K S
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K))
      (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) (rightConv K R.toFun f) (φ s) w e₁ e₂
    with hJdef
  set U : Set ℂ := {z : ℂ | a + 1 / 2 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hshift : ∀ z ∈ U, z - 1 / 2 ∈ {s : ℂ | a < s.re} := by
    intro z hz
    have hz' : a + 1 / 2 < z.re := hz
    show a < (z - 1 / 2).re
    have : (z - 1 / 2 : ℂ).re = z.re - 1 / 2 := by simp
    rw [this]; linarith
  have hmaps : Set.MapsTo (fun z : ℂ => z - 1 / 2) U {s : ℂ | a < s.re} := fun z hz => hshift z hz
  have hsub : AnalyticOnNhd ℂ (fun z : ℂ => z - 1 / 2) Set.univ :=
    (analyticOnNhd_id).sub analyticOnNhd_const

  set g : ℂ → ℂ := fun z => A (z - 1 / 2) with hg
  set k : ℂ → ℂ := fun z => C * J (z - 1 / 2) * ζi (z - 1 / 2) with hk
  set h : ℂ → ℂ := fun z => (z - 1) * k z with hh
  have hAsh : AnalyticOnNhd ℂ (fun z : ℂ => A (z - 1 / 2)) U := hA.comp (hsub.mono (Set.subset_univ _)) hmaps
  have hJsh : AnalyticOnNhd ℂ (fun z : ℂ => J (z - 1 / 2)) U := hJ.comp (hsub.mono (Set.subset_univ _)) hmaps
  have hζsh : AnalyticOnNhd ℂ (fun z : ℂ => ζi (z - 1 / 2)) U := hζ.comp (hsub.mono (Set.subset_univ _)) hmaps
  have hgan : AnalyticOnNhd ℂ g U := hAsh
  have hkan : AnalyticOnNhd ℂ k U := fun z hz =>
    (analyticAt_const.mul (hJsh z hz)).mul (hζsh z hz)
  have hhan : AnalyticOnNhd ℂ h U := fun z hz =>
    ((analyticAt_id.sub analyticAt_const).mul (hkan z hz))

  have hkreal : ∀ σ : ℝ, a + 1 / 2 < σ → k σ ≠ 0 := by
    intro σ hσ
    have h1 : a < σ - 1 / 2 := by linarith
    have e : ((σ - 1 / 2 : ℝ) : ℂ) = (σ : ℂ) - 1 / 2 := by push_cast; ring
    obtain ⟨-, hJre⟩ := hJpos (σ - 1 / 2) h1
    obtain ⟨-, hζre⟩ := hζpos (σ - 1 / 2) h1
    rw [e] at hJre hζre
    have hJne : J ((σ : ℂ) - 1 / 2) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.zero_re] at this
      exact hJre.ne' this
    have hζne' : ζi ((σ : ℂ) - 1 / 2) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.zero_re] at this
      exact hζre.ne' this
    simp only [hk]
    exact mul_ne_zero (mul_ne_zero hC hJne) hζne'

  set M : ℂ → ℂ := fun z => g z / h z with hM
  have hMmero : MeromorphicOn M U := fun z hz => ((hgan z hz).meromorphicAt).div ((hhan z hz).meromorphicAt)
  set Λ : ℂ → ℂ := toMeromorphicNFOn M U with hΛ
  have hΛNF : MeromorphicNFOn Λ U := meromorphicNFOn_toMeromorphicNFOn M U
  have hΛmero : MeromorphicOn Λ U := hΛNF.meromorphicOn
  have hΛM : ∀ z ∈ U, Λ =ᶠ[𝓝[≠] z] M := fun z hz =>
    (hMmero.toMeromorphicNFOn_eq_self_on_nhdsNE hz)

  have hone : (1 : ℂ) ∈ U := by
    show a + 1 / 2 < (1 : ℂ).re
    simp only [Complex.one_re]; linarith
  have htwo : (2 : ℂ) ∈ U := by
    show a + 1 / 2 < (2 : ℂ).re
    norm_num; linarith
  have hUconn : IsPreconnected U := (convex_halfSpace_re_gt (a + 1 / 2)).isPreconnected
  have hk1 : k 1 ≠ 0 := by
    have := hkreal 1 (by linarith)
    simpa using this
  have hh2 : h 2 ≠ 0 := by
    have hk2 := hkreal 2 (by linarith)
    have : h 2 = (2 - 1) * k ((2 : ℝ) : ℂ) := by simp [hh]
    rw [this]
    exact mul_ne_zero (by norm_num) hk2

  have hh_ne : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, h w ≠ 0 := by
    intro z hz
    rcases (hhan z hz).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      have hzero := hhan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz h0
      exact hh2 (hzero htwo)
    · exact hne

  have hMeq : M = g * h⁻¹ := by
    funext z; simp [hM, div_eq_mul_inv]
  have hordM : ∀ z ∈ U, meromorphicOrderAt M z = meromorphicOrderAt g z - meromorphicOrderAt h z := by
    intro z hz
    rw [hMeq, meromorphicOrderAt_mul (hgan z hz).meromorphicAt (hhan z hz).meromorphicAt.inv,
      meromorphicOrderAt_inv, sub_eq_add_neg]
  have hordΛ : ∀ z ∈ U, meromorphicOrderAt Λ z = meromorphicOrderAt M z := fun z hz =>
    meromorphicOrderAt_congr (hΛM z hz)

  have ord0 : ∀ {F : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ F z → F z ≠ 0 → meromorphicOrderAt F z = 0 := by
    intro F z hF hFz
    rw [hF.meromorphicOrderAt_eq, hF.analyticOrderAt_eq_zero.mpr hFz]
    rfl

  have hg1 : g 1 ≠ 0 := by
    have : g 1 = A (1 / 2) := by simp [hg]; norm_num
    rw [this]
    exact hA0
  have hl1 : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => z - 1) z := fun z => by
    exact ((analyticAt_id (𝕜 := ℂ) (z := z)).sub (analyticAt_const (v := (1 : ℂ))))
  have hordh1 : meromorphicOrderAt h 1 = 1 := by
    have hlin : meromorphicOrderAt (fun z : ℂ => z - 1) 1 = (1 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hl1 1).meromorphicAt]
      exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun z => by simp⟩
    show meromorphicOrderAt ((fun z : ℂ => z - 1) * k) 1 = 1
    rw [meromorphicOrderAt_mul (hl1 1).meromorphicAt (hkan 1 hone).meromorphicAt,
      hlin, ord0 (hkan 1 hone) hk1, add_zero]
    rfl
  have hord : meromorphicOrderAt Λ 1 = -1 := by
    rw [hordΛ 1 hone, hordM 1 hone, ord0 (hgan 1 hone) hg1, hordh1]
    decide

  have han : ∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ) := by
    intro σ hσ
    have hσU : (σ : ℂ) ∈ U := by
      show a + 1 / 2 < (σ : ℂ).re
      simp; linarith
    have hhσ : h σ ≠ 0 := by
      have hkσ := hkreal σ (by linarith)
      show ((σ : ℂ) - 1) * k σ ≠ 0
      refine mul_ne_zero ?_ hkσ
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith

    have hordσ : 0 ≤ meromorphicOrderAt Λ σ := by
      rw [hordΛ σ hσU, hordM σ hσU, ord0 (hhan σ hσU) hhσ, sub_zero]
      exact (hgan σ hσU).meromorphicOrderAt_nonneg
    exact ((hΛNF hσU).meromorphicOrderAt_nonneg_iff_analyticAt).mp hordσ

  have hprodΛ : ∀ z : ℂ, σ₀ + 1 / 2 < z.re →
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹
            (Θ.a v.1) (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-z)))⁻¹) (Λ z) := by
    intro z hz
    have hzU : z ∈ U := by
      show a + 1 / 2 < z.re
      linarith

    have hV : ∀ᶠ w in 𝓝 z, σ₀ + 1 / 2 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    have key : ∀ w : ℂ, σ₀ + 1 / 2 < w.re → h w ≠ 0 → M w = L (w - 1 / 2) := by
      intro w hw hhw
      have hws : σ₀ < (w - 1 / 2).re := by
        have : (w - 1 / 2 : ℂ).re = w.re - 1 / 2 := by simp
        rw [this]; linarith
      have hws' : 1 / 2 < (w - 1 / 2).re := lt_trans hσ₀ hws
      obtain ⟨-, hI⟩ := hprod (w - 1 / 2) hws
      have hAw := hAI (w - 1 / 2) hws'
      have hgw : g w = h w * L (w - 1 / 2) := by
        show A (w - 1 / 2) = (w - 1) * (C * J (w - 1 / 2) * ζi (w - 1 / 2)) * L (w - 1 / 2)
        rw [hAw, hI]
        simp only [hJdef]
        ring
      show g w / h w = L (w - 1 / 2)
      rw [hgw, mul_div_cancel_left₀ _ hhw]
    have hMG : M =ᶠ[𝓝[≠] z] fun w => L (w - 1 / 2) := by
      filter_upwards [hh_ne z hzU, hV.filter_mono nhdsWithin_le_nhds] with w h1 h2
      exact key w h2 h1
    have hGan : AnalyticAt ℂ (fun w => L (w - 1 / 2)) z := by
      refine (hL _ ?_).comp (hsub z trivial)
      show σ₀ < (z - 1 / 2).re
      have : (z - 1 / 2 : ℂ).re = z.re - 1 / 2 := by simp
      rw [this]; linarith
    have hΛG : Λ =ᶠ[𝓝[≠] z] fun w => L (w - 1 / 2) := (hΛM z hzU).trans hMG
    have hΛz : Λ z = L (z - 1 / 2) :=
      (((hΛNF hzU).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hGan.meromorphicNFAt).mp hΛG).eq_of_nhds
    obtain ⟨hP, -⟩ := hprod (z - 1 / 2) (by
      have : (z - 1 / 2 : ℂ).re = z.re - 1 / 2 := by simp
      rw [this]; linarith)
    simp only [sub_add_cancel] at hP
    rw [hΛz]
    exact hP
  refine ⟨S, hS, σ₀ + 1 / 2, Λ, ⟨a + 1 / 2, by linarith, hΛmero⟩, hord, han, hprodΛ⟩

/-! ## The pin's `RS10B` block

The two local-factor identities of the Euler polynomial and the `pole0` dictionary (pin `:290`,
`:297`, `:315`). -/

namespace RS10B

variable {K : Type} [Field K] [NumberField K]

open Polynomial

theorem eval_rsEulerPoly_self_inv_mul (a b N : ℂ) (hb : b ≠ 0) (hN : N ≠ 0) :
    (LanglandsTunnell.RankinSelberg.rsEulerPoly (a / b) b⁻¹ a b 0).eval N⁻¹ * (b * N ^ 4) =
      (N - 1) ^ 2 * (b * N ^ 2 - (a ^ 2 - 2 * b) * N + b) := by
  simp only [LanglandsTunnell.RankinSelberg.rsEulerPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp
  ring

theorem eval_rsEulerPoly_self_inv_ne_zero (a b N : ℂ) (hN : N ≠ 0) (hN1 : N ≠ 1)
    (hgen : a ^ 2 ≠ b * (N + 2 + N⁻¹)) :
    (LanglandsTunnell.RankinSelberg.rsEulerPoly (a / b) b⁻¹ a b 0).eval N⁻¹ ≠ 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [LanglandsTunnell.RankinSelberg.rsEulerPoly]
  intro h
  have key := eval_rsEulerPoly_self_inv_mul a b N hb hN
  rw [h, zero_mul] at key
  have h2 : (N - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hN1)
  have h3 : b * N ^ 2 - (a ^ 2 - 2 * b) * N + b = 0 := by
    rcases mul_eq_zero.mp key.symm with h | h
    · exact absurd h h2
    · exact h
  apply hgen
  field_simp
  linear_combination -h3

end RS10B

/-! ## The pin's `RS40M` block

The `S₁ ⊇ S` transfer: the local factors outside `S` are nonvanishing on a half-plane, so the
enlarged product differs from `Λ` by a finite nonvanishing factor (pin `:29`–`:192`). -/

namespace RS40M

variable {K : Type} [Field K] [NumberField K]

open Polynomial Filter Topology

abbrev locPoly (Θ : HeckeEigensystem K ℂ) (v : HeightOneSpectrum (𝓞 K)) : ℂ[X] :=
  LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v / Θ.b v) (Θ.b v)⁻¹ (Θ.a v) (Θ.b v) 0

abbrev locEval (Θ : HeckeEigensystem K ℂ) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  (locPoly Θ v).eval (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))

theorem absNorm_ne_zero (v : HeightOneSpectrum (𝓞 K)) : Ideal.absNorm v.asIdeal ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot

theorem two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 := absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

theorem rsEulerPoly_coeff_zero {R : Type*} [CommRing R] (a b e₁ e₂ e₃ : R) :
    (LanglandsTunnell.RankinSelberg.rsEulerPoly a b e₁ e₂ e₃).coeff 0 = 1 := by
  simp [LanglandsTunnell.RankinSelberg.rsEulerPoly, coeff_one, coeff_X, coeff_C, coeff_X_pow]

theorem exists_forall_eval_cpow_neg_ne_zero (P : ℂ[X]) (hP : P.coeff 0 = 1) (N : ℕ) (hN : 2 ≤ N) :
    ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → P.eval (((N : ℕ) : ℂ) ^ (-s)) ≠ 0 := by
  have h0 : P.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero]; exact hP
  have hcont : ContinuousAt (fun x : ℂ => P.eval x) 0 := P.continuous.continuousAt
  obtain ⟨δ, hδ, hδP⟩ := (Metric.continuousAt_iff.mp hcont) (1 / 2) (by norm_num)
  have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hNr
  refine ⟨Real.logb N (1 / δ), fun s hs => ?_⟩
  have hsmall : ‖((N : ℕ) : ℂ) ^ (-s)‖ < δ := by
    rw [Complex.norm_natCast_cpow_of_pos (lt_of_lt_of_le (by norm_num) hN), Complex.neg_re]
    calc (N : ℝ) ^ (-s.re) < (N : ℝ) ^ (-Real.logb N (1 / δ)) :=
          Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith)
      _ = δ := by
          rw [Real.rpow_neg hNpos.le, Real.rpow_logb hNpos hNr.ne' (by positivity), one_div, inv_inv]
  intro hzero
  have := hδP (x := ((N : ℕ) : ℂ) ^ (-s)) (by simpa [dist_zero_right] using hsmall)
  rw [hzero, h0, dist_eq_norm] at this
  norm_num at this

theorem differentiable_locEval (Θ : HeckeEigensystem K ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    Differentiable ℂ (locEval Θ v) := by
  have hN : (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_ne_zero v)
  have h : (fun s : ℂ => (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ^ (-s)) =
      fun s => Complex.exp (Complex.log (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) * (-s)) := by
    funext s; rw [Complex.cpow_def_of_ne_zero hN]
  have hd : Differentiable ℂ (fun s : ℂ => (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ^ (-s)) := by
    rw [h]; fun_prop
  exact (locPoly Θ v).differentiable.comp hd

theorem hasProd_subtype_notMem_of_subset {β : Type*} (f : β → ℂ) {S T : Finset β} (hST : S ⊆ T)
    {a : ℂ} (h : HasProd (fun x : {x // x ∉ S} => f x) a) (hf : ∀ b ∈ T \ S, f b ≠ 0) :
    HasProd (fun x : {x // x ∉ T} => f x) (a * ∏ b ∈ T \ S, (f b)⁻¹) := by
  classical

  have h1 : HasProd (({x | x ∉ S} : Set β).mulIndicator f) a :=
    (hasProd_subtype_iff_mulIndicator (s := ({x | x ∉ S} : Set β)) (f := f)).mp h

  have h2 : HasProd (((↑(T \ S) : Set β)).mulIndicator fun x => (f x)⁻¹) (∏ b ∈ T \ S, (f b)⁻¹) :=
    (hasProd_subtype_iff_mulIndicator (s := ((↑(T \ S) : Set β))) (f := fun x => (f x)⁻¹)).mp
      (Finset.hasProd (T \ S) fun x => (f x)⁻¹)
  have h3 := h1.mul h2

  have hpt : (fun x => ({x | x ∉ S} : Set β).mulIndicator f x *
      ((↑(T \ S) : Set β)).mulIndicator (fun x => (f x)⁻¹) x) = ({x | x ∉ T} : Set β).mulIndicator f := by
    funext x
    by_cases hxT : x ∈ T
    · by_cases hxS : x ∈ S
      · have h1' : x ∉ ({x | x ∉ S} : Set β) := fun h => h hxS
        have h2' : x ∉ ((↑(T \ S) : Set β)) := by
          rw [Finset.mem_coe, Finset.mem_sdiff]; exact fun h => h.2 hxS
        have h3' : x ∉ ({x | x ∉ T} : Set β) := fun h => h hxT
        rw [Set.mulIndicator_of_notMem h1', Set.mulIndicator_of_notMem h2', Set.mulIndicator_of_notMem h3',
          one_mul]
      · have h1' : x ∈ ({x | x ∉ S} : Set β) := hxS
        have h2' : x ∈ ((↑(T \ S) : Set β)) := by
          rw [Finset.mem_coe, Finset.mem_sdiff]; exact ⟨hxT, hxS⟩
        have h3' : x ∉ ({x | x ∉ T} : Set β) := fun h => h hxT
        rw [Set.mulIndicator_of_mem h1', Set.mulIndicator_of_mem h2', Set.mulIndicator_of_notMem h3',
          mul_inv_cancel₀ (hf x (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩))]
    · have hxS : x ∉ S := fun h => hxT (hST h)
      have h1' : x ∈ ({x | x ∉ S} : Set β) := hxS
      have h2' : x ∉ ((↑(T \ S) : Set β)) := by
        rw [Finset.mem_coe, Finset.mem_sdiff]; exact fun h => hxT h.1
      have h3' : x ∈ ({x | x ∉ T} : Set β) := hxT
      rw [Set.mulIndicator_of_mem h1', Set.mulIndicator_of_notMem h2', Set.mulIndicator_of_mem h3', mul_one]
  rw [hpt] at h3
  exact (hasProd_subtype_iff_mulIndicator (s := ({x | x ∉ T} : Set β)) (f := f)).mpr h3

end RS40M

theorem AutomorphicForm.exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ σ₀ : ℝ, ∃ Λ : ℂ → ℂ,
      (∃ a : ℝ, a < 1 ∧ MeromorphicOn Λ {s : ℂ | a < s.re}) ∧
      meromorphicOrderAt Λ 1 = -1 ∧
      (∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ)) ∧
      (∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹
              (Θ.a v.1) (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹) (Λ s)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        (LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v / Θ.b v) (Θ.b v)⁻¹ (Θ.a v) (Θ.b v) 0).eval
          ((((Ideal.absNorm v.asIdeal : ℕ) : ℂ))⁻¹) ≠ 0 := by
  obtain ⟨ξ, S₀, tys, V, φ, hV, hφV, hφ0, hiso, hφt⟩ :=
    AutomorphicForm.exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ
  set R := hiso.toRealization hφ0 with hRdef
  have hR : IsGenuineCuspRealizationAt K _ Θ.toRawCentral R := hiso.continuous
  have hRV : R.toFun ∈ V ⊓ levelInvariantSubmodule K _ Θ.level ⊓ archCutSubmodule K tys :=
    ⟨⟨hφV, hiso.level_invariant⟩, hφt⟩
  obtain ⟨S, hgood, σ₀, Λ, hmero, hord, han, hprod⟩ :=
    RS40S_rsRep_simple K c u d₁ d₂ T hc hd₁ hd hcov Θ R hR tys V hV hRV
  refine ⟨S, σ₀, Λ, hmero, hord, han, hprod, fun v hv => ?_⟩
  obtain ⟨hlv, hex⟩ := hgood v hv
  have hgen := AutomorphicForm.SmoothCuspRealizationAt.a_sq_ne_b_mul_of_not_dvd_level_of_not_mem_exceptionalSet K c u d₁ d₂ T hc hd₁ hd hcov Θ R hR v hlv hex
  have hN0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hN1 : Ideal.absNorm v.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  exact RS10B.eval_rsEulerPoly_self_inv_ne_zero _ _ _ (Nat.cast_ne_zero.mpr hN0) (by exact_mod_cast hN1) hgen

namespace RS10B

variable {K : Type} [Field K] [NumberField K]

/-- The pin's `pole0_of_rsrep_gen` (`:315`) is the row above, transcribed here at the pin's name:
its statement is the row's, so the wire row is closed by `exact` at the port copy. -/
theorem pole0_of_rsrep_gen
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ σ₀ : ℝ, ∃ Λ : ℂ → ℂ,
      (∃ a : ℝ, a < 1 ∧ MeromorphicOn Λ {s : ℂ | a < s.re}) ∧
      meromorphicOrderAt Λ 1 = -1 ∧
      (∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ)) ∧
      (∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹
              (Θ.a v.1) (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹) (Λ s)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        (LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v / Θ.b v) (Θ.b v)⁻¹ (Θ.a v) (Θ.b v) 0).eval
          ((((Ideal.absNorm v.asIdeal : ℕ) : ℂ))⁻¹) ≠ 0 :=
  AutomorphicForm.exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self
    K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ

end RS10B

namespace RS40M

variable {K : Type} [Field K] [NumberField K]

open Polynomial Filter Topology

/-- The pin's `pole_of_pole0` (`:122`): one finite `S₁` that works for every larger `S`, by the
`S₁ ⊇ S` transfer over the nonvanishing local factors of a half-plane. -/
theorem pole_of_pole0
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ S₁ : Finset (HeightOneSpectrum (𝓞 K)), ∀ S : Finset (HeightOneSpectrum (𝓞 K)), S₁ ⊆ S →
      ∃ σ₀ : ℝ, ∃ Λ : ℂ → ℂ,
      (∃ a : ℝ, a < 1 ∧ MeromorphicOn Λ {s : ℂ | a < s.re}) ∧
      meromorphicOrderAt Λ 1 = -1 ∧
      (∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ)) ∧
      ∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} => (locEval Θ v.1 s)⁻¹) (Λ s) := by
  obtain ⟨S, σ₀, Λ, ⟨a, ha, hmero⟩, hord, han, hprod, hgen⟩ :=
    AutomorphicForm.exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ
  have hprod' : ∀ s : ℂ, σ₀ < s.re →
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} => (locEval Θ v.1 s)⁻¹) (Λ s) := hprod
  refine ⟨S, fun S' hSS' => ?_⟩

  have hσv : ∀ v : HeightOneSpectrum (𝓞 K), ∃ σv : ℝ, ∀ s : ℂ, σv < s.re → locEval Θ v s ≠ 0 :=
    fun v => exists_forall_eval_cpow_neg_ne_zero (locPoly Θ v) (rsEulerPoly_coeff_zero _ _ _ _ _)
      (Ideal.absNorm v.asIdeal) (two_le_absNorm v)
  choose σv hσv using hσv
  set σ₁ : ℝ := max σ₀ 0 + ∑ v ∈ S' \ S, max (σv v) 0 with hσ₁
  have hσ₁₀ : σ₀ ≤ σ₁ := by
    have : 0 ≤ ∑ v ∈ S' \ S, max (σv v) 0 := Finset.sum_nonneg fun v _ => le_max_right _ _
    rw [hσ₁]; linarith [le_max_left σ₀ 0]
  have hσ₁v : ∀ v ∈ S' \ S, σv v ≤ σ₁ := by
    intro v hv
    have h1 : max (σv v) 0 ≤ ∑ w ∈ S' \ S, max (σv w) 0 :=
      Finset.single_le_sum (f := fun w => max (σv w) 0) (fun w _ => le_max_right _ _) hv
    rw [hσ₁]; linarith [le_max_left (σv v) 0, le_max_right σ₀ 0]

  set Q : ℂ → ℂ := fun s => ∏ v ∈ S' \ S, locEval Θ v s with hQ
  have hQdiff : Differentiable ℂ Q := by
    rw [hQ]; exact Differentiable.fun_finsetProd fun v _ => differentiable_locEval Θ v
  have hQ1 : Q 1 ≠ 0 := by
    rw [hQ]
    refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
    have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have := hgen v hv'
    simpa only [locEval, locPoly, Complex.cpow_neg_one] using this
  refine ⟨σ₁, fun s => Λ s * Q s, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨a, ha, fun x hx => ?_⟩
    exact (hmero x hx).mul (hQdiff.analyticAt x).meromorphicAt
  ·
    have h1U : (1 : ℂ) ∈ {s : ℂ | a < s.re} := by
      simp only [Set.mem_ofPred_eq, Complex.one_re]; exact ha
    have hQan : AnalyticAt ℂ Q 1 := hQdiff.analyticAt 1
    have hordQ : meromorphicOrderAt Q 1 = 0 := by
      rw [hQan.meromorphicOrderAt_eq, (hQan.analyticOrderAt_eq_zero).mpr hQ1]; rfl
    show meromorphicOrderAt (Λ * Q) 1 = -1
    rw [meromorphicOrderAt_mul (hmero 1 h1U) hQan.meromorphicAt, hordQ, add_zero]
    exact hord
  ·
    intro σ hσ
    show AnalyticAt ℂ (fun s => Λ s * Q s) (σ : ℂ)
    exact (han σ hσ).mul (hQdiff.analyticAt _)
  ·
    intro s hs
    have hs₀ : σ₀ < s.re := lt_of_le_of_lt hσ₁₀ hs
    have hne : ∀ v ∈ S' \ S, (locEval Θ v s)⁻¹ ≠ 0 := fun v hv =>
      inv_ne_zero (hσv v s (lt_of_le_of_lt (hσ₁v v hv) hs))
    have key := hasProd_subtype_notMem_of_subset (fun v => (locEval Θ v s)⁻¹) hSS' (hprod' s hs₀) hne
    simp only [inv_inv] at key
    exact key

end RS40M

theorem AutomorphicForm.exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ S₁ : Finset (HeightOneSpectrum (𝓞 K)), ∀ S : Finset (HeightOneSpectrum (𝓞 K)), S₁ ⊆ S →
      ∃ σ₀ : ℝ, ∃ Λ : ℂ → ℂ,
      (∃ a : ℝ, a < 1 ∧ MeromorphicOn Λ {s : ℂ | a < s.re}) ∧
      meromorphicOrderAt Λ 1 = -1 ∧
      (∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ)) ∧
      ∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹
              (Θ.a v.1) (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹) (Λ s) :=
  RS40M.pole_of_pole0 K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ

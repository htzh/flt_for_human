/-
# Public cusp-order dictionary on `X_H(M)`

The cusp at infinity and the `q`-expansion/order dictionary.  These are the
concrete, unconditional forms of the former `ModularCurveBridgeData` fields
`ordDifferential_cuspInfty_of_diffQExp_eq_zero` and `diffQExp_injective`.

`diffQExp_injective` is proved through the line-bundle Sturm-vanishing theorem in
`RiemannSurface/PlaceLineBundles.lean`, not through `CuspFormFirstKind`.
-/
module

public import FLTForHuman.ModularCurve.XH.Curve
public import FLTForHuman.Modular.Series.QExpCalculus
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import FLTForHuman.RiemannSurface.PlaceLineBundles
public import FLTForHuman.ModularCurve.Defs.QAdicPlace
public import FLTForHuman.ModularCurve.Degree.LaurentGlue
public import FLTForHuman.AlgebraicCurve.Defs.KaehlerTranscendental

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open RiemannSurface.LineBundle
open Complex
open scoped Manifold ContDiff Topology ComplexConjugate MatrixGroups ModularForm

namespace ModularCurve

theorem jq_mem_xHFunctionField (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    jq ∈ xHFunctionField M H := by
  have hmem : jqModC ℚ ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) :=
    jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)
  have hmem' : jq ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) := by
    rwa [jqModC_rat] at hmem
  have h := intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) hmem'
  simpa [xHFunctionField, xHFunctionFieldC] using h

/-- `j(q)` base-changed to `X_H(M)` over `ℂ`. -/
noncomputable def cuspJqXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : XH M H :=
  ⟨coeffEmb ℂ jq, coeffEmb_mem_laurentBaseChange ℂ (jq_mem_xHFunctionField M H)⟩

theorem cuspJq_qSeries_order (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (qSeriesBar ℂ (laurentBaseChange ℂ (xHFunctionField M H))
      (cuspJqXH M H)).order = -1 := by
  change (coeffEmb ℂ jq).order = -1
  rw [order_coeffEmb ℂ jq, order_jq]

/-- **The cusp at infinity** on `X_H(M)`: the `q`-adic place of the `q`-expansion
function field. -/
noncomputable def cuspInftyXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Place ℂ (XH M H) :=
  qInftyPlaceBar ℂ (laurentBaseChange ℂ (xHFunctionField M H))
    ⟨cuspJqXH M H, cuspJq_qSeries_order M H⟩

@[simp] theorem cuspInftyXH_toValuationSubring (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (cuspInftyXH M H).toValuationSubring =
      qIntegersBar ℂ (laurentBaseChange ℂ (xHFunctionField M H)) := rfl

theorem diffQExp_ne_zero_of_ne {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ξ : Ω[XH M H⁄ℂ]} (hξ : ξ ≠ 0) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ ≠ 0 := by
  classical
  obtain ⟨t, htr, hfin⟩ := ModularCurve.exists_transcendental_xH M H
  have hD : KaehlerDifferential.D ℂ (XH M H) t ≠ 0 :=
    AlgebraicCurve.D_ne_zero_of_transcendental ℂ (XH M H) ⟨t, htr, hfin⟩ htr
  have hrank : Module.finrank (XH M H) Ω[XH M H⁄ℂ] = 1 :=
    IsCurveOver.finrank_kaehler (K := ℂ) (F := XH M H)
  obtain ⟨f, hf⟩ :=
    (finrank_eq_one_iff_of_nonzero' (KaehlerDifferential.D ℂ (XH M H) t) hD).mp hrank ξ
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hξ
    rw [← hf, hf0, zero_smul]
  have hqEuler_ne : qEuler ℂ (t : LaurentSeries ℂ) ≠ 0 := by
    intro hq0
    have hsupp : ∀ n : ℤ, n ≠ 0 → (t : LaurentSeries ℂ).coeff n = 0 := by
      intro n hn
      have hc := congrArg (fun y : LaurentSeries ℂ => y.coeff n) hq0
      simp only [qEuler_coeff, HahnSeries.coeff_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hn)
    have htconst : (t : LaurentSeries ℂ) =
        algebraMap ℂ (LaurentSeries ℂ) ((t : LaurentSeries ℂ).coeff 0) := by
      rw [algebraMap_laurentSeries_eq_single]
      ext n
      by_cases hn : n = 0
      · subst hn
        simp
      · rw [hsupp n hn, HahnSeries.coeff_single_of_ne hn]
    have ht_eq : t = algebraMap ℂ (XH M H) ((t : LaurentSeries ℂ).coeff 0) := by
      apply Subtype.ext
      rw [IntermediateField.coe_algebraMap_apply]
      exact htconst
    apply htr
    rw [ht_eq]
    exact isAlgebraic_algebraMap _
  intro hzero
  rw [← hf, diffQExp_smul_D] at hzero
  have hfbar : (f : LaurentSeries ℂ) ≠ 0 := fun hfbar => hf0 (Subtype.ext hfbar)
  exact (mul_ne_zero hfbar hqEuler_ne) hzero


theorem diffQExp_injective_all (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Function.Injective (fun ξ : Ω[XH M H⁄ℂ] =>
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ) := by
  intro a b hab
  change diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) a =
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) b at hab
  by_contra hne
  have hzero : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  exact diffQExp_ne_zero_of_ne (sub_ne_zero.mpr hne) hzero

/-- The cusp-order/`diffQExp` bridge: a nonzero differential whose `q`-expansion
vanishes at the cusp has order exceeding `2g - 2` at the cusp place. -/
theorem ordDifferential_cuspInfty_of_diffQExp_eq_zero (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ξ : Ω[XH M H⁄ℂ]} (hξ : ξ ≠ 0)
    (hzero : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ = 0) :
    2 * (AlgebraicCurve.genus ℂ (XH M H) : ℤ) - 2 <
      (cuspInftyXH M H).ordDifferential ξ :=
  absurd hzero (diffQExp_ne_zero_of_ne (M := M) (H := H) hξ)

/-- **`diffQExp` injectivity via Layer 1.**  For a nonzero regular differential
with vanishing `q`-expansion, the cusp bridge puts its order above `2g - 2`, and
`PlaceLineBundles.eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two` forces it to
be zero. -/
theorem diffQExp_injective (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Function.Injective
      (fun θ : FirstKind (XH M H) =>
        diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (θ : Ω[XH M H⁄ℂ])) := by
  intro x y hxy
  have hxy' : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (x : Ω[XH M H⁄ℂ]) = diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (y : Ω[XH M H⁄ℂ]) := hxy
  have hzero : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ])) = 0 := by
    rw [map_sub, hxy', sub_self]
  have hreg : (x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ]) ∈
      regularDifferentials ℂ (XH M H) := sub_mem x.2 y.2
  by_cases h0 : (x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ]) = 0
  · exact Subtype.ext (sub_eq_zero.mp h0)
  · have hgt := ordDifferential_cuspInfty_of_diffQExp_eq_zero (M := M) (H := H) h0 hzero
    have hz := eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two hreg (cuspInftyXH M H) hgt
    exact absurd hz h0

end ModularCurve

end

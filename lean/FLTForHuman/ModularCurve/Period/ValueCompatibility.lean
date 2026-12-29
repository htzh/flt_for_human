/-
# Value compatibility between place evaluation and `realizeOf`

For a complex-place dictionary `D` of a modular function field, a function `x` integral at
`D.pt τ` is read by the place as its realization `realizeOf Γ x τ`.  This module contains the
germ/order mechanism: a presentation of `x` at `τ` as a quotient of two modular forms whose
denominator does not vanish at `τ` gives `D.pt τ` the value `realizeOf Γ x τ`, and the residue
uniqueness for rational places turns this into an equality of `evalAt`.

The geometric presentation lemma `hasPresentationAt_of_mem_toValuationSubring` is proved here:
a function integral at `D.pt τ` is a quotient of two elements of the integral closure of the
modular-forms ring, and each such element is a modular form divided by a power of the
discriminant.  This gives the unconditional `evalAt_eq_realizeOf` and its `Γ_H(M)`
specialization.
-/
module

public import FLTForHuman.ModularCurve.Period.RealizeOfDerivResidue
public import FLTForHuman.AlgebraicCurve.Place.ValueDictionary
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.ModularCurve.X1.FunctionFieldConstExt
public import FLTForHuman.ModularCurve.X1.FunctionFieldFinrankIsAlgClosed
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryPoint
public import FLTForHuman.ModularCurve.Analytic.JqModCIntegral
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
public import FLTForHuman.AlgebraicCurve.Canonical.ValSubringKaehler
public import FLTForHuman.ModularCurve.Period.RealizeOfMeromorphic

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology ModularCurve.ComplexPlaceDictionaryOf

namespace ModularCurve

namespace ComplexPlaceDictionaryOf

/-- The residue of a place is the unique constant agreeing with it: if `f` has value `a` at the
rational place `v`, then `v.evalAt f = a`. -/
theorem evalAt_eq_of_hasValueAt {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : AlgebraicCurve.Place K F) (hv : v.IsRational) {f : F} {a : K}
    (h : v.HasValueAt f a) : v.evalAt f = a := by
  have hf : f ∈ v.toValuationSubring := v.mem_of_hasValueAt h
  apply v.algebraMap_residueField_injective
  rw [v.algebraMap_evalAt hv hf]
  exact (v.hasValueAt_iff_residue hf a).mp h

/-- A meromorphic function which agrees away from `τ` with an analytic function vanishing at `τ`
has positive order at `τ`. -/
private theorem meromorphicOrderAt_pos_of_eventuallyEq_analytic {f g : ℂ → ℂ} {τ : ℂ}
    (hg : AnalyticAt ℂ g τ) (hgτ : g τ = 0) (h : f =ᶠ[𝓝[≠] τ] g) :
    0 < meromorphicOrderAt f τ := by
  have hpos : 0 < meromorphicOrderAt g τ := by
    have htend : Tendsto g (𝓝[≠] τ) (𝓝 0) := by
      have hcont : Tendsto g (𝓝 τ) (𝓝 (g τ)) := hg.continuousAt.tendsto
      rw [hgτ] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    exact (tendsto_zero_iff_meromorphicOrderAt_pos hg.meromorphicAt).mp htend
  rwa [meromorphicOrderAt_congr h]

/-- **Value compatibility from a presentation at `τ`.** If `x` is presented at `τ` by
`g / h` with `h τ ≠ 0`, then the place of the dictionary at `τ` has value `x ↦ g τ / h τ`. -/
private theorem hasValueAt_div_of_qExpansion
    {Γ : Subgroup SL(2, ℤ)} [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) {k : ℤ}
    (g h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) {x : laurentBaseChange ℂ F₀}
    (hτ : (h : ℍ → ℂ) τ ≠ 0)
    (hxh : (x : LaurentSeries ℂ) *
        ((qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)) :
    (D.pt τ).HasValueAt x (g τ / h τ) := by
  set c : ℂ := g τ / h τ with hcdef
  by_cases hzero : x = algebraMap ℂ (laurentBaseChange ℂ F₀) c
  · rw [hzero, AlgebraicCurve.Place.hasValueAt_iff]
    simp
  · have hy_ne : x - algebraMap ℂ (laurentBaseChange ℂ F₀) c ≠ 0 := sub_ne_zero.mpr hzero
    apply (D.pt τ).hasValueAt_iff_ord_pos hzero |>.mpr
    have hh_ne : h ≠ 0 := fun h0 => hτ (by rw [h0]; rfl)
    have hpres : ∀ᶠ z in 𝓝[≠] ((τ : ℍ) : ℂ),
        ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.rz Γ x z =
          (g : ℍ → ℂ) (ofComplex z) / (h : ℍ → ℂ) (ofComplex z) := by
      filter_upwards [UnramifiedGamma.eventually_ne_zero_ofComplex h hh_ne τ] with z hz
      exact ModularCurve.realizeOf_eq_div Γ hT.out g h (x : LaurentSeries ℂ) hxh
        (ofComplex z) hz
    have hsplit :
        ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.rz Γ
            (x - algebraMap ℂ (laurentBaseChange ℂ F₀) c) =ᶠ[𝓝[≠] ((τ : ℍ) : ℂ)]
          fun z : ℂ => (g : ℍ → ℂ) (ofComplex z) / (h : ℍ → ℂ) (ofComplex z) - c := by
      filter_upwards
        [ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.rz_sub (Γ := Γ) (F₀ := F₀)
            x (algebraMap ℂ (laurentBaseChange ℂ F₀) c) τ,
          ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.rz_algebraMap (Γ := Γ) (F₀ := F₀)
            c τ,
          hpres] with z hsub hconst hquot
      rw [hsub, hquot, hconst]
    have hgan : AnalyticAt ℂ (fun z : ℂ => (g : ℍ → ℂ) (ofComplex z)) (τ : ℂ) :=
      UnramifiedGamma.analyticAt_comp_ofComplex g τ
    have hhan : AnalyticAt ℂ (fun z : ℂ => (h : ℍ → ℂ) (ofComplex z)) (τ : ℂ) :=
      UnramifiedGamma.analyticAt_comp_ofComplex h τ
    have hhτ : (fun z : ℂ => (h : ℍ → ℂ) (ofComplex z)) (τ : ℂ) ≠ 0 := by
      simpa [ofComplex_apply] using hτ
    have hGan : AnalyticAt ℂ
        (fun z : ℂ => (g : ℍ → ℂ) (ofComplex z) / (h : ℍ → ℂ) (ofComplex z) - c) (τ : ℂ) :=
      (hgan.div hhan hhτ).sub analyticAt_const
    have hGτ : (fun z : ℂ => (g : ℍ → ℂ) (ofComplex z) / (h : ℍ → ℂ) (ofComplex z) - c)
        (τ : ℂ) = 0 := by
      simp only [ofComplex_apply]
      rw [hcdef]
      ring
    have hpos_mer : 0 < meromorphicOrderAt
        (ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.rz Γ
          (x - algebraMap ℂ (laurentBaseChange ℂ F₀) c)) (τ : ℂ) :=
      meromorphicOrderAt_pos_of_eventuallyEq_analytic hGan hGτ hsplit
    have hord := D.meromorphicOrderAt_realizeOf τ
      (x - algebraMap ℂ (laurentBaseChange ℂ F₀) c) hy_ne
    have hord' : (0 : WithTop ℤ) <
        (((D.ramification τ : ℤ) * (D.pt τ).ord
          (x - algebraMap ℂ (laurentBaseChange ℂ F₀) c) : ℤ) : WithTop ℤ) := by
      rw [← hord]
      exact hpos_mer
    have hposInt : (0 : ℤ) < (D.ramification τ : ℤ) * (D.pt τ).ord
        (x - algebraMap ℂ (laurentBaseChange ℂ F₀) c) := WithTop.coe_pos.mp hord'
    have hram : (0 : ℤ) < (D.ramification τ : ℤ) := by
      exact_mod_cast D.ramification_pos τ
    by_contra hle
    push Not at hle
    have hnonpos : (D.ramification τ : ℤ) * (D.pt τ).ord
        (x - algebraMap ℂ (laurentBaseChange ℂ F₀) c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hram.le hle
    exact (lt_irrefl 0 (lt_of_lt_of_le hposInt hnonpos))

/-- A presentation of `x` at `τ`: `x` is the ratio of two `Γ`-modular forms of a common weight
whose denominator does not vanish at `τ`. -/
def HasPresentationAt (Γ : Subgroup SL(2, ℤ)) (x : LaurentSeries ℂ) (τ : ℍ) : Prop :=
  ∃ (k : ℤ) (g h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k),
    (h : ℍ → ℂ) τ ≠ 0 ∧
      x * ((qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
        ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)

/-- **Value compatibility from a presentation at `τ`**, in terms of `realizeOf`. -/
theorem hasValueAt_of_hasPresentationAt
    {Γ : Subgroup SL(2, ℤ)} [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) {x : laurentBaseChange ℂ F₀}
    (hpres : HasPresentationAt Γ (x : LaurentSeries ℂ) τ) :
    (D.pt τ).HasValueAt x (realizeOf Γ (x : LaurentSeries ℂ) τ) := by
  obtain ⟨k, g, h, hτ, hxh⟩ := hpres
  have hc : realizeOf Γ (x : LaurentSeries ℂ) τ = g τ / h τ :=
    ModularCurve.realizeOf_eq_div Γ hT.out g h (x : LaurentSeries ℂ) hxh τ hτ
  rw [hc]
  exact hasValueAt_div_of_qExpansion D τ g h hτ hxh

/-- **Value compatibility from a presentation at `τ`**: for a rational place, the residue map
reads a presented function as its quotient value. -/
theorem evalAt_eq_realizeOf_of_hasPresentationAt
    {Γ : Subgroup SL(2, ℤ)} [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) (hrat : (D.pt τ).IsRational)
    {x : laurentBaseChange ℂ F₀}
    (hpres : HasPresentationAt Γ (x : LaurentSeries ℂ) τ) :
    (D.pt τ).evalAt x = realizeOf Γ (x : LaurentSeries ℂ) τ :=
  evalAt_eq_of_hasValueAt (D.pt τ) hrat (hasValueAt_of_hasPresentationAt D τ hpres)

/-- The function field of `q`-expansion ratios over `ℂ` is a one-variable function field over
`ℂ`. -/
theorem isFunctionField_laurentBaseChange_of_fact
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)] :
    AlgebraicCurve.IsFunctionField ℂ (laurentBaseChange ℂ F₀) := by
  classical
  have hEq : F₀ = qExpFunctionFieldC ℚ Γ := hF₀.out
  subst hEq
  let y : laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ) :=
    ⟨ModularCurve.jqModC ℂ, ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange ℂ Γ⟩
  have hy : (y : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl
  exact ⟨y, ModularCurve.transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
    ℂ Γ hT.out y hy⟩

/-- A non-zero realization at `τ` already carries a presentation at `τ`: this is the non-else
branch of the defining choice of `realizeOf`. -/
theorem hasPresentationAt_of_realizeOf_ne_zero
    {Γ : Subgroup SL(2, ℤ)} (τ : ℍ) {x : LaurentSeries ℂ}
    (hnz : realizeOf Γ x τ ≠ 0) :
    HasPresentationAt Γ x τ := by
  by_contra hcon
  have hnot : ¬ ∃ p : (k : ℤ) ×
      (ModularForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ) k ×
        ModularForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ) k),
      (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
        x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
          ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rintro ⟨⟨k, g, h⟩, hτ, hxh⟩
    exact hcon ⟨k, g, h, hτ, hxh⟩
  exact hnz (realizeOf_of_not Γ x τ hnot)

/-- **Value compatibility where the realization does not vanish.** -/
theorem evalAt_eq_realizeOf_of_realizeOf_ne_zero
    {Γ : Subgroup SL(2, ℤ)} [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) (hrat : (D.pt τ).IsRational)
    {x : laurentBaseChange ℂ F₀}
    (hnz : realizeOf Γ (x : LaurentSeries ℂ) τ ≠ 0) :
    (D.pt τ).evalAt x = realizeOf Γ (x : LaurentSeries ℂ) τ :=
  evalAt_eq_realizeOf_of_hasPresentationAt D τ hrat
    (hasPresentationAt_of_realizeOf_ne_zero τ hnz)

/-- `q`-expansion of a product of two modular forms is the product of the `q`-expansions. -/
private theorem qL_form_mul
    {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) {a b : ℤ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) a)
    (g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) b) :
    IntegralGammaAux.qL ((f.mul g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (a + b)) : ℍ → ℂ) =
      IntegralGammaAux.qL (f : ℍ → ℂ) * IntegralGammaAux.qL (g : ℍ → ℂ) := by
  simpa only [UnramifiedGamma.qL, IntegralGammaAux.qL] using
    (UnramifiedGamma.qL_mul (Γ := Γ) hT f g)

/-- Changing the weight of a modular form does not change its `q`-expansion. -/
private theorem qL_form_mcast {Γ : Subgroup (GL (Fin 2) ℝ)} {a b : ℤ}
    (h : a = b) (f : ModularForm Γ a) :
    IntegralGammaAux.qL ((ModularForm.mcast h f : ModularForm Γ b) : ℍ → ℂ) =
      IntegralGammaAux.qL (f : ℍ → ℂ) := by
  rw [IntegralGammaAux.qL, IntegralGammaAux.qL, ModularForm.coe_mcast]

/-- The `q`-expansion of a power of the restricted discriminant is the power of the discriminant `q`-expansion. -/
private theorem qL_discriminant_pow
    {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) (m : ℕ) :
    IntegralGammaAux.qL
        (((IntegralGammaAux.Δ₀ Γ).pow m :
          ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (↑m * 12)) : ℍ → ℂ) =
      (IntegralGammaAux.qL ModularForm.discriminant) ^ m := by
  rw [IntegralGammaAux.qL, IntegralGammaAux.qL,
    ModularForm.qExpansion_pow one_pos (IntegralGammaAux.one_mem_strictPeriods Γ hT),
    IntegralGammaAux.coe_Δ₀, PowerSeries.coe_pow]

/-- An element of the integral closure of the modular-forms ring is bounded at every finite point. -/
private theorem bounded_of_mem_B
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    (j : CF Γ) [hj : Fact ((j : LaurentSeries ℂ) = jqModC ℂ)]
    {b : CF Γ} (hb : b ∈ B Γ j) (τ : ℍ) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] τ)
      (fun z : ℍ => ‖realizeOf Γ (b : LaurentSeries ℂ) z‖) := by
  classical
  haveI : Nonempty (ComplexPlaceDictionaryOf Γ (qExpFunctionFieldC ℚ Γ)) :=
    exists_complexPlaceDictionaryOf Γ hT.out (qExpFunctionFieldC ℚ Γ) rfl
  let D : ComplexPlaceDictionaryOf Γ (qExpFunctionFieldC ℚ Γ) := Classical.arbitrary _
  have hJ : j ∈ (D.pt τ).toValuationSubring := by
    rw [D.mem_pt_iff τ j]
    simpa only [hj.out] using
      (isBoundedUnder_realizeOf_jqModC (Γ := Γ) (τ := τ))
  have hBmem : b ∈ (D.pt τ).toValuationSubring := by
    have h := forall_algebraMap_B_mem Γ j hJ ⟨b, hb⟩
    simpa only [algebraMap_B_apply] using h
  exact (D.mem_pt_iff τ b).mp hBmem

/-- A ratio of modular forms bounded at every point of `ℍ` is a modular form divided by a power of the discriminant. -/
private theorem exists_div_discriminant_of_ratio_bounded
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    {k : ℤ} {g h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k} (hh : h ≠ 0)
    (hb : ∀ τ : ℍ, IsBoundedUnder (· ≤ ·) (𝓝[≠] τ)
      (fun z : ℍ => ‖g z / h z‖)) :
    ∃ (m : ℕ) (F : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) ((m : ℤ) * 12)),
      IntegralGammaAux.qL (g : ℍ → ℂ) / IntegralGammaAux.qL (h : ℍ → ℂ) =
        IntegralGammaAux.qL (F : ℍ → ℂ) /
          (IntegralGammaAux.qL ModularForm.discriminant) ^ m := by
  classical
  obtain ⟨F0, hF0, hF⟩ := IntegralGammaAux.exists_F₀ Γ g h hh hb
  obtain ⟨m, hm⟩ := IntegralFiniteIndex.exists_forall_cuspOrder_le Γ h
  let F : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) ((m : ℤ) * 12) :=
    IntegralFiniteIndex.liftForm Γ g h hh F0 hF0 hF m hm
  refine ⟨m, F, ?_⟩
  have hq := IntegralFiniteIndex.qL_liftForm_mul Γ hT g h hh F0 hF0 hF m hm
  have hh_ne : IntegralGammaAux.qL (h : ℍ → ℂ) ≠ 0 :=
    IntegralGammaAux.qL_ne_zero Γ hT h hh
  have hd_ne : IntegralGammaAux.qL ModularForm.discriminant ≠ 0 :=
    IntegralGammaAux.qL_discriminant_ne_zero
  rw [div_eq_div_iff hh_ne (pow_ne_zero m hd_ne)]
  rw [← hq]

/-- Every element of the integral closure is a modular form divided by a power of the discriminant. -/
private theorem exists_qExpansion_div_discriminant_of_mem_B
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    (j : CF Γ) [hj : Fact ((j : LaurentSeries ℂ) = jqModC ℂ)]
    {b : CF Γ} (hb : b ∈ B Γ j) :
    ∃ (m : ℕ) (F : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) ((m : ℤ) * 12)),
      (b : LaurentSeries ℂ) =
        IntegralGammaAux.qL (F : ℍ → ℂ) /
          (IntegralGammaAux.qL ModularForm.discriminant) ^ m := by
  classical
  let P : UnramifiedGamma.Pres Γ (b : LaurentSeries ℂ) := UnramifiedGamma.pres hT.out b
  have hratio : ∀ τ : ℍ, IsBoundedUnder (· ≤ ·) (𝓝[≠] τ)
      (fun z : ℍ => ‖(P.g : ℍ → ℂ) z / (P.h : ℍ → ℂ) z‖) := by
    intro τ
    have hbd := bounded_of_mem_B (Γ := Γ) j hb τ
    have heq : (fun w : ℍ => realizeOf Γ (b : LaurentSeries ℂ) w) =ᶠ[𝓝[≠] τ]
        fun w : ℍ => (P.g : ℍ → ℂ) w / (P.h : ℍ → ℂ) w := by
      simpa only [ComplexPlaceDictionaryOf.RealizeDerivOfAux.realizeOf_eq_realizeG] using
        (UnramifiedGamma.realize_eventuallyEq' hT.out P τ)
    have hle : (fun z : ℍ => ‖(P.g : ℍ → ℂ) z / (P.h : ℍ → ℂ) z‖) ≤ᶠ[𝓝[≠] τ]
        fun z : ℍ => ‖realizeOf Γ (b : LaurentSeries ℂ) z‖ := by
      filter_upwards [heq] with w hw
      rw [hw]
    exact hbd.mono_le hle
  obtain ⟨m, F, hF⟩ :=
    exists_div_discriminant_of_ratio_bounded (Γ := Γ) hT.out P.h_ne hratio
  refine ⟨m, F, ?_⟩
  have hh_ne : IntegralGammaAux.qL (P.h : ℍ → ℂ) ≠ 0 :=
    IntegralGammaAux.qL_ne_zero Γ hT.out P.h P.h_ne
  have hbdiv : (b : LaurentSeries ℂ) =
      IntegralGammaAux.qL (P.g : ℍ → ℂ) / IntegralGammaAux.qL (P.h : ℍ → ℂ) := by
    rw [eq_div_iff hh_ne]
    simpa only [UnramifiedGamma.qL, IntegralGammaAux.qL] using P.eq
  rw [hbdiv, hF]

/-- A function integral at a place has a quotient presentation over the integral closure with denominator a unit at the place. -/
private theorem exists_B_mul_eq_of_mem_toValuationSubring
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    (j : CF Γ) [hj : Fact ((j : LaurentSeries ℂ) = jqModC ℂ)]
    (D : ComplexPlaceDictionaryOf Γ (qExpFunctionFieldC ℚ Γ)) (τ : ℍ)
    (hBfun : ∀ r : B Γ j, algebraMap (B Γ j) (CF Γ) r ∈ (D.pt τ).toValuationSubring)
    {x : CF Γ} (hx : x ∈ (D.pt τ).toValuationSubring) :
    ∃ (b s : B Γ j), s ∉ AlgebraicCurve.Place.center (B Γ j) (D.pt τ) hBfun ∧
      x * algebraMap (B Γ j) (CF Γ) s = algebraMap (B Γ j) (CF Γ) b := by
  classical
  let v : IsDedekindDomain.HeightOneSpectrum (B Γ j) :=
    AlgebraicCurve.Place.centerHeightOneSpectrum (B Γ j) (D.pt τ) hBfun
  have hv_eq : (D.pt τ).toValuationSubring =
      IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime (CF Γ) v :=
    AlgebraicCurve.Place.toValuationSubring_eq_of_forall_mem (D.pt τ) hBfun
  have hx' : x ∈ IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime (CF Γ) v := by
    rw [← hv_eq]
    exact hx
  have hval : v.valuation (CF Γ) x ≤ 1 :=
    (Valuation.mem_valuationSubring_iff (v := v.valuation (CF Γ)) x).mp
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_le_valuation (K := CF Γ) v hx')
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := CF Γ) v x hval
  let d0 : B Γ j := d
  have hEqIdeal : v.asIdeal = AlgebraicCurve.Place.center (B Γ j) (D.pt τ) hBfun := by
    dsimp only [v]
    exact AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal (w := D.pt τ) hBfun
  have hd0 : d0 ∉ AlgebraicCurve.Place.center (B Γ j) (D.pt τ) hBfun := by
    rw [← hEqIdeal]
    exact d.2
  refine ⟨n, d0, hd0, ?_⟩
  simpa only [d0] using hnd

/-- The numerator of a presentation whose denominator is a unit at the place does not vanish at `τ`. -/
private theorem eval_ne_zero_of_mem_B_notMem_center
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    (j : CF Γ) [hj : Fact ((j : LaurentSeries ℂ) = jqModC ℂ)]
    (D : ComplexPlaceDictionaryOf Γ (qExpFunctionFieldC ℚ Γ)) (τ : ℍ)
    (hBfun : ∀ r : B Γ j, algebraMap (B Γ j) (CF Γ) r ∈ (D.pt τ).toValuationSubring)
    {s : B Γ j} (hsnot : s ∉ AlgebraicCurve.Place.center (B Γ j) (D.pt τ) hBfun)
    {m : ℕ} {F : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) ((m : ℤ) * 12)}
    (hrepr : ((s : CF Γ) : LaurentSeries ℂ) =
      IntegralGammaAux.qL (F : ℍ → ℂ) /
        (IntegralGammaAux.qL ModularForm.discriminant) ^ m) :
    (F : ℍ → ℂ) τ ≠ 0 := by
  classical
  have hsB_ne : s ≠ 0 := fun hzero => hsnot (hzero ▸ Ideal.zero_mem _)
  have hsCF_ne : (s : CF Γ) ≠ 0 := by
    intro hzero
    apply hsB_ne
    apply IsFractionRing.injective (B Γ j) (CF Γ)
    simpa only [algebraMap_B_apply, map_zero] using hzero
  have hnonneg : 0 ≤ (D.pt τ).ord (s : CF Γ) := by
    have h := AlgebraicCurve.Place.ord_nonneg_of_mem (D.pt τ) (hBfun s)
    simpa only [algebraMap_B_apply] using h
  have hord_s : (D.pt τ).ord (s : CF Γ) = 0 := by
    have hiff := AlgebraicCurve.Place.mem_center_iff_ord_pos (D.pt τ) hBfun hsB_ne
    have hnotpos : ¬ 0 < (D.pt τ).ord (s : CF Γ) := by
      intro hpos
      apply hsnot
      rw [hiff]
      simpa only [algebraMap_B_apply] using hpos
    omega
  let H : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) ((m : ℤ) * 12) :=
    (IntegralGammaAux.Δ₀ Γ).pow m
  have hH_qL : IntegralGammaAux.qL (H : ℍ → ℂ) =
      (IntegralGammaAux.qL ModularForm.discriminant) ^ m :=
    qL_discriminant_pow (Γ := Γ) hT.out m
  have hH_ne : ∀ z : ℍ, (H : ℍ → ℂ) z ≠ 0 := by
    intro z
    simp only [H, ModularForm.coe_pow, IntegralGammaAux.coe_Δ₀, Pi.pow_apply]
    exact pow_ne_zero m (ModularForm.discriminant_ne_zero z)
  have hs_div : ∀ w : ℍ, realizeOf Γ ((s : CF Γ) : LaurentSeries ℂ) w =
      (F : ℍ → ℂ) w / (H : ℍ → ℂ) w := by
    intro w
    apply ModularCurve.realizeOf_eq_div Γ hT.out F H ((s : CF Γ) : LaurentSeries ℂ)
    · change ((s : CF Γ) : LaurentSeries ℂ) * IntegralGammaAux.qL (H : ℍ → ℂ) =
        IntegralGammaAux.qL (F : ℍ → ℂ)
      rw [hrepr, hH_qL]
      exact div_mul_cancel₀ _ (pow_ne_zero m IntegralGammaAux.qL_discriminant_ne_zero)
    · exact hH_ne w
  have hmero := D.meromorphicOrderAt_realizeOf τ (s : CF Γ) hsCF_ne
  have hratio_eq : (fun z : ℂ => realizeOf Γ ((s : CF Γ) : LaurentSeries ℂ) (ofComplex z)) =
      fun z : ℂ => (F : ℍ → ℂ) (ofComplex z) / (H : ℍ → ℂ) (ofComplex z) := by
    funext z
    exact hs_div (ofComplex z)
  have hrat_ord : meromorphicOrderAt
      (fun z : ℂ => (F : ℍ → ℂ) (ofComplex z) / (H : ℍ → ℂ) (ofComplex z)) (τ : ℂ) = 0 := by
    rw [← hratio_eq, hmero]
    simp [hord_s]
  have hF_an : AnalyticAt ℂ (fun z : ℂ => (F : ℍ → ℂ) (ofComplex z)) (τ : ℂ) :=
    UnramifiedGamma.analyticAt_comp_ofComplex F τ
  have hH_an : AnalyticAt ℂ (fun z : ℂ => (H : ℍ → ℂ) (ofComplex z)) (τ : ℂ) :=
    UnramifiedGamma.analyticAt_comp_ofComplex H τ
  have hHτ : (fun z : ℂ => (H : ℍ → ℂ) (ofComplex z)) (τ : ℂ) ≠ 0 := by
    simpa only [ofComplex_apply] using hH_ne τ
  have hratio_an : AnalyticAt ℂ
      (fun z : ℂ => (F : ℍ → ℂ) (ofComplex z) / (H : ℍ → ℂ) (ofComplex z)) (τ : ℂ) :=
    hF_an.div hH_an hHτ
  obtain ⟨c, hc_ne, hc_lim⟩ :=
    tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hratio_an.meromorphicAt hrat_ord
  have hval_lim : Tendsto
      (fun z : ℂ => (F : ℍ → ℂ) (ofComplex z) / (H : ℍ → ℂ) (ofComplex z))
      (𝓝[≠] (τ : ℂ)) (𝓝 ((F : ℍ → ℂ) τ / (H : ℍ → ℂ) τ)) := by
    have hle_nhds : 𝓝[≠] (τ : ℂ) ≤ 𝓝 (τ : ℂ) := nhdsWithin_le_nhds
    have hcont := hratio_an.continuousAt.tendsto.mono_left hle_nhds
    simpa only [ofComplex_apply] using hcont
  have hval_ne : (F : ℍ → ℂ) τ / (H : ℍ → ℂ) τ ≠ 0 := by
    intro hzero
    exact hc_ne (by
      have heq : c = (F : ℍ → ℂ) τ / (H : ℍ → ℂ) τ :=
        tendsto_nhds_unique hc_lim hval_lim
      rw [heq, hzero])
  intro hzero
  exact hval_ne (by simp [hzero])

/-- **The remaining value-presentation input.**  A function integral at the place `D.pt τ`
has a presentation there with a denominator non-vanishing at `τ`. -/
theorem hasPresentationAt_of_mem_toValuationSubring
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) {x : laurentBaseChange ℂ F₀}
    (hx : x ∈ (D.pt τ).toValuationSubring) :
    HasPresentationAt Γ (x : LaurentSeries ℂ) τ := by
  classical
  have hEq : F₀ = qExpFunctionFieldC ℚ Γ := hF₀.out
  subst hEq
  let j : CF Γ := ⟨jqModC ℂ, DegKDeuring.jqModC_mem_laurentBaseChange ℂ Γ⟩
  haveI hj : Fact ((j : LaurentSeries ℂ) = jqModC ℂ) := ⟨rfl⟩
  have hJ : j ∈ (D.pt τ).toValuationSubring := jX_mem_pt Γ j D τ
  have hBfun : ∀ r : B Γ j, algebraMap (B Γ j) (CF Γ) r ∈ (D.pt τ).toValuationSubring := by
    intro r
    exact forall_algebraMap_B_mem Γ j hJ r
  obtain ⟨b, s, hsnot, hnd⟩ :=
    exists_B_mul_eq_of_mem_toValuationSubring (Γ := Γ) j D τ hBfun hx
  have hsB_ne : s ≠ 0 := fun hzero => hsnot (hzero ▸ Ideal.zero_mem _)
  have hsCF_ne : (s : CF Γ) ≠ 0 := by
    intro hzero
    apply hsB_ne
    apply IsFractionRing.injective (B Γ j) (CF Γ)
    simpa only [algebraMap_B_apply, map_zero] using hzero
  have hsLS_ne : ((s : CF Γ) : LaurentSeries ℂ) ≠ 0 := fun hzero =>
    hsCF_ne (Subtype.ext hzero)
  have hx_eq : (x : LaurentSeries ℂ) =
      (b : LaurentSeries ℂ) * (((s : CF Γ) : LaurentSeries ℂ))⁻¹ := by
    have hmul : (x : CF Γ) * (s : CF Γ) = (b : CF Γ) := by
      simpa only [algebraMap_B_apply] using hnd
    have hmulLS : (x : LaurentSeries ℂ) * ((s : CF Γ) : LaurentSeries ℂ) =
        (b : LaurentSeries ℂ) := by
      simpa using congrArg Subtype.val hmul
    calc
      (x : LaurentSeries ℂ)
          = ((x : LaurentSeries ℂ) * ((s : CF Γ) : LaurentSeries ℂ)) *
              (((s : CF Γ) : LaurentSeries ℂ))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hsLS_ne, mul_one]
      _ = (b : LaurentSeries ℂ) * (((s : CF Γ) : LaurentSeries ℂ))⁻¹ := by rw [hmulLS]
  obtain ⟨m_b, F_b, hbrepr⟩ :=
    exists_qExpansion_div_discriminant_of_mem_B (Γ := Γ) j b.2
  obtain ⟨m_s, F_s, hsrepr⟩ :=
    exists_qExpansion_div_discriminant_of_mem_B (Γ := Γ) j s.2
  have hFsτ : (F_s : ℍ → ℂ) τ ≠ 0 :=
    eval_ne_zero_of_mem_B_notMem_center (Γ := Γ) j D τ hBfun hsnot hsrepr
  let k : ℤ := ((m_b : ℤ) * 12) + ((m_s : ℤ) * 12)
  let g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k :=
    (F_b.mul ((IntegralGammaAux.Δ₀ Γ).pow m_s)).mcast rfl
  let h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k :=
    (F_s.mul ((IntegralGammaAux.Δ₀ Γ).pow m_b)).mcast (by ring)
  have hqg : IntegralGammaAux.qL (g : ℍ → ℂ) =
      IntegralGammaAux.qL (F_b : ℍ → ℂ) *
        (IntegralGammaAux.qL ModularForm.discriminant) ^ m_s := by
    dsimp only [g]
    rw [qL_form_mcast, qL_form_mul hT.out, qL_discriminant_pow (Γ := Γ) hT.out m_s]
  have hqh : IntegralGammaAux.qL (h : ℍ → ℂ) =
      IntegralGammaAux.qL (F_s : ℍ → ℂ) *
        (IntegralGammaAux.qL ModularForm.discriminant) ^ m_b := by
    dsimp only [h]
    rw [qL_form_mcast, qL_form_mul hT.out, qL_discriminant_pow (Γ := Γ) hT.out m_b]
  have hFs_ne : IntegralGammaAux.qL (F_s : ℍ → ℂ) ≠ 0 := by
    intro h0
    have hs0' : ((s : CF Γ) : LaurentSeries ℂ) = 0 := by
      rw [hsrepr, h0, zero_div]
    exact hsLS_ne hs0'
  have hpres : (x : LaurentSeries ℂ) * IntegralGammaAux.qL (h : ℍ → ℂ) =
      IntegralGammaAux.qL (g : ℍ → ℂ) := by
    rw [hqg, hqh, hx_eq, hbrepr, hsrepr]
    have hQ_ne : IntegralGammaAux.qL ModularForm.discriminant ≠ 0 :=
      IntegralGammaAux.qL_discriminant_ne_zero
    field_simp [hQ_ne, hFs_ne]
  have hhτ : (h : ℍ → ℂ) τ ≠ 0 := by
    dsimp only [h]
    rw [ModularForm.coe_mcast, ModularForm.coe_mul]
    simp only [Pi.mul_apply, ModularForm.coe_pow, IntegralGammaAux.coe_Δ₀, Pi.pow_apply]
    exact mul_ne_zero hFsτ (pow_ne_zero m_b (ModularForm.discriminant_ne_zero τ))
  exact ⟨k, g, h, hhτ, hpres⟩


/-- **Value compatibility for the complex-place dictionary.** For every `τ : ℍ` and every
function `x` integral at the place `D.pt τ`, the residue map reads `x` as its realization. -/
theorem evalAt_eq_realizeOf
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [hT : Fact (ModularGroup.T ∈ Γ)]
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) {x : laurentBaseChange ℂ F₀}
    (hx : x ∈ (D.pt τ).toValuationSubring) :
    (D.pt τ).evalAt x = realizeOf Γ (x : LaurentSeries ℂ) τ := by
  have hff : AlgebraicCurve.IsFunctionField ℂ (laurentBaseChange ℂ F₀) :=
    isFunctionField_laurentBaseChange_of_fact (Γ := Γ) (F₀ := F₀)
  haveI := hff
  have hrat : (D.pt τ).IsRational :=
    AlgebraicCurve.Place.isRational_of_isCurveOver (D.pt τ)
  exact evalAt_eq_realizeOf_of_hasPresentationAt D τ hrat
    (hasPresentationAt_of_mem_toValuationSubring D τ hx)

/-- **Value compatibility at `X_H(M)`**: for the `Γ_H(M)`-dictionary every integral function is
read by the place as its realization. -/
theorem evalAt_eq_realizeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (τ : ℍ) {x : laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)}
    (hx : x ∈ (D.pt τ).toValuationSubring) :
    (D.pt τ).evalAt x =
      ModularCurve.realizeOf (CohCarrier.GammaH M H) (x : LaurentSeries ℂ) τ := by
  haveI : Fact (ModularGroup.T ∈ CohCarrier.GammaH M H) :=
    ⟨CohCarrier.translation_mem_GammaH M H⟩
  haveI : Fact (ModularCurve.xHFunctionField M H =
      ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) := ⟨rfl⟩
  haveI : (CohCarrier.GammaH M H).FiniteIndex :=
    (CongruenceSubgroup.isCongruenceSubgroup_trans _ _
      (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)).finiteIndex
  exact evalAt_eq_realizeOf (Γ := CohCarrier.GammaH M H)
    (F₀ := ModularCurve.xHFunctionField M H) D τ hx

end ComplexPlaceDictionaryOf

end ModularCurve

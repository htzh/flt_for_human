module

public import FLTForHuman.ModularCurve.Period.CuspFormFirstKind
public import FLTForHuman.ModularCurve.Period.QExpansionDerivative
public import FLTForHuman.ModularCurve.Period.RealizeOfDerivResidue
public import FLTForHuman.ModularCurve.Period.RealizeOfMeromorphic
public import FLTForHuman.ModularCurve.Period.ValueCompatibility
public import FLTForHuman.ModularCurve.Period.ChartHolomorphy
public import FLTForHuman.ModularCurve.Period.ProjectedSegment

/-!
# Intrinsic pullback law for the modular period dictionary of `X_H(M)`

The canonical differential dictionary `Φ = cuspFormFirstKindEquiv M H` satisfies the intrinsic
pullback law with the analytic normalization `2πi`:

```
(D.pt τ).readDifferential (Φ f) (chart (D.pt τ) (D.pt (ofComplex ζ))) *
  deriv (chart (D.pt τ) (D.pt (ofComplex w))) ζ = 2πi * f (ofComplex ζ)
```

near every `τ : ℍ`.  The proof uses the `t = j` description `Φ f = x • Dj` of the dictionary,
value compatibility and chart holomorphy, and the `q`-expansion/derivative relation
`x * θ(j) = q(f)`.  The unnormalized predicate `PtPullbackCompatible` is equivalent to this
normalized law together with the vanishing of all weight-two cusp forms; scaling the dictionary
by `(2πi)⁻¹` turns the normalized law into the unnormalized one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open UpperHalfPlane Filter Set
open scoped MatrixGroups Topology Manifold

namespace PeriodDictionary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "Γ" => CohCarrier.GammaH M H
local notation "ΓG" => (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CohCarrier.GammaH M H))

local instance : Fact (ModularGroup.T ∈ Γ) := ⟨CohCarrier.translation_mem_GammaH M H⟩
local instance : Fact (IsCusp OnePoint.infty ΓG) :=
  ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (COMMq.one_mem_strictPeriods_GammaH M H)⟩

/-- The level-one Eisenstein form `E₄³` as a function on `ℍ`. -/
private abbrev Gf : ℍ → ℂ := fun z => (ModularCurve.ComplexPlaceDictionaryOf.G Γ) z
/-- The level-one discriminant `Δ` as a function on `ℍ`. -/
private abbrev Hf : ℍ → ℂ := fun z => (ModularCurve.ComplexPlaceDictionaryOf.H Γ) z

/-- `Gf` is invariant under the translation `T`. -/
private lemma G_slash_T : SlashAction.map (12 : ℤ) ModularGroup.T (Gf M H) = Gf M H := by
  have hmem : (ModularGroup.T : GL (Fin 2) ℝ) ∈ ΓG := ⟨ModularGroup.T, CohCarrier.translation_mem_GammaH M H, rfl⟩
  exact SlashInvariantFormClass.slash_action_eq (ModularCurve.ComplexPlaceDictionaryOf.G Γ) _ hmem

/-- `Hf` is invariant under the translation `T`. -/
private lemma H_slash_T : SlashAction.map (12 : ℤ) ModularGroup.T (Hf M H) = Hf M H := by
  have hmem : (ModularGroup.T : GL (Fin 2) ℝ) ∈ ΓG := ⟨ModularGroup.T, CohCarrier.translation_mem_GammaH M H, rfl⟩
  exact SlashInvariantFormClass.slash_action_eq (ModularCurve.ComplexPlaceDictionaryOf.H Γ) _ hmem

/-- `Gf` is holomorphic on `ℍ`. -/
private lemma G_mdiff : MDiff (Gf M H) := ModularFormClass.holo _
/-- `Hf` is holomorphic on `ℍ`. -/
private lemma H_mdiff : MDiff (Hf M H) := ModularFormClass.holo _
/-- `Gf` is bounded at infinity. -/
private lemma G_bdd : IsBoundedAtImInfty (Gf M H) := ModularFormClass.bdd_at_infty _
/-- `Hf` is bounded at infinity. -/
private lemma H_bdd : IsBoundedAtImInfty (Hf M H) := ModularFormClass.bdd_at_infty _

/-- `Gf` has period `1`. -/
private lemma periodic_G : Function.Periodic ((Gf M H) ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex (ModularCurve.ComplexPlaceDictionaryOf.G Γ)
    (COMMq.one_mem_strictPeriods_GammaH M H)

/-- `Hf` has period `1`. -/
private lemma periodic_H : Function.Periodic ((Hf M H) ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex (ModularCurve.ComplexPlaceDictionaryOf.H Γ)
    (COMMq.one_mem_strictPeriods_GammaH M H)

/-- The denominator of the translation `T` is `1`. -/
private lemma denom_T_eq (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) ↑τ = 1 := by
  simp [denom, ModularGroup.coe_T]

/-- The normalized derivative of a `T`-invariant weight-`12` form has period `1`. -/
private lemma periodic_D_of_T_invariant (F : ℍ → ℂ) (hF : MDiff F)
    (hT : SlashAction.map (12 : ℤ) ModularGroup.T F = F) :
    Function.Periodic (Derivative.normalizedDerivOfComplex F ∘ ofComplex) 1 := by
  have hmain := Derivative.normalizedDerivOfComplex_SL_slash (k := (12 : ℤ)) hF (γ := ModularGroup.T)
  rw [hT] at hmain
  have hzero : (fun z : ℍ => ((12 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)⁻¹ *
      ((((ModularGroup.T : SL(2, ℤ)) 1 0 : ℂ)) /
        denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) ↑z) *
      F z) = 0 := by
    funext z
    simp [ModularGroup.coe_T]
  rw [hzero, sub_zero] at hmain
  have hper : ∀ τ : ℍ, Derivative.normalizedDerivOfComplex F ((1 : ℝ) +ᵥ τ) = Derivative.normalizedDerivOfComplex F τ := by
    intro τ
    have hτ := congrFun hmain τ
    simp only [ModularForm.SL_slash_apply, denom_T_eq, one_zpow, mul_one, modular_T_smul] at hτ
    exact hτ.symm
  exact UpperHalfPlane.periodic_comp_ofComplex hper

/-- The normalized derivative of `Gf` has period `1`. -/
private lemma periodic_DG : Function.Periodic (Derivative.normalizedDerivOfComplex (Gf M H) ∘ ofComplex) 1 :=
  periodic_D_of_T_invariant (Gf M H) (G_mdiff M H) (G_slash_T M H)

/-- The normalized derivative of `Hf` has period `1`. -/
private lemma periodic_DH : Function.Periodic (Derivative.normalizedDerivOfComplex (Hf M H) ∘ ofComplex) 1 :=
  periodic_D_of_T_invariant (Hf M H) (H_mdiff M H) (H_slash_T M H)

/-- The normalized derivative of `Gf` is bounded at infinity. -/
private lemma bdd_DG : IsBoundedAtImInfty (Derivative.normalizedDerivOfComplex (Gf M H)) :=
  Derivative.isBoundedAtImInfty_normalizedDerivOfComplex (G_mdiff M H) (G_bdd M H)

/-- The normalized derivative of `Hf` is bounded at infinity. -/
private lemma bdd_DH : IsBoundedAtImInfty (Derivative.normalizedDerivOfComplex (Hf M H)) :=
  Derivative.isBoundedAtImInfty_normalizedDerivOfComplex (H_mdiff M H) (H_bdd M H)

/-- The normalized derivative of `Gf` is holomorphic on `ℍ`. -/
private lemma mdiff_DG : MDiff (Derivative.normalizedDerivOfComplex (Gf M H)) :=
  Derivative.normalizedDerivOfComplex_mdifferentiable (G_mdiff M H)
/-- The normalized derivative of `Hf` is holomorphic on `ℍ`. -/
private lemma mdiff_DH : MDiff (Derivative.normalizedDerivOfComplex (Hf M H)) :=
  Derivative.normalizedDerivOfComplex_mdifferentiable (H_mdiff M H)

/-- The product of two functions bounded at infinity is bounded at infinity. -/
private lemma ibdd_mul {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (f * g) :=
  Filter.BoundedAtFilter.mul hf hg

/-- The difference of two functions bounded at infinity is bounded at infinity. -/
private lemma ibdd_sub {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (f - g) := by
  show atImInfty.BoundedAtFilter (f - g)
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A periodic holomorphic function bounded at infinity extends analytically to the cusp. -/
private lemma analytic_cusp_of_periodic {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol hbdd

/-- The `q`-expansion of a product is the product of the `q`-expansions. -/
private lemma qExp_of_mul {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (f * g)) =
      ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 f)) *
        ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 g)) := by
  rw [UpperHalfPlane.qExpansion_mul hf hg, PowerSeries.coe_mul]

/-- The `q`-expansion of a difference is the difference of the `q`-expansions. -/
private lemma qExp_of_sub {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (f - g)) =
      ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 f)) -
        ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 g)) := by
  rw [UpperHalfPlane.qExpansion_sub hf hg, PowerSeries.coe_sub]

/-- The `q`-expansion of the discriminant is non-zero. -/
private lemma qL_H_ne_zero : ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) ≠ 0 := by
  intro h0
  apply ModularCurve.ComplexPlaceDictionaryOf.H_ne_zero Γ
  apply (ModularForm.qExpansion_eq_zero_iff one_pos (COMMq.one_mem_strictPeriods_GammaH M H)
    (ModularCurve.ComplexPlaceDictionaryOf.H Γ)).mp
  apply (HahnSeries.ofPowerSeries_injective : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ))
  simpa only [ModularCurve.ComplexPlaceDictionaryOf.qL_H, map_zero] using h0

end PeriodDictionary

namespace PeriodDictionary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "Γ" => CohCarrier.GammaH M H
local notation "ΓG" => (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CohCarrier.GammaH M H))

local instance : Fact (ModularGroup.T ∈ Γ) := ⟨CohCarrier.translation_mem_GammaH M H⟩
local instance : Fact (IsCusp OnePoint.infty ΓG) :=
  ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (COMMq.one_mem_strictPeriods_GammaH M H)⟩


/-- The derivative of the modular `j`-function in terms of the normalized derivatives of its numerator and denominator. -/
private lemma deriv_realizeOf_jqModC_eq (w : ℍ) :
    deriv (fun z : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex z)) (w : ℂ) =
      (2 * ↑Real.pi * Complex.I) *
        ((Derivative.normalizedDerivOfComplex (Gf M H) w * Hf M H w -
          Gf M H w * Derivative.normalizedDerivOfComplex (Hf M H) w) / (Hf M H w) ^ 2) := by
  let Gco : ℂ → ℂ := fun z => Gf M H (ofComplex z)
  let Hco : ℂ → ℂ := fun z => Hf M H (ofComplex z)
  have hG_an : AnalyticAt ℂ Gco (w : ℂ) := by
    have h := ModularCurve.UnramifiedGamma.analyticAt_comp_ofComplex
      (ModularCurve.ComplexPlaceDictionaryOf.G Γ) w
    simpa [Gco, Gf] using h
  have hH_an : AnalyticAt ℂ Hco (w : ℂ) := by
    have h := ModularCurve.UnramifiedGamma.analyticAt_comp_ofComplex
      (ModularCurve.ComplexPlaceDictionaryOf.H Γ) w
    simpa [Hco, Hf] using h
  have hHne : Hco (w : ℂ) ≠ 0 := by
    simpa [Hco, Hf, ofComplex_apply] using ModularCurve.ComplexPlaceDictionaryOf.H_apply_ne_zero Γ w
  have hfun_eq : (fun z : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex z)) =ᶠ[𝓝 (w : ℂ)]
      fun z : ℂ => Gco z / Hco z := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with z hz
    have hzw : (⟨z, hz⟩ : ℍ) = ofComplex z := (UpperHalfPlane.ofComplex_apply_of_im_pos hz).symm
    have h := ModularCurve.ComplexPlaceDictionaryOf.realizeOf_jqModC Γ (⟨z, hz⟩ : ℍ)
    rw [hzw] at h
    simpa [Gco, Hco, Gf, Hf] using h
  have hderiv_quot : deriv (fun z : ℂ => Gco z / Hco z) (w : ℂ) =
      (deriv Gco (w : ℂ) * Hco (w : ℂ) - Gco (w : ℂ) * deriv Hco (w : ℂ)) / (Hco (w : ℂ)) ^ 2 := by
    have hd := deriv_fun_div (hG_an.differentiableAt) (hH_an.differentiableAt) hHne
    simpa using hd
  have hG0 : Gco (w : ℂ) = Gf M H w := by simp [Gco, ofComplex_apply]
  have hH0 : Hco (w : ℂ) = Hf M H w := by simp [Hco, ofComplex_apply]
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hderivG : deriv Gco (w : ℂ) = (2 * ↑Real.pi * Complex.I) *
      Derivative.normalizedDerivOfComplex (Gf M H) w := by
    have hGco : Gco = Gf M H ∘ ofComplex := rfl
    rw [hGco, Derivative.normalizedDerivOfComplex]
    field_simp [h2pi]
  have hderivH : deriv Hco (w : ℂ) = (2 * ↑Real.pi * Complex.I) *
      Derivative.normalizedDerivOfComplex (Hf M H) w := by
    have hHco : Hco = Hf M H ∘ ofComplex := rfl
    rw [hHco, Derivative.normalizedDerivOfComplex]
    field_simp [h2pi]
  have hder := hfun_eq.deriv.eq_of_nhds
  rw [hderiv_quot, hderivG, hderivH, hG0, hH0] at hder
  convert hder using 1
  ring

/-- The modular-side pullback law: if `x * θ(j) = q(f)`, then `realizeOf x * (realizeOf j)′ = 2πi f` near every point of `ℍ`. -/
lemma realizeOf_mul_deriv_jqModC_eventuallyEq_twoPi (f : ModularCurve.SH M H) (x : ModularCurve.XH M H)
    (hxq : (x : LaurentSeries ℂ) * ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) =
      (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (f : ℍ → ℂ))) :
    ∀ τ : ℍ, ∀ᶠ ζ in 𝓝[≠] (τ : ℂ),
      ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) (ofComplex ζ) *
        deriv (fun w : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex w)) ζ =
      (2 * ↑Real.pi * Complex.I) * (f (ofComplex ζ) : ℂ) := by
  intro τ
  have hT : ModularGroup.T ∈ Γ := CohCarrier.translation_mem_GammaH M H
  have hxmem : (x : LaurentSeries ℂ) ∈
      ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ Γ) := x.2
  let P : ModularCurve.UnramifiedGamma.Pres Γ (x : LaurentSeries ℂ) :=
    Classical.choice (ModularCurve.UnramifiedGamma.exists_pres hT _ hxmem)
  let DG : ℍ → ℂ := Derivative.normalizedDerivOfComplex (Gf M H)
  let DH : ℍ → ℂ := Derivative.normalizedDerivOfComplex (Hf M H)
  let Ffun : ℍ → ℂ := (P.g : ℍ → ℂ) * (DG * Hf M H - Gf M H * DH)
  let Qfun : ℍ → ℂ := (P.h : ℍ → ℂ) * (Hf M H * Hf M H)
  have hperg : Function.Periodic (((P.g : ℍ → ℂ)) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex P.g (COMMq.one_mem_strictPeriods_GammaH M H)
  have hperh : Function.Periodic (((P.h : ℍ → ℂ)) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex P.h (COMMq.one_mem_strictPeriods_GammaH M H)
  have hperf : Function.Periodic (((f : ℍ → ℂ)) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f (COMMq.one_mem_strictPeriods_GammaH M H)
  have hperDG : Function.Periodic (DG ∘ ofComplex) 1 := periodic_DG M H
  have hperDH : Function.Periodic (DH ∘ ofComplex) 1 := periodic_DH M H
  have hperG : Function.Periodic ((Gf M H) ∘ ofComplex) 1 := periodic_G M H
  have hperH : Function.Periodic ((Hf M H) ∘ ofComplex) 1 := periodic_H M H
  have hmdiffg : MDiff (P.g : ℍ → ℂ) := ModularFormClass.holo P.g
  have hmdiffh : MDiff (P.h : ℍ → ℂ) := ModularFormClass.holo P.h
  have hmdifff : MDiff (f : ℍ → ℂ) := ModularFormClass.holo f
  have hbddg : IsBoundedAtImInfty (P.g : ℍ → ℂ) := ModularFormClass.bdd_at_infty P.g
  have hbddh : IsBoundedAtImInfty (P.h : ℍ → ℂ) := ModularFormClass.bdd_at_infty P.h
  have hbddf : IsBoundedAtImInfty (f : ℍ → ℂ) := ModularFormClass.bdd_at_infty f
  have hperF : Function.Periodic (Ffun ∘ ofComplex) 1 := by
    have := hperg.mul ((hperDG.mul hperH).sub (hperG.mul hperDH))
    simpa [Ffun, Function.comp_def, Pi.mul_apply, Pi.sub_apply] using this
  have hperQ : Function.Periodic (Qfun ∘ ofComplex) 1 := by
    have := hperh.mul (hperH.mul hperH)
    simpa [Qfun, Function.comp_def, Pi.mul_apply] using this
  have hmdiffF : MDiff Ffun := by
    have h1 : MDiff (DG * Hf M H - Gf M H * DH) :=
      (mdiff_DG M H).mul (H_mdiff M H) |>.sub ((G_mdiff M H).mul (mdiff_DH M H))
    simpa [Ffun] using hmdiffg.mul h1
  have hmdiffQ : MDiff Qfun :=
    hmdiffh.mul ((H_mdiff M H).mul (H_mdiff M H))
  have hbddF : IsBoundedAtImInfty Ffun := by
    have hinner : IsBoundedAtImInfty (DG * Hf M H - Gf M H * DH) :=
      ibdd_sub (ibdd_mul (bdd_DG M H) (H_bdd M H)) (ibdd_mul (G_bdd M H) (bdd_DH M H))
    simpa [Ffun] using ibdd_mul hbddg hinner
  have hbddQ : IsBoundedAtImInfty Qfun := by
    simpa [Qfun] using ibdd_mul hbddh (ibdd_mul (H_bdd M H) (H_bdd M H))
  have hAnalG : AnalyticAt ℂ (cuspFunction 1 (Gf M H)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (ModularCurve.ComplexPlaceDictionaryOf.G Γ) one_pos
      (COMMq.one_mem_strictPeriods_GammaH M H)
  have hAnalH : AnalyticAt ℂ (cuspFunction 1 (Hf M H)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (ModularCurve.ComplexPlaceDictionaryOf.H Γ) one_pos
      (COMMq.one_mem_strictPeriods_GammaH M H)
  have hAnalDG : AnalyticAt ℂ (cuspFunction 1 DG) 0 :=
    analytic_cusp_of_periodic (f := DG) hperDG (mdiff_DG M H) (bdd_DG M H)
  have hAnalDH : AnalyticAt ℂ (cuspFunction 1 DH) 0 :=
    analytic_cusp_of_periodic (f := DH) hperDH (mdiff_DH M H) (bdd_DH M H)
  have hAnalg : AnalyticAt ℂ (cuspFunction 1 (P.g : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero P.g one_pos (COMMq.one_mem_strictPeriods_GammaH M H)
  have hAnalh : AnalyticAt ℂ (cuspFunction 1 (P.h : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero P.h one_pos (COMMq.one_mem_strictPeriods_GammaH M H)
  have hAnalf : AnalyticAt ℂ (cuspFunction 1 (f : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos (COMMq.one_mem_strictPeriods_GammaH M H)
  have hqDG : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 DG) =
      ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ)) := by
    have h := ModularCurve.coe_qExpansion_normalizedDerivOfComplex (Gf M H) (periodic_G M H) (G_mdiff M H) (G_bdd M H)
    simpa [DG, ModularCurve.ComplexPlaceDictionaryOf.qL] using h
  have hqDH : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 DH) =
      ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ)) := by
    have h := ModularCurve.coe_qExpansion_normalizedDerivOfComplex (Hf M H) (periodic_H M H) (H_mdiff M H) (H_bdd M H)
    simpa [DH, ModularCurve.ComplexPlaceDictionaryOf.qL] using h
  have hqG : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (Gf M H)) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ) := rfl
  have hqH : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (Hf M H)) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) := rfl
  have hqg : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (P.g : ℍ → ℂ)) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.g := rfl
  have hqh : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (P.h : ℍ → ℂ)) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.h := rfl
  have hqDGH : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (DG * Hf M H)) =
      ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ)) *
        ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) := by
    rw [qExp_of_mul hAnalDG hAnalH, hqDG, hqH]
  have hqGDH : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (Gf M H * DH)) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ) *
        ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ)) := by
    rw [qExp_of_mul hAnalG hAnalDH, hqG, hqDH]
  have hAnalInner : AnalyticAt ℂ (cuspFunction 1 (DG * Hf M H - Gf M H * DH)) 0 := by
    refine analytic_cusp_of_periodic (f := DG * Hf M H - Gf M H * DH) ?_ ?_ ?_
    · have := (hperDG.mul hperH).sub (hperG.mul hperDH)
      simpa [Function.comp_def, Pi.mul_apply, Pi.sub_apply] using this
    · exact (mdiff_DG M H).mul (H_mdiff M H) |>.sub ((G_mdiff M H).mul (mdiff_DH M H))
    · exact ibdd_sub (ibdd_mul (bdd_DG M H) (H_bdd M H)) (ibdd_mul (G_bdd M H) (bdd_DH M H))
  have hAnalH2 : AnalyticAt ℂ (cuspFunction 1 (Hf M H * Hf M H)) 0 := by
    refine analytic_cusp_of_periodic (f := Hf M H * Hf M H) ?_ ?_ ?_
    · have := hperH.mul hperH
      simpa [Function.comp_def, Pi.mul_apply] using this
    · exact (H_mdiff M H).mul (H_mdiff M H)
    · exact ibdd_mul (H_bdd M H) (H_bdd M H)
  have hAnalDGH : AnalyticAt ℂ (cuspFunction 1 (DG * Hf M H)) 0 := by
    refine analytic_cusp_of_periodic (f := DG * Hf M H) ?_ ?_ ?_
    · have := hperDG.mul hperH
      simpa [Function.comp_def, Pi.mul_apply] using this
    · exact (mdiff_DG M H).mul (H_mdiff M H)
    · exact ibdd_mul (bdd_DG M H) (H_bdd M H)
  have hAnalGDH : AnalyticAt ℂ (cuspFunction 1 (Gf M H * DH)) 0 := by
    refine analytic_cusp_of_periodic (f := Gf M H * DH) ?_ ?_ ?_
    · have := hperG.mul hperDH
      simpa [Function.comp_def, Pi.mul_apply] using this
    · exact (G_mdiff M H).mul (mdiff_DH M H)
    · exact ibdd_mul (G_bdd M H) (bdd_DH M H)
  have hAnalQ : AnalyticAt ℂ (cuspFunction 1 Qfun) 0 := by
    refine analytic_cusp_of_periodic (f := Qfun) hperQ hmdiffQ hbddQ
  have hqInner : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (DG * Hf M H - Gf M H * DH)) =
      ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ)) *
          ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) -
        ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ) *
          ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ)) := by
    rw [qExp_of_sub hAnalDGH hAnalGDH, hqDGH, hqGDH]
  have hqF : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 Ffun) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.g *
        (ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ)) *
            ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) -
          ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ) *
            ModularCurve.thetaL ℂ (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ))) := by
    have h2 := qExp_of_mul hAnalg hAnalInner
    rw [show Ffun = (P.g : ℍ → ℂ) * (DG * Hf M H - Gf M H * DH) from rfl]
    rw [h2, hqg, hqInner]
  have hqQ : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 Qfun) =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.h *
        (ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) *
          ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ)) := by
    have hQeq : Qfun = (P.h : ℍ → ℂ) * (Hf M H * Hf M H) := rfl
    rw [hQeq, qExp_of_mul hAnalh hAnalH2, qExp_of_mul hAnalH hAnalH, hqh, hqH]
  have hAnalfQ : AnalyticAt ℂ (cuspFunction 1 ((f : ℍ → ℂ) * Qfun)) 0 := by
    refine analytic_cusp_of_periodic (f := (f : ℍ → ℂ) * Qfun) ?_ ?_ ?_
    · have := hperf.mul hperQ
      simpa [Function.comp_def, Pi.mul_apply] using this
    · exact hmdifff.mul hmdiffQ
    · exact ibdd_mul hbddf hbddQ
  have hj_eq : ModularCurve.jqModC ℂ =
      ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ) /
        ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) := by
    rw [ModularCurve.jqModC_eq_qExpansion_E4_cube_div_discriminant,
      ModularCurve.ComplexPlaceDictionaryOf.qL_G, ModularCurve.ComplexPlaceDictionaryOf.qL_H]
  have hqF' : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 Ffun) =
      (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 ((f : ℍ → ℂ) * Qfun)) := by
    set A := ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.g
    set B := ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.h
    set C := ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.G Γ)
    set Dq := ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ)
    set J := ModularCurve.jqModC ℂ
    set Tj := ModularCurve.thetaL ℂ J
    have hB : B * Dq = ModularCurve.ComplexPlaceDictionaryOf.qL Γ P.h *
        ModularCurve.ComplexPlaceDictionaryOf.qL Γ (ModularCurve.ComplexPlaceDictionaryOf.H Γ) := rfl
    have hDq : Dq ≠ 0 := qL_H_ne_zero M H
    have hC : C = J * Dq := by
      rw [hj_eq]
      exact (div_mul_cancel₀ C hDq).symm
    have hPeq : (x : LaurentSeries ℂ) * B = A := P.eq
    have hFq_simp : A * (ModularCurve.thetaL ℂ C * Dq - C * ModularCurve.thetaL ℂ Dq) =
        A * (Dq * Dq) * Tj := by
      rw [hC, ModularCurve.thetaL_mul]
      ring
    have hq_last : (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 ((f : ℍ → ℂ) * Qfun)) =
        ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (f : ℍ → ℂ))) *
          ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 Qfun)) :=
      qExp_of_mul hAnalf hAnalQ
    calc
      (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 Ffun)
          = A * (ModularCurve.thetaL ℂ C * Dq - C * ModularCurve.thetaL ℂ Dq) := hqF
      _ = A * (Dq * Dq) * Tj := hFq_simp
      _ = ((x : LaurentSeries ℂ) * Tj) * (B * (Dq * Dq)) := by
            rw [← hPeq]
            ring
      _ = ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (f : ℍ → ℂ))) * (B * (Dq * Dq)) := by
            rw [show Tj = ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) from rfl, hxq]
      _ = ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 (f : ℍ → ℂ))) *
            ((HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 Qfun)) := by rw [hqQ]
      _ = (HahnSeries.ofPowerSeries ℤ ℂ) (qExpansion 1 ((f : ℍ → ℂ) * Qfun)) :=
            hq_last.symm
  let Efun : ℍ → ℂ := Ffun - (f : ℍ → ℂ) * Qfun
  have hperE : Function.Periodic (Efun ∘ ofComplex) 1 := by
    have := hperF.sub (hperf.mul hperQ)
    simpa [Efun, Function.comp_def, Pi.mul_apply, Pi.sub_apply] using this
  have hmdiffE : MDiff Efun := hmdiffF.sub (hmdifff.mul hmdiffQ)
  have hbddE : IsBoundedAtImInfty Efun := ibdd_sub hbddF (ibdd_mul hbddf hbddQ)
  have hqE : qExpansion 1 Efun = 0 := by
    have hAnalF : AnalyticAt ℂ (cuspFunction 1 Ffun) 0 :=
      analytic_cusp_of_periodic hperF hmdiffF hbddF
    have hsub := UpperHalfPlane.qExpansion_sub hAnalF hAnalfQ
    have hEq : qExpansion 1 Ffun = qExpansion 1 ((f : ℍ → ℂ) * Qfun) :=
      HahnSeries.ofPowerSeries_injective hqF'
    rw [show Efun = Ffun - (f : ℍ → ℂ) * Qfun from rfl, hsub, hEq, sub_self]
  have hEzero : Efun = 0 := (UpperHalfPlane.qExpansion_eq_zero_iff one_pos hperE hmdiffE hbddE).mp hqE
  have hF_eq : ∀ z : ℍ, Ffun z = (f : ℍ → ℂ) z * Qfun z := by
    intro z
    have := congrFun hEzero z
    have h0 : Ffun z - (f : ℍ → ℂ) z * Qfun z = 0 := by simpa [Efun, Pi.sub_apply] using this
    exact sub_eq_zero.mp h0
  have hhne : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ), (P.h : ℍ → ℂ) (ofComplex ζ) ≠ 0 :=
    ModularCurve.UnramifiedGamma.eventually_ne_zero_ofComplex P.h P.h_ne τ
  have him : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ), 0 < ζ.im :=
    mem_nhdsWithin_of_mem_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  filter_upwards [hhne, him] with ζ hζ hIm
  let w : ℍ := ⟨ζ, hIm⟩
  have hw : ofComplex ζ = w := UpperHalfPlane.ofComplex_apply_of_im_pos hIm
  have hζw : (P.h : ℍ → ℂ) w ≠ 0 := by
    have := hζ
    rwa [hw] at this
  have hHw : Hf M H w ≠ 0 := by
    have h := ModularCurve.ComplexPlaceDictionaryOf.H_apply_ne_zero Γ w
    simpa [Hf] using h
  have hxval : ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) w =
      (P.g : ℍ → ℂ) w / (P.h : ℍ → ℂ) w :=
    ModularCurve.realizeOf_eq_div Γ hT P.g P.h (x : LaurentSeries ℂ) P.eq w hζw
  have hderiv := deriv_realizeOf_jqModC_eq M H w
  have hcancel : ((P.g : ℍ → ℂ) w / (P.h : ℍ → ℂ) w) *
      ((DG w * Hf M H w - Gf M H w * DH w) / (Hf M H w) ^ 2) = (f : ℍ → ℂ) w := by
    field_simp [hζw, hHw]
    have h := hF_eq w
    simp only [Ffun, Qfun, Pi.mul_apply, Pi.sub_apply] at h
    rw [h]
    ring
  rw [hw, hxval, hderiv]
  calc
    ((P.g : ℍ → ℂ) w / (P.h : ℍ → ℂ) w) *
        ((2 * ↑Real.pi * Complex.I) *
          ((DG w * Hf M H w - Gf M H w * DH w) / (Hf M H w) ^ 2))
        = (2 * ↑Real.pi * Complex.I) *
          (((P.g : ℍ → ℂ) w / (P.h : ℍ → ℂ) w) *
            ((DG w * Hf M H w - Gf M H w * DH w) / (Hf M H w) ^ 2)) := by ring
    _ = (2 * ↑Real.pi * Complex.I) * (f : ℍ → ℂ) w := by rw [hcancel]

end PeriodDictionary

namespace PeriodDictionary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "Γ" => CohCarrier.GammaH M H
local notation "ΓG" => (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CohCarrier.GammaH M H))
local notation "F" => ModularCurve.XH M H

local instance : Fact (ModularGroup.T ∈ Γ) := ⟨CohCarrier.translation_mem_GammaH M H⟩

/-- The extended chart and the place-surface chart agree. -/
private lemma extChartAt_eq_surface_chart {F₀ : Type*} [Field F₀] [Algebra ℂ F₀]
    [AlgebraicCurve.IsFunctionField ℂ F₀] (v w : AlgebraicCurve.Place ℂ F₀) :
    extChartAt 𝓘(ℂ, ℂ) v w = (AlgebraicCurve.surface F₀).chart v w := by
  rw [extChartAt_coe]
  simp only [modelWithCornersSelf_coe, Function.id_comp]
  change (chartAt ℂ v).toPartialEquiv w = ((AlgebraicCurve.surface F₀).chart v) w
  rfl

/-- Two continuous functions equal on a punctured neighbourhood of a point are equal on a neighbourhood. -/
private lemma eventuallyEq_nhds_of_continuousAt {f g : ℂ → ℂ} {x : ℂ}
    (h : f =ᶠ[𝓝[≠] x] g) (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    f =ᶠ[𝓝 x] g := by
  have hfx : f x = g x := by
    have h1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
      hf.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto g (𝓝[≠] x) (𝓝 (g x)) :=
      hg.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto f (𝓝[≠] x) (𝓝 (g x)) := h2.congr' h.symm
    exact tendsto_nhds_unique h1 h3
  change ∀ᶠ y in 𝓝[≠] x, f y = g y at h
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with y hy
  by_cases hyx : y = x
  · rw [hyx]; exact hfx
  · exact hy hyx

/-- **The intrinsic pullback law for the canonical dictionary, with the factor `2πi`.** For every place map `D` satisfying value compatibility and chart holomorphy, the pullback of `Φ f` along `D.pt` is `2πi f dτ`. -/
lemma ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv
    (D : PeriodDictionary.Dict M H)
    (hVC : PeriodDictionary.ValueCompatible D)
    (hholo : PeriodDictionary.PtChartedHolomorphic D) :
    ∀ (τ : ℍ) (f : ModularCurve.SH M H),
      ∀ᶠ ζ in 𝓝 (τ : ℂ),
        (D.pt τ).readDifferential
            (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ])
            (extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex ζ))) *
          deriv (fun w : ℂ =>
            extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex w))) ζ =
        (2 * ↑Real.pi * Complex.I) * (f (ofComplex ζ) : ℂ) := by
  intro τ f
  haveI : AlgebraicCurve.IsCurveOver ℂ F := ModularCurve.isCurveOver_XH M H
  haveI : AlgebraicCurve.IsFunctionField ℂ F := ModularCurve.isFunctionField_XH M H
  have hT : ModularGroup.T ∈ Γ := CohCarrier.translation_mem_GammaH M H
  haveI : Fact (ModularCurve.xHFunctionField M H = ModularCurve.qExpFunctionFieldC ℚ Γ) := ⟨rfl⟩
  haveI : AlgebraicCurve.HasPrincipalDivisors ℂ F := ModularCurve.hasPrincipalDivisors_XH M H
  let Φ := ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H
  obtain ⟨x, hΦ, hxq⟩ := ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv_eq_smul_D_j M H f
  let jX : F := ModularCurve.CuspFormFirstKind.jX M H
  set v : AlgebraicCurve.Place ℂ F := D.pt τ
  let c : ℂ → ℂ := fun ζ : ℂ => extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ))
  let ctr : ℂ := extChartAt 𝓘(ℂ, ℂ) v v
  have hcτ : c (τ : ℂ) = ctr := by
    dsimp [c, ctr]
    rw [UpperHalfPlane.ofComplex_apply]
  have hca : AnalyticAt ℂ c (τ : ℂ) := by
    simpa [c, v] using hholo.analytic τ
  have hmemSource : ∀ᶠ ζ in 𝓝 (τ : ℂ),
      D.pt (ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := by
    simpa [v] using hholo.mem τ
  have hfg : ∃ y : F, Transcendental ℂ y ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({y} : Set F)) F := by
    obtain ⟨y, htr, hfin⟩ :=
      ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ Γ hT
    exact ⟨y, htr, hfin⟩
  have hcoord : ∀ w : AlgebraicCurve.Place ℂ F, w.DCoordGenerates :=
    fun w => AlgebraicCurve.dCoordGenerates_of_isCurveOver w
  have hFchart : ∀ (g : F), g ≠ 0 → ∀ w : AlgebraicCurve.Place ℂ F,
      MeromorphicAt (fun z : ℂ => ((extChartAt 𝓘(ℂ, ℂ) w).symm z).evalAt g)
        (extChartAt 𝓘(ℂ, ℂ) w w) ∧
      meromorphicOrderAt (fun z : ℂ => ((extChartAt 𝓘(ℂ, ℂ) w).symm z).evalAt g)
        (extChartAt 𝓘(ℂ, ℂ) w w) = (w.ord g : WithTop ℤ) :=
    fun g hg w => AlgebraicCurve.chartsRead F g hg w
  have hjX_mem_all : ∀ η : ℍ, jX ∈ (D.pt η).toValuationSubring := by
    intro η
    rw [D.mem_pt_iff η jX]
    have h := ModularCurve.ComplexPlaceDictionaryOf.isBoundedUnder_realizeOf_jqModC Γ η
    simpa [jX, ModularCurve.CuspFormFirstKind.jX] using h
  have hread := (AlgebraicCurve.Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
    F hfg hFchart v (hjX_mem_all τ) x).1
  rw [← hΦ] at hread
  have hSfin : {w : AlgebraicCurve.Place ℂ F | x ∉ w.toValuationSubring}.Finite := by
    by_cases hx0 : x = 0
    · have hempty : {w : AlgebraicCurve.Place ℂ F | x ∉ w.toValuationSubring} = ∅ := by
        ext w
        simp [hx0]
      rw [hempty]
      exact Set.finite_empty
    · have hfin : {w : AlgebraicCurve.Place ℂ F | w.ord x ≠ 0}.Finite :=
        AlgebraicCurve.Place.ConnectedOfCharted.finite_setOf_ord_ne_zero hx0
      refine hfin.subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      exact ((AlgebraicCurve.Place.not_mem_iff_ord_neg w hx0).mp hw).ne
  have hchart_factor := PeriodDictionary.exists_chart_coord_factor D hVC τ
  obtain ⟨gcoord, hgcoord_an, hgcoord_ne, hcoord_eq⟩ := hchart_factor
  have hctr : ctr = 0 := by
    change extChartAt 𝓘(ℂ, ℂ) v v = 0
    rw [extChartAt_eq_surface_chart]
    exact (AlgebraicCurve.surface F).chart_self v
  have hcoord_ne : ∀ᶠ ζ in 𝓝 (τ : ℂ), c ζ = 0 → ζ = (τ : ℂ) := by
    have hg_ne : ∀ᶠ ζ in 𝓝 (τ : ℂ), gcoord ζ ≠ 0 :=
      hgcoord_an.continuousAt.eventually_ne hgcoord_ne
    have hc_eq : ∀ᶠ ζ in 𝓝 (τ : ℂ), c ζ = (ζ - (τ : ℂ)) ^ D.ramification τ * gcoord ζ := by
      filter_upwards [hcoord_eq] with ζ hζ
      dsimp [c]
      change ((AlgebraicCurve.surface (PeriodDictionary.CF (ModularCurve.xHFunctionField M H))).chart v)
          (D.pt (ofComplex ζ)) = (ζ - (τ : ℂ)) ^ D.ramification τ * gcoord ζ
      simpa [v] using hζ
    filter_upwards [hg_ne, hc_eq] with ζ hgζ hζ hzero
    have hprod0 : ((ζ - (τ : ℂ)) ^ D.ramification τ) * gcoord ζ = 0 := by
      rw [← hζ]
      exact hzero
    have hbase0 : (ζ - (τ : ℂ)) ^ D.ramification τ = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right hgζ
    have hpow : (ζ - (τ : ℂ)) ^ (D.ramification τ) = 0 := hbase0
    have hrampos : 0 < D.ramification τ := D.ramification_pos τ
    have hzeta : ζ - (τ : ℂ) = 0 := by
      by_contra hne
      exact hne (pow_eq_zero_iff hrampos.ne' |>.mp hpow)
    exact sub_eq_zero.mp hzeta
  have hev_avoid_S : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ), D.pt (ofComplex ζ) ∉
      {w : AlgebraicCurve.Place ℂ F | x ∉ w.toValuationSubring} := by
    have hev_each : ∀ w ∈ {w : AlgebraicCurve.Place ℂ F | x ∉ w.toValuationSubring},
        ∀ᶠ ζ in 𝓝[≠] (τ : ℂ), D.pt (ofComplex ζ) ≠ w := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        have hmem_ev : ∀ᶠ ζ in 𝓝 (τ : ℂ),
            D.pt (ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := hmemSource
        have hread_inj : ∀ᶠ ζ in 𝓝 (τ : ℂ),
            D.pt (ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) v).source → c ζ = 0 → ζ = (τ : ℂ) :=
          hcoord_ne.mono fun ζ hζ _ hzero => hζ hzero
        have hne_event : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ), D.pt (ofComplex ζ) ≠ v := by
          filter_upwards [hmem_ev.filter_mono nhdsWithin_le_nhds,
            hread_inj.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ζ hζsrc hζinj hζne
          intro hpt
          apply hζne
          apply hζinj hζsrc
          have hczero : c ζ = 0 := by
            change extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ)) = 0
            rw [hpt]
            exact hctr
          exact hczero
        exact hne_event
      · have hcont : ContinuousAt (fun ζ : ℂ => D.pt (ofComplex ζ)) (τ : ℂ) := by
          have hcontD : ContinuousAt D.pt τ :=
            PeriodDictionary.continuousAt_pt_of_chartedHolomorphic D hholo τ
          have hofc : ContinuousAt ofComplex (τ : ℂ) :=
            ModularCurve.IntegralGammaAux.continuousAt_ofComplex τ.im_pos
          have hofcτ : ofComplex (τ : ℂ) = τ := UpperHalfPlane.ofComplex_apply τ
          have hcontD' : ContinuousAt D.pt (ofComplex (τ : ℂ)) := by
            rw [hofcτ]
            exact hcontD
          exact hcontD'.comp hofc
        have hne_nhds : ∀ᶠ ζ in 𝓝 (τ : ℂ), D.pt (ofComplex ζ) ≠ w := by
          have hvne : v ≠ w := fun h => hwv h.symm
          have hbase : D.pt (ofComplex (τ : ℂ)) ≠ w := by
            rw [UpperHalfPlane.ofComplex_apply]
            exact hvne
          exact hcont.eventually_ne hbase
        exact hne_nhds.filter_mono nhdsWithin_le_nhds
    have hnotS := (hSfin.eventually_all).mpr hev_each
    filter_upwards [hnotS] with ζ hζ hmem
    exact hζ (D.pt (ofComplex ζ)) hmem rfl
  have hsrc_p : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ),
      D.pt (ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) v).source :=
    hmemSource.filter_mono nhdsWithin_le_nhds
  have hc_ne : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ), c ζ ≠ ctr := by
    filter_upwards [hcoord_ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ζ hζ hζne hceq
    apply hζne
    apply hζ
    rw [hctr] at hceq
    exact hceq
  have hread_pre : ∀ᶠ z in 𝓝 ctr,
      z ≠ ctr →
        v.readDifferential (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ]) z =
          v.chartRead x z * deriv (v.chartRead jX) z := by
    rw [eventually_nhdsWithin_iff] at hread
    exact hread
  have hread_c : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ),
      v.readDifferential (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ]) (c ζ) =
        v.chartRead x (c ζ) * deriv (v.chartRead jX) (c ζ) := by
    have hcont : Tendsto c (𝓝 (τ : ℂ)) (𝓝 ctr) := by
      have h := hca.continuousAt.tendsto
      rwa [hcτ] at h
    have hpre : ∀ᶠ ζ in 𝓝 (τ : ℂ),
        c ζ ≠ ctr →
          v.readDifferential (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ]) (c ζ) =
            v.chartRead x (c ζ) * deriv (v.chartRead jX) (c ζ) :=
      hcont.eventually hread_pre
    filter_upwards [hpre.filter_mono nhdsWithin_le_nhds, hc_ne] with ζ hζ hne
    exact hζ hne
  have hxval_eq : ∀ᶠ ζ in 𝓝[≠] (τ : ℂ),
      v.chartRead x (c ζ) = ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) (ofComplex ζ) := by
    filter_upwards [hsrc_p, hev_avoid_S] with ζ hsrc hnotS
    have hxmem : x ∈ (D.pt (ofComplex ζ)).toValuationSubring := by
      by_contra hmem
      exact hnotS hmem
    have hsymm : (extChartAt 𝓘(ℂ, ℂ) v).symm (c ζ) = D.pt (ofComplex ζ) := by
      change (extChartAt 𝓘(ℂ, ℂ) v).symm
        (extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ))) = D.pt (ofComplex ζ)
      exact (extChartAt 𝓘(ℂ, ℂ) v).left_inv hsrc
    rw [AlgebraicCurve.Place.chartRead_apply, hsymm]
    exact hVC (ofComplex ζ) x hxmem
  have hval_nhds : ∀ᶠ ζ in 𝓝 (τ : ℂ),
      v.chartRead jX (c ζ) = ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex ζ) := by
    filter_upwards [hmemSource] with ζ hsrc
    have hjmem : jX ∈ (D.pt (ofComplex ζ)).toValuationSubring := hjX_mem_all (ofComplex ζ)
    have hsymm : (extChartAt 𝓘(ℂ, ℂ) v).symm (c ζ) = D.pt (ofComplex ζ) := by
      change (extChartAt 𝓘(ℂ, ℂ) v).symm
        (extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ))) = D.pt (ofComplex ζ)
      exact (extChartAt 𝓘(ℂ, ℂ) v).left_inv hsrc
    rw [AlgebraicCurve.Place.chartRead_apply, hsymm]
    have h := hVC (ofComplex ζ) jX hjmem
    simpa [jX, ModularCurve.CuspFormFirstKind.jX] using h
  have hChartAn : AnalyticAt ℂ (v.chartRead jX) ctr := by
    change AnalyticAt ℂ (fun z : ℂ => ((extChartAt 𝓘(ℂ, ℂ) v).symm z).evalAt jX) ctr
    have h := AlgebraicCurve.Place.analyticAt_evalAt_extChartAt_symm_of_mem F hFchart v (hjX_mem_all τ)
    simpa [ctr] using h
  have hderiv_chain_nhds : ∀ᶠ ζ in 𝓝 (τ : ℂ),
      deriv (v.chartRead jX) (c ζ) * deriv c ζ =
        deriv (fun w : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex w)) ζ := by
    have hcont : Tendsto c (𝓝 (τ : ℂ)) (𝓝 ctr) := by
      have h := hca.continuousAt.tendsto
      rwa [hcτ] at h
    have hChartAn_ev : ∀ᶠ ζ in 𝓝 (τ : ℂ), AnalyticAt ℂ (v.chartRead jX) (c ζ) :=
      hcont.eventually hChartAn.eventually_analyticAt
    have hc_an_ev : ∀ᶠ ζ in 𝓝 (τ : ℂ), AnalyticAt ℂ c ζ := hca.eventually_analyticAt
    have hval_ev : ∀ᶠ ζ in 𝓝 (τ : ℂ),
        (fun w : ℂ => v.chartRead jX (c w)) =ᶠ[𝓝 ζ]
          (fun w : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex w)) := by
      have hEqFun : (fun w : ℂ => v.chartRead jX (c w)) =ᶠ[𝓝 (τ : ℂ)]
          fun w : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex w) := by
        filter_upwards [hval_nhds] with w hw
        exact hw
      exact hEqFun.eventuallyEq_nhds
    filter_upwards [hChartAn_ev, hc_an_ev, hval_ev] with ζ hζAn hζc hζeq
    have hchain : deriv (fun w : ℂ => v.chartRead jX (c w)) ζ =
        deriv (v.chartRead jX) (c ζ) * deriv c ζ :=
      deriv_comp ζ hζAn.differentiableAt hζc.differentiableAt
    have hder : deriv (fun w : ℂ => v.chartRead jX (c w)) ζ =
        deriv (fun w : ℂ => ModularCurve.realizeOf Γ (ModularCurve.jqModC ℂ) (ofComplex w)) ζ :=
      hζeq.deriv.eq_of_nhds
    rw [← hchain, hder]
  let L : ℂ → ℂ := fun ζ : ℂ =>
    v.readDifferential
        (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ]) (c ζ) * deriv c ζ
  let R : ℂ → ℂ := fun ζ : ℂ => (2 * ↑Real.pi * Complex.I) * (f (ofComplex ζ) : ℂ)
  have hmod := realizeOf_mul_deriv_jqModC_eventuallyEq_twoPi M H f x hxq τ
  have hLp : L =ᶠ[𝓝[≠] (τ : ℂ)] R := by
    filter_upwards [hread_c, hxval_eq, hderiv_chain_nhds.filter_mono nhdsWithin_le_nhds, hmod]
      with ζ hreadζ hxvalζ hderζ hmodζ
    dsimp [L, R]
    rw [hreadζ, hxvalζ]
    rw [mul_assoc, hderζ, hmodζ]
  have hfcont : ContinuousAt (fun z : ℂ => (f (ofComplex z) : ℂ)) (τ : ℂ) := by
    have hmdiff : MDiff (f : ℍ → ℂ) := ModularFormClass.holo f
    have hdiffOn : DifferentiableOn ℂ ((f : ℍ → ℂ) ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp hmdiff
    exact (hdiffOn.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).continuousAt
  have hRcont : ContinuousAt R (τ : ℂ) := by
    dsimp [R]
    exact continuousAt_const.mul hfcont
  have hreadAn : AnalyticAt ℂ
      (v.readDifferential (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ])) ctr :=
    PeriodDictionary.analyticAt_readDifferential_of_mem hFchart v
      (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f).2
  have hLcont : ContinuousAt L (τ : ℂ) := by
    have hc_cont : ContinuousAt c (τ : ℂ) := hca.continuousAt
    have hread_comp : ContinuousAt
        (fun ζ : ℂ => v.readDifferential
          (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ]) (c ζ)) (τ : ℂ) := by
      have hg' : ContinuousAt
          (v.readDifferential (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[F⁄ℂ]))
          (c (τ : ℂ)) := by
        rw [hcτ]
        exact hreadAn.continuousAt
      exact hg'.comp hc_cont
    have hdc_cont : ContinuousAt (deriv c) (τ : ℂ) := hca.deriv.continuousAt
    dsimp [L]
    exact hread_comp.mul hdc_cont
  have hfull : L =ᶠ[𝓝 (τ : ℂ)] R :=
    eventuallyEq_nhds_of_continuousAt hLp hLcont hRcont
  filter_upwards [hfull] with ζ hζ
  simpa [L, R, c, v] using hζ

end PeriodDictionary

namespace PeriodDictionary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "Γ" => CohCarrier.GammaH M H
local notation "ΓG" => (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CohCarrier.GammaH M H))
local notation "F" => ModularCurve.XH M H

local instance : Fact (ModularGroup.T ∈ Γ) := ⟨CohCarrier.translation_mem_GammaH M H⟩
local instance : Fact (ModularCurve.xHFunctionField M H = ModularCurve.qExpFunctionFieldC ℚ Γ) := ⟨rfl⟩
local instance : AlgebraicCurve.IsFunctionField ℂ (PeriodDictionary.CF (ModularCurve.xHFunctionField M H)) :=
  ModularCurve.isFunctionField_XH M H

/-- The `2πi`-normalized intrinsic pullback law of one-forms along `D.pt`. -/
def PtPullbackCompatibleTwoPi
    (D : PeriodDictionary.Dict M H) (Φ : PeriodDictionary.DiffEquiv M H) : Prop :=
  ∀ (τ : ℍ) (f : ModularCurve.SH M H),
    ∀ᶠ ζ in 𝓝 (τ : ℂ),
      (D.pt τ).readDifferential (Φ f : Ω[F⁄ℂ])
          (extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex ζ))) *
        deriv (fun w : ℂ =>
          extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex w))) ζ =
      (2 * ↑Real.pi * Complex.I) * (f (ofComplex ζ) : ℂ)

/-- Value compatibility at `X_H(M)`, from the tree theorem `evalAt_eq_realizeOf_gammaH`. -/
lemma valueCompatible_gammaH (D : PeriodDictionary.Dict M H) :
    PeriodDictionary.ValueCompatible D := by
  intro τ x hx
  exact ModularCurve.ComplexPlaceDictionaryOf.evalAt_eq_realizeOf_gammaH M H D τ hx

/-- The chart sources of `extChartAt` and of the place surface agree. -/
private lemma extChartAt_source_eq_surface_chart_source {F₀ : Type*} [Field F₀] [Algebra ℂ F₀]
    [AlgebraicCurve.IsFunctionField ℂ F₀] (v : AlgebraicCurve.Place ℂ F₀) :
    (extChartAt 𝓘(ℂ, ℂ) v).source = ((AlgebraicCurve.surface F₀).chart v).source := by
  rw [extChartAt_source]
  rfl

/-- Chart holomorphy of `D.pt` at `X_H(M)`. -/
lemma ptChartedHolomorphic_gammaH (D : PeriodDictionary.Dict M H) :
    PeriodDictionary.PtChartedHolomorphic D := by
  have hVC : PeriodDictionary.ValueCompatible D := valueCompatible_gammaH M H D
  refine ⟨?_, ?_⟩
  · intro τ₀
    have hmem := PeriodDictionary.eventually_mem_chart_source D hVC τ₀
    have hbase : Tendsto (fun z : ℂ => (ofComplex z : ℍ)) (𝓝 (τ₀ : ℂ)) (𝓝 τ₀) := by
      have h := (ModularCurve.IntegralGammaAux.continuousAt_ofComplex τ₀.im_pos).tendsto
      rwa [UpperHalfPlane.ofComplex_apply] at h
    filter_upwards [hbase.eventually hmem] with z hz
    rwa [extChartAt_source_eq_surface_chart_source]
  · intro τ₀
    have h := PeriodDictionary.analyticAt_chart_pt D hVC τ₀
    have hfun : (fun z : ℂ =>
        extChartAt 𝓘(ℂ, ℂ) (D.pt τ₀) (D.pt (ofComplex z))) =
        fun z : ℂ => (AlgebraicCurve.surface
          (PeriodDictionary.CF (ModularCurve.xHFunctionField M H))).chart
            (D.pt τ₀) (D.pt (ofComplex z)) := by
      funext z
      exact extChartAt_eq_surface_chart (D.pt τ₀) (D.pt (ofComplex z))
    rw [hfun]
    exact h

/-- The unconditional `2πi`-normalized pullback law at `X_H(M)`. -/
theorem ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv_unconditional
    (D : PeriodDictionary.Dict M H) :
    PtPullbackCompatibleTwoPi M H D
      (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H) :=
  ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv M H D
    (valueCompatible_gammaH M H D) (ptChartedHolomorphic_gammaH M H D)

/-- The unnormalized pullback law forces every weight-two cusp form to vanish: the
`q`-expansion-normalized dictionary produces a factor `2πi`. -/
theorem ptPullbackCompatible_cuspFormFirstKindEquiv_implies_forall_eq_zero
    (D : PeriodDictionary.Dict M H)
    (hVC : PeriodDictionary.ValueCompatible D)
    (hholo : PeriodDictionary.PtChartedHolomorphic D)
    (hP : PeriodDictionary.PtPullbackCompatible D
      (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H)) :
    ∀ f : ModularCurve.SH M H, f = 0 := by
  intro f
  apply DFunLike.ext
  intro τ
  have h1 := (ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv M H D hVC hholo τ f).self_of_nhds
  have h2 := (hP τ f).self_of_nhds
  rw [UpperHalfPlane.ofComplex_apply] at h1 h2
  have hf_eq : (f : ℍ → ℂ) τ = (2 * ↑Real.pi * Complex.I) * (f : ℍ → ℂ) τ :=
    h2.symm.trans h1
  have hne : ((1 : ℂ) - 2 * ↑Real.pi * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hzero : (f : ℍ → ℂ) τ = 0 := by
    have hmul : ((1 : ℂ) - 2 * ↑Real.pi * Complex.I) * (f : ℍ → ℂ) τ = 0 := by
      rw [sub_mul, one_mul, ← hf_eq, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  simpa using hzero

/-- If all weight-two cusp forms vanish, the unnormalized pullback law holds. -/
theorem ptPullbackCompatible_cuspFormFirstKindEquiv_of_forall_eq_zero
    (D : PeriodDictionary.Dict M H)
    (hVC : PeriodDictionary.ValueCompatible D)
    (hholo : PeriodDictionary.PtChartedHolomorphic D)
    (hzero : ∀ f : ModularCurve.SH M H, f = 0) :
    PeriodDictionary.PtPullbackCompatible D
      (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H) := by
  intro τ f
  have h := ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv M H D hVC hholo τ f
  have hf : (f : ℍ → ℂ) = 0 := by
    rw [hzero f]
    rfl
  filter_upwards [h] with ζ hζ
  rw [hζ]
  simp [hf]

/-- Characterization of the unnormalized pullback law as the normalized law together with the vanishing of all weight-two cusp forms. -/
theorem ptPullbackCompatible_cuspFormFirstKindEquiv_iff_twoPi
    (D : PeriodDictionary.Dict M H)
    (hVC : PeriodDictionary.ValueCompatible D)
    (hholo : PeriodDictionary.PtChartedHolomorphic D) :
    PeriodDictionary.PtPullbackCompatible D
        (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H) ↔
      (PtPullbackCompatibleTwoPi M H D
          (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H) ∧
        ∀ f : ModularCurve.SH M H, f = 0) := by
  constructor
  · intro hP
    exact ⟨ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv M H D hVC hholo,
      ptPullbackCompatible_cuspFormFirstKindEquiv_implies_forall_eq_zero M H D hVC hholo hP⟩
  · rintro ⟨_, hzero⟩
    exact ptPullbackCompatible_cuspFormFirstKindEquiv_of_forall_eq_zero M H D hVC hholo hzero

end PeriodDictionary

/-
  Existence of an admissible equivariant primitive of a weight-2 cusp form.

  For `Γ ≤ SL(2, ℤ)` of finite index and `f : CuspForm Γ 2`, there is
  `F : ℍ → ℂ` with `ModularCurve.HasEquivariantPrimitiveOf Γ f F`: `F` is a
  primitive of `f`, vanishes at `∞`, is equivariant for `Γ` up to a constant,
  and is bounded at every cusp. The construction integrates `f` along `q`
  (`exists_primitive`), then checks that the `δ`-translate of the primitive
  differs from it by a constant (`sub_eq_const_of_forall_hasDerivAt`), using a
  common width `M` for all conjugates of `Γ`
  (`Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj`, ported in
  `ModularForms/SturmBound.lean`).

  Transcribed from
  `P2M/Sol/S_ModularCurve_exists_hasEquivariantPrimitiveOf.lean` (pinned
  `aa2d8b3`, 226 lines); the statement is the `Theorems/` wrapper's. The pin's
  construction helpers are `private` here, so the statement checker diffs only
  the headline. All of the analytic inputs (`cuspFunction` and its lemmas,
  `qParam`, `dslope`, `isExactOn_ball`/`with_val_at`, `hasStrictDerivAt_smul`,
  `periodic_comp_ofComplex`, `CuspFormClass.holo`/`zero_at_infty_slash`) are
  already available in the port or mathlib.

  It also hosts `periodMapOf_apply_eq_periodOf`, which the plan homes in
  `PeriodOf.lean`: that module cannot prove it, because the only proof is
  `exists_hasEquivariantPrimitiveOf` below and `PeriodOf.lean` is imported by
  this one. The statement is the pin's, unchanged.

  spec-pin: Theorems/Thm_ModularCurve_exists_hasEquivariantPrimitiveOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_hasEquivariantPrimitiveOf.lean   -- comparable copy
  spec-pin: Theorems/Thm_ModularCurve_periodMapOf_apply_eq_periodOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_periodMapOf_apply_eq_periodOf.lean   -- comparable copy
  spec-pin: Theorems/Thm_ModularCurve_periodAlongOf_smul_sub_periodAlongOf_eq_periodOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_periodAlongOf_smul_sub_periodAlongOf_eq_periodOf.lean   -- comparable copy
-/
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.ModularForms.Analytic.CuspBoundedness
import FLTForHuman.ModularForms.Gamma1Vanishing
import FLTForHuman.ModularForms.SturmBound
import FLTForHuman.ModularForms.QExpansionPrinciple
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups Real Manifold ModularForm
open UpperHalfPlane Filter Topology Complex Function Metric

namespace ModularCurve

namespace PrimitiveConstructionOf

local notation "𝕢" => Function.Periodic.qParam

private theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (𝕢 h) (2 * π * Complex.I / h * 𝕢 h z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * ↑π * Complex.I * w / ↑h)
      (2 * ↑π * Complex.I / ↑h) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * ↑π * Complex.I)).div_const (↑h : ℂ)
  have h2 := h1.cexp
  have hval : 2 * (π:ℂ) * Complex.I / ↑h * 𝕢 h z
      = cexp (2 * ↑π * Complex.I * z / ↑h) * (2 * ↑π * Complex.I / ↑h) := by
    simp only [Function.Periodic.qParam]
    ring
  rw [hval]
  exact h2

private theorem exists_primitive {h : ℝ} {g : ℍ → ℂ} (hh : 0 < h) (hper : Periodic (g ∘ ofComplex) h)
    (hhol : MDiff g) (hzero : IsZeroAtImInfty g) :
    ∃ G : ℍ → ℂ, (∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) ∧
      Tendsto G atImInfty (𝓝 0) := by
  have hbdd : IsBoundedAtImInfty g := hzero.isBoundedAtImInfty
  set Φ : ℂ → ℂ := cuspFunction h g with hΦ
  have hΦdiff : DifferentiableOn ℂ Φ (ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hper hhol hbdd
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ, cuspFunction_apply_zero hh (analyticAt_cuspFunction_zero hh hper hhol hbdd) hper]
    exact hzero.valueAtInfty_eq_zero
  set Φ₁ : ℂ → ℂ := dslope Φ 0 with hΦ₁
  have hΦ₁diff : DifferentiableOn ℂ Φ₁ (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hΦdiff
  have hΦ₁mul : ∀ q : ℂ, q * Φ₁ q = Φ q := fun q => by
    have := sub_smul_dslope Φ 0 q
    simpa [hΦ0, smul_eq_mul] using this
  obtain ⟨Ψ, hΨ0, hΨ⟩ := (hΦ₁diff.isExactOn_ball).with_val_at 0 0
  have hqball : ∀ τ : ℍ, 𝕢 h ↑τ ∈ ball (0:ℂ) 1 := by
    intro τ
    rw [mem_ball_zero_iff, Function.Periodic.norm_qParam]
    have him : (0:ℝ) < Complex.im ↑τ := τ.2
    calc Real.exp (-2 * π * Complex.im ↑τ / h) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by
            apply div_neg_of_neg_of_pos _ hh
            nlinarith [Real.pi_pos])
      _ = 1 := Real.exp_zero
  refine ⟨fun τ : ℍ => ↑h / (2 * π * Complex.I) * Ψ (𝕢 h ↑τ), fun τ => ?_, ?_⟩
  · have hchain : HasDerivAt (fun z : ℂ => ↑h / (2 * π * Complex.I) * Ψ (𝕢 h z)) (g τ) ↑τ := by
      have h1 : HasDerivAt (fun z : ℂ => Ψ (𝕢 h z))
          (Φ₁ (𝕢 h ↑τ) * (2 * π * Complex.I / h * 𝕢 h ↑τ)) ↑τ :=
        (hΨ _ (hqball τ)).comp (↑τ : ℂ) (hasDerivAt_qParam h ↑τ)
      have h2 := h1.const_mul (↑h / (2 * π * Complex.I))
      refine h2.congr_deriv ?_
      have hne : (↑h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
      have h3 : ↑h / (2 * ↑π * Complex.I) * (Φ₁ (𝕢 h ↑τ) * (2 * ↑π * Complex.I / ↑h * 𝕢 h ↑τ))
          = 𝕢 h ↑τ * Φ₁ (𝕢 h ↑τ) := by
        field_simp
      rw [h3, hΦ₁mul]
      exact eq_cuspFunction τ hh.ne' hper
    refine hchain.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  · have hΨcont : ContinuousAt Ψ 0 :=
      (hΨ 0 (mem_ball_self one_pos)).differentiableAt.continuousAt
    have hq0 : Tendsto (fun τ : ℍ => 𝕢 h ↑τ) atImInfty (𝓝 0) :=
      qParam_tendsto_atImInfty hh
    have : Tendsto (fun τ : ℍ => Ψ (𝕢 h ↑τ)) atImInfty (𝓝 (Ψ 0)) :=
      (hΨcont.tendsto).comp hq0
    rw [hΨ0] at this
    simpa using this.const_mul (↑h / (2 * π * Complex.I))

private theorem apply_eq_apply_of_hasDerivAt_zero {D : ℂ → ℂ}
    (hD : ∀ τ : ℍ, HasDerivAt D 0 ↑τ) (z w : ℍ) : D ↑z = D ↑w := by
  have hmem : ∀ σ : ℍ, (↑σ : ℂ) ∈ {c : ℂ | 0 < c.im} := fun σ => σ.2
  refine isOpen_upperHalfPlaneSet.is_const_of_fderiv_eq_zero
    ((convex_halfSpace_im_gt 0).isPreconnected)
    (fun x hx => ((hD ⟨x, hx⟩).differentiableAt).differentiableWithinAt)
    (fun x hx => ?_) (hmem z) (hmem w)
  have h0 := ((hD ⟨x, hx⟩).hasFDerivAt).fderiv
  rw [Pi.zero_apply, h0]
  ext1
  simp

private theorem sub_eq_const_of_forall_hasDerivAt {F G : ℂ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt F (f τ) ↑τ) (hG : ∀ τ : ℍ, HasDerivAt G (f τ) ↑τ) :
    ∃ c : ℂ, ∀ τ : ℍ, F ↑τ - G ↑τ = c := by
  refine ⟨F ↑UpperHalfPlane.I - G ↑UpperHalfPlane.I, fun τ => ?_⟩
  exact apply_eq_apply_of_hasDerivAt_zero
    (D := fun z => F z - G z) (fun σ => ((hF σ).fun_sub (hG σ)).congr_deriv (sub_self _)) τ UpperHalfPlane.I

private theorem hasDerivAt_smul_ofComplex (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ))
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0:ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; norm_num
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ))
      = fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ) := by
    funext z
    rw [MulAction.compHom_smul_def]
  rw [h2] at h1
  refine h1.congr_deriv ?_
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

private theorem hasDerivAt_comp_smul {G : ℍ → ℂ} {g : ℍ → ℂ}
    (hG : ∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => G (γ • ofComplex z)) ((g ∣[(2:ℤ)] γ) τ) ↑τ := by
  have hfun : (fun z : ℂ => G (γ • ofComplex z))
      = (G ∘ ofComplex) ∘ (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ)) := by
    funext z
    simp only [Function.comp_apply, ofComplex_apply]
  have houter : HasDerivAt (G ∘ ofComplex) (g (γ • τ))
      ((fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ)) ↑τ) := by
    simpa only [ofComplex_apply] using hG (γ • τ)
  have hcomp := houter.comp (↑τ : ℂ) (hasDerivAt_smul_ofComplex γ τ)
  rw [← hfun] at hcomp
  refine hcomp.congr_deriv ?_
  exact (ModularForm.SL_slash_apply (g : ℍ → ℂ) γ τ).symm

section Assembly

open CongruenceSubgroup Matrix.SpecialLinearGroup

variable {k : ℤ} {Γ : Subgroup SL(2, ℤ)} {F : Type*} [FunLike F ℍ ℂ] (f : F)

open scoped Pointwise in

private theorem exists_common_width (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ M : ℕ, 0 < M ∧ ∀ δ : SL(2, ℤ), (M : ℝ) ∈ Subgroup.strictPeriods
      (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ δ)⁻¹ •
        (Γ : Subgroup (GL (Fin 2) ℝ))) := by
  obtain ⟨M, hM, h⟩ :=
    Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj (Γ : Subgroup (GL (Fin 2) ℝ))
  refine ⟨M, hM, fun δ => ?_⟩
  have := h δ⁻¹
  rwa [map_inv] at this

open scoped Pointwise in
private theorem periodic_slash_comp_ofComplex {M : ℕ}
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (δ : SL(2, ℤ))
    (hM : (M : ℝ) ∈ Subgroup.strictPeriods
      (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ δ)⁻¹ •
        (Γ : Subgroup (GL (Fin 2) ℝ)))) :
    Periodic (((f : ℍ → ℂ) ∣[k] δ) ∘ ofComplex) (M : ℝ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex
    (SlashInvariantForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ δ)) hM

private theorem SL_slash_eq_self_of_mem [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) : (f : ℍ → ℂ) ∣[k] γ = f :=
  SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)

variable [Γ.FiniteIndex] [CuspFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) 2]

private theorem exists_equivariantPrimitive :
    ∃ Fprim : ℍ → ℂ,
      (∀ τ : ℍ, HasDerivAt (Fprim ∘ ofComplex) (f τ) ↑τ) ∧
      Tendsto Fprim atImInfty (𝓝 0) ∧
      ModularCurve.Period.IsEquivariantPrimitive Γ Fprim ∧
      ∀ δ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun w : ℍ => Fprim (δ • w)) atImInfty (𝓝 L) := by
  obtain ⟨M, hM, hwidth⟩ := exists_common_width Γ
  have hN : (0:ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmaster : ∀ δ : SL(2, ℤ), ∃ G : ℍ → ℂ,
      (∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (((f : ℍ → ℂ) ∣[(2:ℤ)] δ) τ) ↑τ) ∧
      Tendsto G atImInfty (𝓝 0) := fun δ =>
    exists_primitive hN (periodic_slash_comp_ofComplex f δ (hwidth δ))
      ((CuspFormClass.holo f).slash 2 _) (CuspFormClass.zero_at_infty_slash f δ)
  obtain ⟨Fprim, hFprim, hFprim0⟩ := hmaster 1
  have hFf : ∀ τ : ℍ, HasDerivAt (Fprim ∘ ofComplex) (f τ) ↑τ := by
    intro τ
    simpa using hFprim τ
  refine ⟨Fprim, hFf, hFprim0, ?_, ?_⟩
  · intro γ
    have hslash : ((f : ℍ → ℂ) ∣[(2:ℤ)] (γ : SL(2, ℤ))) = f := SL_slash_eq_self_of_mem f γ.2
    have hchain : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => Fprim ((γ : SL(2, ℤ)) • ofComplex z))
        (f τ) ↑τ := by
      intro τ
      have := hasDerivAt_comp_smul hFf (γ : SL(2, ℤ)) τ
      rwa [hslash] at this
    obtain ⟨c, hc⟩ := sub_eq_const_of_forall_hasDerivAt hchain hFf
    exact ⟨c, fun z => by simpa using hc z⟩
  · intro δ
    obtain ⟨Gδ, hGδ, hGδ0⟩ := hmaster δ
    have hchain : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => Fprim (δ • ofComplex z))
        (((f : ℍ → ℂ) ∣[(2:ℤ)] δ) τ) ↑τ := fun τ => hasDerivAt_comp_smul hFf δ τ
    obtain ⟨c, hc⟩ := sub_eq_const_of_forall_hasDerivAt hchain hGδ
    refine ⟨c, ?_⟩
    have h1 : (fun w : ℍ => Fprim (δ • w)) = fun w : ℍ => (Gδ ∘ ofComplex) ↑w + c := by
      funext w
      have := hc w
      simp only [ofComplex_apply] at this ⊢
      linear_combination this
    rw [h1]
    have : Tendsto (fun w : ℍ => (Gδ ∘ ofComplex) ↑w) atImInfty (𝓝 0) := by
      simpa [Function.comp_def, ofComplex_apply] using hGδ0
    simpa using this.add_const c

end Assembly

private theorem main (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (f : CuspForm Γ 2) :
    ∃ F : ℍ → ℂ, HasEquivariantPrimitiveOf Γ f F :=
  exists_equivariantPrimitive f

end PrimitiveConstructionOf

/-- **Existence of an admissible equivariant primitive of a weight-2 cusp form.**
The pin's `ModularCurve.exists_hasEquivariantPrimitiveOf`, with the statement of
the `Theorems/` wrapper. -/
theorem exists_hasEquivariantPrimitiveOf (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (f : CuspForm Γ 2) :
    ∃ F : UpperHalfPlane → ℂ, ModularCurve.HasEquivariantPrimitiveOf Γ f F :=
  PrimitiveConstructionOf.main Γ f

/-- The segment period vanishes on a degenerate segment. -/
theorem periodAlongOf_self (Γ : Subgroup SL(2, ℤ)) (τ : ℍ) (f : CuspForm Γ 2) :
    ModularCurve.periodAlongOf Γ τ τ f = 0 := by
  rw [ModularCurve.periodAlongOf_apply]
  simp

/-- The segment period is additive in its endpoints: a path from `a` to `c` is a path from `a` to
`b` followed by one from `b` to `c`. -/
theorem periodAlongOf_endpoints (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (a b c : ℍ) :
    ModularCurve.periodAlongOf Γ b c f =
      ModularCurve.periodAlongOf Γ a c f - ModularCurve.periodAlongOf Γ a b f := by
  obtain ⟨F, hF⟩ := exists_hasEquivariantPrimitiveOf Γ f
  rw [ModularCurve.periodAlongOf_eq_sub _ f hF.1 b c,
    ModularCurve.periodAlongOf_eq_sub _ f hF.1 a c,
    ModularCurve.periodAlongOf_eq_sub _ f hF.1 a b]
  ring

/-- Moving the endpoint of a period path by an element of `Γ` adds `periodOf γ`: the
period of an equivariant primitive is additive in the endpoint. -/
theorem periodAlongOf_smul_sub_periodAlongOf_eq_periodOf (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (γ : Γ) (τ : UpperHalfPlane) :
    periodAlongOf Γ UpperHalfPlane.I ((γ : SL(2, ℤ)) • τ) - periodAlongOf Γ UpperHalfPlane.I τ
      = periodOf Γ γ := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨F, hF⟩ := exists_hasEquivariantPrimitiveOf Γ f
  rw [LinearMap.sub_apply,
    periodAlongOf_eq_sub Γ f hF.1 UpperHalfPlane.I _,
    periodAlongOf_eq_sub Γ f hF.1 UpperHalfPlane.I τ,
    periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f hF γ]
  linear_combination hF.2.2.1.sub_eq_period γ τ - hF.2.2.1.sub_eq_period γ UpperHalfPlane.I

/-- The period map's value on `γ` is `periodOf γ f` — the bridge from the period
homomorphism to the period lattice. -/
theorem periodMapOf_apply_eq_periodOf (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (f : CuspForm Γ 2) (γ : Γ) :
    ModularCurve.periodMapOf Γ f (Additive.ofMul γ) = ModularCurve.periodOf Γ γ f := by
  obtain ⟨F, hF⟩ := exists_hasEquivariantPrimitiveOf Γ f
  obtain ⟨F₀, h₀, hp⟩ := ModularCurve.periodMapOf_def Γ f hF
  rw [hp, ModularCurve.Period.IsEquivariantPrimitive.periodHom_apply,
    ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f h₀ γ]
  rfl

end ModularCurve

end

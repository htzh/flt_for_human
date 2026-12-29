/-
  # Exponential decay of the slash of `realizeOf a · (realizeOf x)'`

  For `Γ ≤ SL(2, ℤ)` of finite index with `T ∈ Γ`, two elements `a`, `x` of the `q`-expansion
  model `CF` of the function field of `X(Γ)`, and `y` the `j`-line, the slash by
  `σ ∈ SL(2, ℤ)` of `τ ↦ realizeOf Γ a τ · deriv (realizeOf Γ x) τ` is
  `O (exp (-δ · im τ))` at the cusp for some `δ > 0`, provided the differential `a · dx` has no
  pole at any place at which `y` is not integral.

  The engine is the `q`-chart `T` of the cusp of the conjugate group `σ Γ σ⁻¹`, on which a
  modular form of level `Γ` reads as the analytic function
  `Phi f σ = cuspFunction (wd Γ) (f ∣[k] σ)` — the same function the `LevelN` cusp engine calls
  `cf`, stated for a slash of a level-`Γ` form rather than for a member of `ring N`.  `Psi` is the
  quotient `Phi g / Phi h` of a
  presentation `x * qL h = qL g`, `F` the realisation of `x` read on that chart, and `nu` the
  order of `F` at `0`.  `Place.exists_of_orderMap` turns `nu` into a place of `CF` at the cusp,
  where the hypothesis that `a · dx` has no pole makes the coefficient `c` of the identity
  `a · dx = c · dπ` regular; the chain rule through the chart (`slash_eventuallyEq`) then reads
  the slash of `realizeOf a · (realizeOf x)'` as `κ · qParam · (Psi a · (Psi x)')`, and
  `isBigO_qParam` compares `qParam` with the exponential.

  The statement is the pin's
  `ModularCurve.exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg`.
  Its premises are the tree's: the multiplier `wd Γ` is the public
  `ModularCurve.IntegralFiniteIndex.wd` (defeq to the pin's `Γ.normalCore.index`), the
  presentations come from `UnramifiedGamma.Pres`, `realizeOf_eq_div`, `G`, `H` and
  `jqModC_mul_qL_H` from `ComplexPlaceDictionaryOf`, the cusp chart of a slash
  (`slash_periodic`, `slash_mdiff`, `slash_bddAtImInfty`, `qExpansion_slash_ne_zero`) from
  `RealizeTendsto`, `exists_analyticAt_eventuallyEq` and the germ-ring derivation from
  `GermRing`, and the place from `Place.exists_of_orderMap`.  Only the headline is public; every
  other declaration is a proof step.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg.lean
-/
module

public import FLTForHuman.ModularCurve.Period.RealizeTendsto
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryPoint
public import FLTForHuman.ModularCurve.LevelN.Differentials
public import FLTForHuman.ModularCurve.Period.RealizeOfMeromorphic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter Function
open scoped MatrixGroups Topology Manifold ModularForm Pointwise

namespace ModularCurve

namespace RealizeDerivSlashDecay

open ModularCurve.IntegralFiniteIndex
open ComplexPlaceDictionaryOf.RealizeDerivOfAux (pres rz)

local notation "CF" => ComplexPlaceDictionaryOf.RamEqCard.CF

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [hTΓ : Fact (ModularGroup.T ∈ Γ)]

/-! ### The `q`-chart at the cusp of a conjugate -/

/-- The chart of the cusp of the conjugate group by `σ`: the point of `ℍ` whose `q`-parameter
`qParam (wd Γ)` is `q`. -/
private def T (q : ℂ) : ℍ := ofComplex (Periodic.invQParam (wd Γ : ℝ) q)

private theorem tendsto_T : Tendsto (T Γ) (𝓝[≠] (0 : ℂ)) atImInfty :=
  tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto (wd_pos Γ))

private theorem tendsto_qParam :
    Tendsto (fun τ : ℍ => Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) atImInfty (𝓝[≠] (0 : ℂ)) :=
  (Periodic.qParam_tendsto (wd_pos Γ)).comp tendsto_coe_atImInfty

private theorem cuspFunction_eq_T {N : ℝ} (Fn : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspFunction N Fn q = Fn (ofComplex (Periodic.invQParam N q)) := by
  rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hq]
  rfl

private theorem norm_qParam_lt_one' {N : ℝ} (hN : 0 < N) (τ : ℍ) :
    ‖Periodic.qParam N (τ : ℂ)‖ < 1 := by
  have h := (Periodic.norm_qParam_lt_iff hN 0 (τ : ℂ)).mpr (by simpa using τ.im_pos)
  simpa using h

private theorem div_slash_eq {k : ℤ} (g h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (σ : SL(2, ℤ)) (τ : ℍ) :
    (⇑g ∣[k] σ) τ / (⇑h ∣[k] σ) τ = g (σ • τ) / h (σ • τ) := by
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, mul_div_mul_right]
  exact zpow_ne_zero _ (denom_ne_zero _ _)

private theorem apply_smul_ne_zero_of_slash_ne_zero {k : ℤ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (σ : SL(2, ℤ)) {τ : ℍ}
    (hτ : (⇑f ∣[k] σ) τ ≠ 0) : f (σ • τ) ≠ 0 := by
  rw [ModularForm.SL_slash_apply] at hτ
  exact left_ne_zero_of_mul hτ

/-! ### The cusp chart of a slash -/

/-- The cusp function of the slash of `f` by `σ`: the modular form `f` of level `Γ`, read at the
cusp of the conjugate group by `σ` in the chart `T`. -/
private def Phi {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (σ : SL(2, ℤ)) : ℂ → ℂ :=
  cuspFunction (wd Γ : ℝ) (⇑f ∣[k] σ)

private theorem analyticAt_Phi {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (σ : SL(2, ℤ)) : AnalyticAt ℂ (Phi Γ f σ) 0 :=
  analyticAt_cuspFunction_zero (wd_pos Γ) (RealizeTendsto.CuspLimit.slash_periodic f σ)
    (RealizeTendsto.CuspLimit.slash_mdiff f σ) (RealizeTendsto.CuspLimit.slash_bddAtImInfty f σ)

private theorem Phi_qParam {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (σ : SL(2, ℤ)) (τ : ℍ) :
    Phi Γ f σ (Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) = (⇑f ∣[k] σ) τ :=
  eq_cuspFunction τ (wd_pos Γ).ne' (RealizeTendsto.CuspLimit.slash_periodic f σ)

private theorem Phi_eq_T {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (σ : SL(2, ℤ)) {q : ℂ} (hq : q ≠ 0) : Phi Γ f σ q = (⇑f ∣[k] σ) (T Γ q) :=
  cuspFunction_eq_T _ hq

private theorem Phi_zero {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (σ : SL(2, ℤ)) : Phi Γ f σ 0 = valueAtInfty (⇑f ∣[k] σ) :=
  cuspFunction_apply_zero (wd_pos Γ) (analyticAt_Phi Γ f σ)
    (RealizeTendsto.CuspLimit.slash_periodic f σ)

private theorem differentiableAt_Phi {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (σ : SL(2, ℤ)) {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ (Phi Γ f σ) q :=
  differentiableAt_cuspFunction (wd_pos Γ) (RealizeTendsto.CuspLimit.slash_periodic f σ)
    (RealizeTendsto.CuspLimit.slash_mdiff f σ) (RealizeTendsto.CuspLimit.slash_bddAtImInfty f σ) hq

private theorem eventually_slash_ne_zero {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : f ≠ 0) (σ : SL(2, ℤ)) : ∀ᶠ τ in atImInfty, (⇑f ∣[k] σ) τ ≠ 0 :=
  RealizeTendsto.CuspLimit.eventually_ne_zero_atImInfty
    (RealizeTendsto.CuspLimit.slash_periodic f σ) (RealizeTendsto.CuspLimit.slash_mdiff f σ)
    (RealizeTendsto.CuspLimit.slash_bddAtImInfty f σ)
    (RealizeTendsto.CuspLimit.qExpansion_slash_ne_zero f σ hf)

private theorem eventually_apply_smul_ne_zero {k : ℤ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (hf : f ≠ 0) (σ : SL(2, ℤ)) :
    ∀ᶠ τ in atImInfty, f (σ • τ) ≠ 0 :=
  (eventually_slash_ne_zero Γ f hf σ).mono fun _ hτ =>
    apply_smul_ne_zero_of_slash_ne_zero Γ f σ hτ

/-- A holomorphic, periodic and cusp-bounded `P : ℍ → ℂ` whose cusp function vanishes near `0` is
zero. -/
private theorem eq_zero_of_eventuallyEq_zero {N : ℝ} (hN : 0 < N) {P : ℍ → ℂ}
    (hP : Periodic (P ∘ ofComplex) N) (dP : MDiff P) (bP : IsBoundedAtImInfty P)
    (hev : ∀ᶠ q in 𝓝 (0 : ℂ), cuspFunction N P q = 0) : P = 0 := by
  have hball : AnalyticOnNhd ℂ (cuspFunction N P) (Metric.ball 0 1) :=
    (differentiableOn_cuspFunction_ball hN hP dP bP).analyticOnNhd Metric.isOpen_ball
  have hz := hball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) hev
  funext τ
  rw [← eq_cuspFunction τ hN.ne' hP]
  exact hz (by simpa using norm_qParam_lt_one' hN τ)

private theorem Phi_eventually_ne_zero {k : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : f ≠ 0) (σ : SL(2, ℤ)) : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Phi Γ f σ q ≠ 0 := by
  rcases (analyticAt_Phi Γ f σ).eventually_eq_zero_or_eventually_ne_zero with hev | hev
  · exfalso
    have hP : (⇑f ∣[k] σ) = 0 :=
      eq_zero_of_eventuallyEq_zero (wd_pos Γ) (RealizeTendsto.CuspLimit.slash_periodic f σ)
        (RealizeTendsto.CuspLimit.slash_mdiff f σ)
        (RealizeTendsto.CuspLimit.slash_bddAtImInfty f σ) hev
    obtain ⟨τ, hτ⟩ := (eventually_slash_ne_zero Γ f hf σ).exists
    exact hτ (congrFun hP τ)
  · exact hev

private theorem meromorphicOrderAt_Phi_ne_top {k : ℤ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (hf : f ≠ 0) (σ : SL(2, ℤ)) :
    meromorphicOrderAt (Phi Γ f σ) 0 ≠ ⊤ :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (analyticAt_Phi Γ f σ).meromorphicAt).mpr
    (Phi_eventually_ne_zero Γ f hf σ)

/-! ### Derivative of the chart -/

private abbrev moeb (γ : SL(2, ℤ)) (z : ℂ) : ℂ := ((γ • ofComplex z : ℍ) : ℂ)

private theorem moeb_coe (γ : SL(2, ℤ)) (τ : ℍ) : moeb γ ↑τ = ((γ • τ : ℍ) : ℂ) := by
  rw [moeb, ofComplex_apply]

private theorem hasDerivAt_moeb (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (moeb γ) (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0 : ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; norm_num
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ)) = moeb γ := by
    funext z
    rw [moeb, MulAction.compHom_smul_def]
  rw [h2] at h1
  refine h1.congr_deriv ?_
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

private theorem hasDerivAt_qParam' (h : ℝ) (z : ℂ) :
    HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * (2 * ↑Real.pi * Complex.I / h)) z :=
  LevelN.CuspVanish.hasDerivAt_qParam h z

private theorem slash_two_apply (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[(2 : ℤ)] γ) τ =
      f (γ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) :=
  ModularForm.SL_slash_apply f γ τ

/-! ### The realisation of the field on the chart -/

/-- The realisation `realizeOf Γ x` read on the chart `T` of the cusp of the conjugate group by
`σ`. -/
private def F (x : LaurentSeries ℂ) (σ : SL(2, ℤ)) : ℂ → ℂ :=
  fun q => realizeOf Γ x (σ • T Γ q)

/-- The quotient of the charts of the two members of a presentation: `realizeOf Γ x` on the chart
of `σ`. -/
private abbrev Psi {x : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x) (σ : SL(2, ℤ)) : ℂ → ℂ :=
  Phi Γ P.g σ / Phi Γ P.h σ

private theorem differentiableAt_Psi {x : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x)
    (σ : SL(2, ℤ)) {q : ℂ} (hq : ‖q‖ < 1) (h0 : Phi Γ P.h σ q ≠ 0) :
    DifferentiableAt ℂ (Psi Γ P σ) q :=
  (differentiableAt_Phi Γ P.g σ hq).div (differentiableAt_Phi Γ P.h σ hq) h0

private theorem realize_smul_eventuallyEq {x : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x)
    (σ : SL(2, ℤ)) :
    ∀ᶠ τ in atImInfty, realizeOf Γ x (σ • τ) = P.g (σ • τ) / P.h (σ • τ) :=
  (eventually_apply_smul_ne_zero Γ P.h P.h_ne σ).mono fun τ hτ =>
    realizeOf_eq_div Γ hTΓ.out P.g P.h x P.eq (σ • τ) hτ

private theorem F_eventuallyEq {x : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x)
    (σ : SL(2, ℤ)) : F Γ x σ =ᶠ[𝓝[≠] (0 : ℂ)] Psi Γ P σ := by
  filter_upwards [(tendsto_T Γ).eventually (realize_smul_eventuallyEq Γ P σ), self_mem_nhdsWithin]
    with q hq hq0
  change realizeOf Γ x (σ • T Γ q) = Phi Γ P.g σ q / Phi Γ P.h σ q
  rw [hq, Phi_eq_T Γ P.g σ hq0, Phi_eq_T Γ P.h σ hq0,
    div_slash_eq Γ P.g P.h σ (T Γ q)]

private theorem meromorphicAt_F {x : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x)
    (σ : SL(2, ℤ)) : MeromorphicAt (F Γ x σ) 0 :=
  ((analyticAt_Phi Γ P.g σ).meromorphicAt.div (analyticAt_Phi Γ P.h σ).meromorphicAt).congr
    (F_eventuallyEq Γ P σ).symm

private theorem F_mul_eventuallyEq {x y : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x)
    (Q : UnramifiedGamma.Pres Γ y) (σ : SL(2, ℤ)) :
    F Γ (x * y) σ =ᶠ[𝓝[≠] (0 : ℂ)] F Γ x σ * F Γ y σ := by
  filter_upwards [(tendsto_T Γ).eventually
      (realize_smul_eventuallyEq Γ (UnramifiedGamma.Pres.mul hTΓ.out P Q) σ),
    (tendsto_T Γ).eventually (realize_smul_eventuallyEq Γ P σ),
    (tendsto_T Γ).eventually (realize_smul_eventuallyEq Γ Q σ), self_mem_nhdsWithin]
    with q h1 h2 h3 hq0
  rw [Pi.mul_apply]
  change realizeOf Γ (x * y) (σ • T Γ q) =
    realizeOf Γ x (σ • T Γ q) * realizeOf Γ y (σ • T Γ q)
  rw [h2, h3, h1]
  show ((UnramifiedGamma.Pres.mul hTΓ.out P Q).g : ℍ → ℂ) (σ • T Γ q) /
      ((UnramifiedGamma.Pres.mul hTΓ.out P Q).h : ℍ → ℂ) (σ • T Γ q) =
    (P.g (σ • T Γ q) / P.h (σ • T Γ q)) * (Q.g (σ • T Γ q) / Q.h (σ • T Γ q))
  rw [ModularForm.coe_mul, ModularForm.coe_mul, Pi.mul_apply, Pi.mul_apply, mul_div_mul_comm]

private theorem F_add_eventuallyEq {x y : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x)
    (Q : UnramifiedGamma.Pres Γ y) (σ : SL(2, ℤ)) :
    F Γ (x + y) σ =ᶠ[𝓝[≠] (0 : ℂ)] F Γ x σ + F Γ y σ := by
  filter_upwards [(tendsto_T Γ).eventually
      (realize_smul_eventuallyEq Γ (UnramifiedGamma.Pres.add hTΓ.out P Q) σ),
    (tendsto_T Γ).eventually (realize_smul_eventuallyEq Γ P σ),
    (tendsto_T Γ).eventually (realize_smul_eventuallyEq Γ Q σ),
    (tendsto_T Γ).eventually (eventually_apply_smul_ne_zero Γ P.h P.h_ne σ),
    (tendsto_T Γ).eventually (eventually_apply_smul_ne_zero Γ Q.h Q.h_ne σ),
    self_mem_nhdsWithin] with q h1 h2 h3 hP hQ hq0
  rw [Pi.add_apply]
  change realizeOf Γ (x + y) (σ • T Γ q) =
    realizeOf Γ x (σ • T Γ q) + realizeOf Γ y (σ • T Γ q)
  rw [h2, h3, h1]
  show ((UnramifiedGamma.Pres.add hTΓ.out P Q).g : ℍ → ℂ) (σ • T Γ q) /
      ((UnramifiedGamma.Pres.add hTΓ.out P Q).h : ℍ → ℂ) (σ • T Γ q) =
    P.g (σ • T Γ q) / P.h (σ • T Γ q) + Q.g (σ • T Γ q) / Q.h (σ • T Γ q)
  rw [FunLike.coe_add, Pi.add_apply, ModularForm.coe_mul, ModularForm.coe_mul,
    ModularForm.coe_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    div_add_div _ _ hP hQ,
    mul_comm ((P.h : ℍ → ℂ) (σ • T Γ q)) ((Q.g : ℍ → ℂ) (σ • T Γ q))]

private theorem F_const_eventuallyEq (c : ℂ) (σ : SL(2, ℤ)) :
    F Γ (algebraMap ℂ (LaurentSeries ℂ) c) σ =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => c := by
  filter_upwards [(tendsto_T Γ).eventually
      (realize_smul_eventuallyEq Γ (UnramifiedGamma.Pres.const hTΓ.out c) σ),
    self_mem_nhdsWithin] with q h1 hq0
  change realizeOf Γ (algebraMap ℂ (LaurentSeries ℂ) c) (σ • T Γ q) = c
  rw [h1]
  show ((UnramifiedGamma.Pres.const hTΓ.out c).g : ℍ → ℂ) (σ • T Γ q) /
      ((UnramifiedGamma.Pres.const hTΓ.out c).h : ℍ → ℂ) (σ • T Γ q) = c
  rw [show (UnramifiedGamma.Pres.const hTΓ.out c).h
      = (1 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0) from rfl,
    ModularForm.one_coe_eq_one, Pi.one_apply, div_one]
  rw [show (UnramifiedGamma.Pres.const hTΓ.out c).g
      = c • (1 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0) from rfl,
    FunLike.coe_smul, Pi.smul_apply, ModularForm.one_coe_eq_one, Pi.one_apply, smul_eq_mul,
    mul_one]

variable {F₀ : IntermediateField ℚ (LaurentSeries ℚ)} [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]

private theorem differentiableAt_rz {x : CF F₀}
    (P : UnramifiedGamma.Pres Γ (x : LaurentSeries ℂ)) (w : ℍ) (hw : P.h w ≠ 0) :
    DifferentiableAt ℂ (rz Γ x) (w : ℂ) := by
  have hg := UnramifiedGamma.analyticAt_comp_ofComplex P.g w
  have hh := UnramifiedGamma.analyticAt_comp_ofComplex P.h w
  have hw' : (fun z : ℂ => (P.h : ℍ → ℂ) (ofComplex z)) (w : ℂ) ≠ 0 := by
    simpa only [ofComplex_apply] using hw
  refine (hg.div hh hw').differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [hh.continuousAt.eventually_ne hw'] with z hz
  exact realizeOf_eq_div Γ hTΓ.out P.g P.h (x : LaurentSeries ℂ) P.eq (ofComplex z) hz

private theorem eventually_differentiableAt_F (σ : SL(2, ℤ)) (x : CF F₀) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F Γ (x : LaurentSeries ℂ) σ) q := by
  have hball : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖q‖ < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
      with q hq
    rwa [mem_ball_zero_iff] at hq
  filter_upwards [LevelN.HolDiff.eventually_eventuallyEq_nhds (F_eventuallyEq Γ (pres Γ x) σ),
    Phi_eventually_ne_zero Γ (pres Γ x).h (pres Γ x).h_ne σ, hball] with q hq hh hq1
  exact (differentiableAt_Psi Γ (pres Γ x) σ hq1 hh).congr_of_eventuallyEq hq

/-- The realisation of the field `CF` in the germ ring at `0` along the chart of `σ`. -/
@[instance_reducible]
private def realization (σ : SL(2, ℤ)) : GermRing.Realization (𝓝[≠] (0 : ℂ)) (CF F₀) where
  toFun x := F Γ (x : LaurentSeries ℂ) σ
  map_one := by
    have h := F_const_eventuallyEq Γ 1 σ
    simpa using h
  map_zero := by
    have h := F_const_eventuallyEq Γ 0 σ
    simpa using h
  map_add x y := by
    show F Γ ((x + y : CF F₀) : LaurentSeries ℂ) σ =ᶠ[𝓝[≠] (0 : ℂ)]
      F Γ (x : LaurentSeries ℂ) σ + F Γ (y : LaurentSeries ℂ) σ
    simpa only [IntermediateField.coe_add] using F_add_eventuallyEq Γ (pres Γ x) (pres Γ y) σ
  map_mul x y := by
    show F Γ ((x * y : CF F₀) : LaurentSeries ℂ) σ =ᶠ[𝓝[≠] (0 : ℂ)]
      F Γ (x : LaurentSeries ℂ) σ * F Γ (y : LaurentSeries ℂ) σ
    simpa only [IntermediateField.coe_mul] using F_mul_eventuallyEq Γ (pres Γ x) (pres Γ y) σ
  map_const c := F_const_eventuallyEq Γ c σ
  differentiable x := eventually_differentiableAt_F Γ σ x
  deriv_congr h := LevelN.HolDiff.deriv_eventuallyEq_nhdsNE h

private theorem smul_D_eventuallyEq (σ : SL(2, ℤ)) {a x c π : CF F₀}
    (h : a • KaehlerDifferential.D ℂ (CF F₀) x = c • KaehlerDifferential.D ℂ (CF F₀) π) :
    (fun q => F Γ (a : LaurentSeries ℂ) σ q * deriv (F Γ (x : LaurentSeries ℂ) σ) q)
      =ᶠ[𝓝[≠] (0 : ℂ)]
      fun q => F Γ (c : LaurentSeries ℂ) σ q * deriv (F Γ (π : LaurentSeries ℂ) σ) q := by
  exact GermRing.Realization.smul_D_eq_smul_D_eventuallyEq (R := realization Γ σ) h

/-! ### The order of the realisation at the cusp -/

/-- The order at `0` of the realisation of `x`, read on the chart of `σ`. -/
private def nu (σ : SL(2, ℤ)) (x : CF F₀) : WithTop ℤ :=
  meromorphicOrderAt (F Γ (x : LaurentSeries ℂ) σ) 0

private theorem nu_mul (σ : SL(2, ℤ)) (x y : CF F₀) :
    nu Γ σ (x * y) = nu Γ σ x + nu Γ σ y := by
  show meromorphicOrderAt (F Γ ((x : LaurentSeries ℂ) * (y : LaurentSeries ℂ)) σ) 0 = _
  rw [meromorphicOrderAt_congr (F_mul_eventuallyEq Γ (pres Γ x) (pres Γ y) σ),
    meromorphicOrderAt_mul (meromorphicAt_F Γ (pres Γ x) σ) (meromorphicAt_F Γ (pres Γ y) σ)]
  rfl

private theorem nu_add (σ : SL(2, ℤ)) (x y : CF F₀) :
    min (nu Γ σ x) (nu Γ σ y) ≤ nu Γ σ (x + y) := by
  show min (meromorphicOrderAt (F Γ (x : LaurentSeries ℂ) σ) 0)
      (meromorphicOrderAt (F Γ (y : LaurentSeries ℂ) σ) 0) ≤
    meromorphicOrderAt (F Γ ((x : LaurentSeries ℂ) + (y : LaurentSeries ℂ)) σ) 0
  rw [meromorphicOrderAt_congr (F_add_eventuallyEq Γ (pres Γ x) (pres Γ y) σ)]
  exact meromorphicOrderAt_add (meromorphicAt_F Γ (pres Γ x) σ) (meromorphicAt_F Γ (pres Γ y) σ)

private theorem nu_algebraMap (σ : SL(2, ℤ)) (c : ℂ) (hc : c ≠ 0) :
    nu Γ σ (algebraMap ℂ (CF F₀) c) = 0 := by
  classical
  show meromorphicOrderAt (F Γ (algebraMap ℂ (LaurentSeries ℂ) c) σ) 0 = 0
  rw [meromorphicOrderAt_congr (F_const_eventuallyEq Γ c σ), meromorphicOrderAt_const]
  simp [hc]

private theorem nu_eq_top_iff (σ : SL(2, ℤ)) (x : CF F₀) : nu Γ σ x = ⊤ ↔ x = 0 := by
  constructor
  · intro hx
    have hzero : ∀ᶠ q in 𝓝[≠] (0 : ℂ), F Γ (x : LaurentSeries ℂ) σ q = 0 :=
      meromorphicOrderAt_eq_top_iff.mp hx
    have hg0 : (pres Γ x).g = 0 := by
      by_contra hne
      have hne' : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Phi Γ (pres Γ x).g σ q ≠ 0 :=
        Phi_eventually_ne_zero Γ (pres Γ x).g hne σ
      have hzero' : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Phi Γ (pres Γ x).g σ q = 0 := by
        filter_upwards [hzero, F_eventuallyEq Γ (pres Γ x) σ,
          Phi_eventually_ne_zero Γ (pres Γ x).h (pres Γ x).h_ne σ] with q hq hpq hhq
        rw [hpq] at hq
        rcases div_eq_zero_iff.mp hq with h | h
        · exact h
        · exact absurd h hhq
      obtain ⟨q, h1, h2⟩ := (hne'.and hzero').exists
      exact h1 h2
    have heq := (pres Γ x).eq
    rw [hg0] at heq
    have hqL0 : UnramifiedGamma.qL
        (0 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (pres Γ x).k) = 0 := by
      simp [UnramifiedGamma.qL, UpperHalfPlane.qExpansion_zero]
    rw [hqL0, mul_eq_zero] at heq
    rcases heq with h | h
    · exact Subtype.ext h
    · exact absurd h (UnramifiedGamma.qL_ne_zero hTΓ.out (pres Γ x).h (pres Γ x).h_ne)
  · rintro rfl
    have hz : ((0 : CF F₀) : LaurentSeries ℂ) = algebraMap ℂ (LaurentSeries ℂ) 0 := by
      rw [map_zero]
      rfl
    have h0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), F Γ ((0 : CF F₀) : LaurentSeries ℂ) σ q = 0 := by
      filter_upwards [F_const_eventuallyEq Γ 0 σ] with q hq
      rwa [← hz] at hq
    exact meromorphicOrderAt_eq_top_iff.mpr h0

private theorem nu_ne_top (σ : SL(2, ℤ)) {x : CF F₀} (hx : x ≠ 0) : nu Γ σ x ≠ ⊤ :=
  fun h => hx ((nu_eq_top_iff Γ σ x).mp h)

private theorem nu_one (σ : SL(2, ℤ)) : nu Γ σ (1 : CF F₀) = 0 := by
  rw [← map_one (algebraMap ℂ (CF F₀))]
  exact nu_algebraMap Γ σ 1 one_ne_zero

/-! ### A place of the field at the cusp -/

private theorem y_ne_zero {y : CF F₀} (hy : (y : LaurentSeries ℂ) = jqModC ℂ) : y ≠ 0 := by
  intro h
  have h1 : ((y : CF F₀) : LaurentSeries ℂ) = 0 := by rw [h]; rfl
  have h3 := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) (h1.symm.trans hy)
  rw [HahnSeries.coeff_zero, coeff_jqModC_neg_one ℂ] at h3
  exact zero_ne_one h3

/-- The presentation of the `j`-line: `E₄ ^ 3` over the discriminant. -/
private def PX {y : CF F₀} (hy : (y : LaurentSeries ℂ) = jqModC ℂ) :
    UnramifiedGamma.Pres Γ (y : LaurentSeries ℂ) where
  k := 12
  g := ComplexPlaceDictionaryOf.G Γ
  h := ComplexPlaceDictionaryOf.H Γ
  h_ne := ComplexPlaceDictionaryOf.H_ne_zero Γ
  eq := by
    rw [hy]
    exact ComplexPlaceDictionaryOf.jqModC_mul_qL_H Γ

private theorem slash_eq_self_of_levelOne {k : ℤ} (f : ModularForm 𝒮ℒ k) (σ : SL(2, ℤ)) :
    ⇑f ∣[k] σ = ⇑f :=
  SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ σ)
    ⟨σ, rfl⟩

private theorem slash_G (σ : SL(2, ℤ)) :
    ⇑(ComplexPlaceDictionaryOf.G Γ) ∣[(12 : ℤ)] σ = ⇑(ComplexPlaceDictionaryOf.G Γ) := by
  have hG : (⇑(ComplexPlaceDictionaryOf.G Γ) : ℍ → ℂ)
      = ⇑(ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) : ModularForm 𝒮ℒ 12) := rfl
  rw [hG]
  exact slash_eq_self_of_levelOne _ σ

private theorem slash_H (σ : SL(2, ℤ)) :
    ⇑(ComplexPlaceDictionaryOf.H Γ) ∣[(12 : ℤ)] σ = ⇑(ComplexPlaceDictionaryOf.H Γ) := by
  have hH : (⇑(ComplexPlaceDictionaryOf.H Γ) : ℍ → ℂ)
      = ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) := rfl
  rw [hH]
  exact slash_eq_self_of_levelOne _ σ

private theorem tendsto_G_atImInfty : Tendsto (⇑(ComplexPlaceDictionaryOf.G Γ)) atImInfty (𝓝 1) := by
  have hG : (⇑(ComplexPlaceDictionaryOf.G Γ) : ℍ → ℂ) = fun τ => ModularForm.E₄ τ ^ 3 := rfl
  rw [hG]
  simpa using (LevelN.CuspVanish.tendsto_E4_atImInfty).pow 3

private theorem tendsto_H_atImInfty : Tendsto (⇑(ComplexPlaceDictionaryOf.H Γ)) atImInfty (𝓝 0) :=
  ModularForm.discriminant_isZeroAtImInfty

private theorem Phi_G_zero (σ : SL(2, ℤ)) :
    Phi Γ (ComplexPlaceDictionaryOf.G Γ) σ 0 = 1 := by
  rw [Phi_zero Γ _ σ, slash_G Γ σ]
  exact (tendsto_G_atImInfty Γ).limUnder_eq

private theorem Phi_H_zero (σ : SL(2, ℤ)) :
    Phi Γ (ComplexPlaceDictionaryOf.H Γ) σ 0 = 0 := by
  rw [Phi_zero Γ _ σ, slash_H Γ σ]
  exact (tendsto_H_atImInfty Γ).limUnder_eq

private theorem meromorphicOrderAt_Phi_G (σ : SL(2, ℤ)) :
    meromorphicOrderAt (Phi Γ (ComplexPlaceDictionaryOf.G Γ) σ) 0 = 0 := by
  apply (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
    (analyticAt_Phi Γ (ComplexPlaceDictionaryOf.G Γ) σ).meromorphicAt).mp
  refine ⟨1, one_ne_zero, ?_⟩
  have h := ((analyticAt_Phi Γ (ComplexPlaceDictionaryOf.G Γ) σ).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  rwa [Phi_G_zero Γ σ] at h

private theorem meromorphicOrderAt_Phi_H_pos (σ : SL(2, ℤ)) :
    0 < meromorphicOrderAt (Phi Γ (ComplexPlaceDictionaryOf.H Γ) σ) 0 := by
  apply (tendsto_zero_iff_meromorphicOrderAt_pos
    (analyticAt_Phi Γ (ComplexPlaceDictionaryOf.H Γ) σ).meromorphicAt).mp
  have h := ((analyticAt_Phi Γ (ComplexPlaceDictionaryOf.H Γ) σ).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  rwa [Phi_H_zero Γ σ] at h

private theorem nu_y_neg (σ : SL(2, ℤ)) {y : CF F₀} (hy : (y : LaurentSeries ℂ) = jqModC ℂ) :
    nu Γ σ y < 0 := by
  have hH := meromorphicOrderAt_Phi_ne_top Γ (ComplexPlaceDictionaryOf.H Γ)
    (ComplexPlaceDictionaryOf.H_ne_zero Γ) σ
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hH
  have hmpos : 0 < m := by
    have h := meromorphicOrderAt_Phi_H_pos Γ σ
    rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
    exact h
  have hev : F Γ (y : LaurentSeries ℂ) σ =ᶠ[𝓝[≠] (0 : ℂ)]
      Phi Γ (ComplexPlaceDictionaryOf.G Γ) σ / Phi Γ (ComplexPlaceDictionaryOf.H Γ) σ :=
    F_eventuallyEq Γ (PX Γ hy) σ
  have hnu : nu Γ σ y = ((-m : ℤ) : WithTop ℤ) := by
    rw [nu, meromorphicOrderAt_congr hev, div_eq_mul_inv, meromorphicOrderAt_mul
      (analyticAt_Phi Γ (ComplexPlaceDictionaryOf.G Γ) σ).meromorphicAt
      ((analyticAt_Phi Γ (ComplexPlaceDictionaryOf.H Γ) σ).meromorphicAt.inv),
      meromorphicOrderAt_inv, meromorphicOrderAt_Phi_G Γ σ, ← hm, zero_add,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (nu_ne_top Γ σ (y_ne_zero hy))
  have hnm : n = -m := by
    have h := hnu
    rw [← hn] at h
    exact WithTop.coe_eq_coe.mp h
  rw [← hn, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  omega

private theorem exists_nu_pos (σ : SL(2, ℤ)) {y : CF F₀}
    (hy : (y : LaurentSeries ℂ) = jqModC ℂ) :
    ∃ x : CF F₀, 0 < nu Γ σ x ∧ nu Γ σ x ≠ ⊤ := by
  have hy0 : y ≠ 0 := y_ne_zero hy
  have hXt := nu_ne_top Γ σ hy0
  have hneg := nu_y_neg Γ σ hy
  refine ⟨y⁻¹, ?_, nu_ne_top Γ σ (inv_ne_zero hy0)⟩
  have hsum : nu Γ σ y⁻¹ + nu Γ σ y = 0 := by
    rw [← nu_mul, inv_mul_cancel₀ hy0, nu_one]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hXt
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (nu_ne_top Γ σ (inv_ne_zero hy0))
  rw [← hm, ← hn, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hsum
  rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
  rw [← hn, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  omega

private theorem exists_place (σ : SL(2, ℤ)) {y : CF F₀}
    (hy : (y : LaurentSeries ℂ) = jqModC ℂ) :
    ∃ (P : AlgebraicCurve.Place ℂ (CF F₀)) (e : ℕ), 0 < e ∧
      (∀ x, x ∈ P.toValuationSubring ↔ 0 ≤ nu Γ σ x) ∧
      ∀ x, x ≠ 0 → nu Γ σ x = (((e : ℤ) * P.ord x : ℤ) : WithTop ℤ) :=
  AlgebraicCurve.Place.exists_of_orderMap (nu Γ σ) (nu_eq_top_iff Γ σ) (nu_mul Γ σ) (nu_add Γ σ)
    (fun c hc => nu_algebraMap Γ σ c hc) (exists_nu_pos Γ σ hy)

/-! ### The derivative through the chart -/

private theorem slash_eventuallyEq {a x : CF F₀}
    (Pa : UnramifiedGamma.Pres Γ (a : LaurentSeries ℂ))
    (Px : UnramifiedGamma.Pres Γ (x : LaurentSeries ℂ)) (σ : SL(2, ℤ)) :
    ∀ᶠ τ : ℍ in atImInfty,
      ((fun τ : ℍ => realizeOf Γ (a : LaurentSeries ℂ) τ * deriv (rz Γ x) τ) ∣[(2 : ℤ)] σ) τ =
        (2 * (Real.pi : ℂ) * Complex.I / (wd Γ : ℂ)) * Periodic.qParam (wd Γ : ℝ) (τ : ℂ) *
          (Psi Γ Pa σ (Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) *
            deriv (Psi Γ Px σ) (Periodic.qParam (wd Γ : ℝ) (τ : ℂ))) := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp (eventually_apply_smul_ne_zero Γ Px.h Px.h_ne σ)
  have hevA : ∀ᶠ τ : ℍ in atImInfty, A < τ.im :=
    (atImInfty_mem _).mpr ⟨A + 1, fun z hz => lt_of_lt_of_le (lt_add_one A) hz⟩
  filter_upwards [hevA, realize_smul_eventuallyEq Γ Pa σ] with τ hτA hτa
  have hxτ : Px.h (σ • τ) ≠ 0 := hA τ hτA.le
  have hd : DifferentiableAt ℂ (rz Γ x) (moeb σ τ) := by
    rw [moeb_coe]
    exact differentiableAt_rz Γ Px (σ • τ) hxτ
  have h1 : HasDerivAt (rz Γ x ∘ moeb σ)
      (deriv (rz Γ x) ((σ • τ : ℍ) : ℂ) *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) ↑τ ^ (-2 : ℤ)) τ := by
    have h := hd.hasDerivAt.comp (τ : ℂ) (hasDerivAt_moeb σ τ)
    simpa only [moeb_coe] using h
  have hPhi : Phi Γ Px.h σ (Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) ≠ 0 := by
    rw [Phi_qParam Γ Px.h σ τ, ModularForm.SL_slash_apply]
    exact mul_ne_zero hxτ (zpow_ne_zero _ (denom_ne_zero _ _))
  have hPsi : DifferentiableAt ℂ (Psi Γ Px σ) (Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) :=
    differentiableAt_Psi Γ Px σ (norm_qParam_lt_one' (wd_pos Γ) τ) hPhi
  have h2 : HasDerivAt (Psi Γ Px σ ∘ Periodic.qParam (wd Γ : ℝ))
      (deriv (Psi Γ Px σ) (Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) *
        (Periodic.qParam (wd Γ : ℝ) (τ : ℂ) * (2 * ↑Real.pi * Complex.I / (wd Γ : ℝ)))) τ :=
    hPsi.hasDerivAt.comp (τ : ℂ) (hasDerivAt_qParam' (wd Γ : ℝ) τ)
  have h12 : (rz Γ x ∘ moeb σ) =ᶠ[𝓝 (τ : ℂ)]
      (Psi Γ Px σ ∘ Periodic.qParam (wd Γ : ℝ)) := by
    have hopen : IsOpen {z : ℂ | max A 0 < z.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have hmem : (τ : ℂ) ∈ {z : ℂ | max A 0 < z.im} := by
      show max A 0 < (τ : ℂ).im
      rw [UpperHalfPlane.coe_im]
      exact max_lt hτA τ.im_pos
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hz0 : 0 < z.im := lt_of_le_of_lt (le_max_right A 0) hz
    have hzA : A < z.im := lt_of_le_of_lt (le_max_left A 0) hz
    have hoc : ofComplex z = ⟨z, hz0⟩ := ofComplex_apply_of_im_pos hz0
    have hz' : Px.h (σ • ofComplex z) ≠ 0 := hA (ofComplex z) (by rw [hoc]; exact hzA.le)
    have hcoe : ((ofComplex z : ℍ) : ℂ) = z := by rw [hoc]
    simp only [comp_apply, moeb, rz, ofComplex_apply, Pi.div_apply, Psi]
    rw [realizeOf_eq_div Γ hTΓ.out Px.g Px.h (x : LaurentSeries ℂ) Px.eq (σ • ofComplex z) hz',
      ← div_slash_eq Γ Px.g Px.h σ (ofComplex z), ← Phi_qParam Γ Px.g σ (ofComplex z),
      ← Phi_qParam Γ Px.h σ (ofComplex z), hcoe]
  have hderiv : deriv (rz Γ x) ((σ • τ : ℍ) : ℂ) *
      denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) ↑τ ^ (-2 : ℤ) =
        deriv (Psi Γ Px σ) (Periodic.qParam (wd Γ : ℝ) (τ : ℂ)) *
          (Periodic.qParam (wd Γ : ℝ) (τ : ℂ) * (2 * ↑Real.pi * Complex.I / (wd Γ : ℝ))) :=
    (h1.congr_of_eventuallyEq h12.symm).unique h2
  rw [slash_two_apply, mul_assoc, hderiv, hτa,
    ← div_slash_eq Γ Pa.g Pa.h σ τ, ← Phi_qParam Γ Pa.g σ τ, ← Phi_qParam Γ Pa.h σ τ]
  simp only [Psi, Pi.div_apply]
  push_cast
  ring

private theorem isBigO_qParam :
    (fun τ : ℍ => (2 * (Real.pi : ℂ) * Complex.I / (wd Γ : ℂ)) *
        Periodic.qParam (wd Γ : ℝ) (τ : ℂ))
      =O[atImInfty] fun τ : ℍ => Real.exp (-(2 * Real.pi / (wd Γ : ℝ)) * τ.im) := by
  refine (Asymptotics.IsBigO.of_bound' ?_).const_mul_left _
  refine Filter.Eventually.of_forall fun τ => ?_
  rw [Periodic.norm_qParam, UpperHalfPlane.coe_im, Real.norm_eq_abs, Real.abs_exp]
  apply le_of_eq
  congr 1
  ring

/-! ### The bound at the cusp -/

private theorem isBigO_cusp [∀ w : AlgebraicCurve.Place ℂ (CF F₀), w.DCoordGenerates]
    {y : CF F₀} (hy : (y : LaurentSeries ℂ) = jqModC ℂ) (a x : CF F₀)
    (hreg : ∀ v : AlgebraicCurve.Place ℂ (CF F₀), y ∉ v.toValuationSubring →
      0 ≤ v.ordDifferential (a • KaehlerDifferential.D ℂ (CF F₀) x))
    (σ : SL(2, ℤ)) :
    (fun q => Psi Γ (pres Γ a) σ q * deriv (Psi Γ (pres Γ x) σ) q) =O[𝓝[≠] (0 : ℂ)]
      fun _ => (1 : ℝ) := by
  obtain ⟨P, e, _he, hmem, hordP⟩ := exists_place Γ σ hy
  have hX : y ∉ P.toValuationSubring := by
    rw [hmem, not_le]
    exact nu_y_neg Γ σ hy
  obtain ⟨π, hπ0, hπ1, hdc⟩ : ∃ π : CF F₀, π ≠ 0 ∧ P.ord π = 1 ∧
      P.dCoord = KaehlerDifferential.D ℂ (CF F₀) π :=
    ⟨P.uniformizer, P.uniformizer_ne_zero, P.ord_uniformizer, P.dCoord_eq⟩
  obtain ⟨c, hac, hc⟩ : ∃ c : CF F₀,
      a • KaehlerDifferential.D ℂ (CF F₀) x = c • KaehlerDifferential.D ℂ (CF F₀) π ∧
        0 ≤ P.ord c := by
    refine ⟨P.differentialCoeff (a • KaehlerDifferential.D ℂ (CF F₀) x), ?_, ?_⟩
    · rw [← hdc]
      exact (P.differentialCoeff_smul_dCoord _).symm
    · have h := hreg P hX
      rwa [AlgebraicCurve.Place.ordDifferential] at h
  have hνc : 0 ≤ nu Γ σ c := by
    rcases eq_or_ne c 0 with h0 | h0
    · rw [(nu_eq_top_iff Γ σ c).mpr h0]
      exact le_top
    · rw [hordP c h0, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact mul_nonneg (Int.natCast_nonneg e) hc
  have hνπ : 0 ≤ nu Γ σ π := by
    rw [hordP π hπ0, hπ1, mul_one, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact Int.natCast_nonneg e
  obtain ⟨Gc, hGc, hFc⟩ :=
    LevelN.HolDiff.exists_analyticAt_eventuallyEq (meromorphicAt_F Γ (pres Γ c) σ) hνc
  obtain ⟨Gπ, hGπ, hFπ⟩ :=
    LevelN.HolDiff.exists_analyticAt_eventuallyEq (meromorphicAt_F Γ (pres Γ π) σ) hνπ
  have hbd : (fun q => Gc q * deriv Gπ q) =O[𝓝[≠] (0 : ℂ)] fun _ => (1 : ℝ) := by
    have hcont : ContinuousAt (fun q => Gc q * deriv Gπ q) 0 :=
      (hGc.mul hGπ.deriv).continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  refine Filter.EventuallyEq.trans_isBigO ?_ hbd
  have h1 : (fun q => Psi Γ (pres Γ a) σ q * deriv (Psi Γ (pres Γ x) σ) q)
      =ᶠ[𝓝[≠] (0 : ℂ)]
      fun q => F Γ (a : LaurentSeries ℂ) σ q * deriv (F Γ (x : LaurentSeries ℂ) σ) q := by
    filter_upwards [F_eventuallyEq Γ (pres Γ a) σ,
      LevelN.HolDiff.deriv_eventuallyEq_nhdsNE (F_eventuallyEq Γ (pres Γ x) σ)] with q ha hx
    rw [ha, hx]
  have h2 := smul_D_eventuallyEq Γ σ hac
  have h3 : (fun q => F Γ (c : LaurentSeries ℂ) σ q * deriv (F Γ (π : LaurentSeries ℂ) σ) q)
      =ᶠ[𝓝[≠] (0 : ℂ)] fun q => Gc q * deriv Gπ q := by
    filter_upwards [hFc, LevelN.HolDiff.deriv_eventuallyEq_nhdsNE hFπ] with q h h'
    rw [h, h']
  exact (h1.trans h2).trans h3

/-! ### The headline -/

private theorem main [∀ w : AlgebraicCurve.Place ℂ (CF F₀), w.DCoordGenerates]
    {y : CF F₀} (hy : (y : LaurentSeries ℂ) = jqModC ℂ) (a x : CF F₀)
    (hreg : ∀ v : AlgebraicCurve.Place ℂ (CF F₀), y ∉ v.toValuationSubring →
      0 ≤ v.ordDifferential (a • KaehlerDifferential.D ℂ (CF F₀) x))
    (σ : SL(2, ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧
      ((fun τ : ℍ => realizeOf Γ (a : LaurentSeries ℂ) τ *
          deriv (fun w : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex w)) τ)
        ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im) := by
  refine ⟨2 * Real.pi / (wd Γ : ℝ), div_pos Real.two_pi_pos (wd_pos Γ), ?_⟩
  have hC := (isBigO_cusp Γ hy a x hreg σ).comp_tendsto (tendsto_qParam Γ)
  have hDC := ((isBigO_qParam Γ).mul hC).congr_right (fun _ => mul_one _)
  refine Filter.EventuallyEq.trans_isBigO ?_ hDC
  exact slash_eventuallyEq Γ (pres Γ a) (pres Γ x) σ

end RealizeDerivSlashDecay

/-- **Cuspidal decay of the slash of `realizeOf a · (realizeOf x)'`.** For `Γ ≤ SL(2, ℤ)` of
finite index with `T ∈ Γ`, two elements `a`, `x` of the `q`-expansion model of the function field
of `X(Γ)`, and `y` the `j`-line, the slash by `σ ∈ SL(2, ℤ)` of
`τ ↦ realizeOf Γ a τ · (realizeOf Γ x)' τ` decays at the cusp like `exp (-δ · im τ)` for some
`δ > 0`, provided the differential `a · dx` has no pole at any place at which `y` is not
integral. -/
theorem exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = qExpFunctionFieldC ℚ Γ)
    [∀ w : AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀), w.DCoordGenerates]
    (a x : laurentBaseChange ℂ F₀)
    (y : laurentBaseChange ℂ F₀) (hy : (y : LaurentSeries ℂ) = jqModC ℂ)
    (hreg : ∀ v : AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀), y ∉ v.toValuationSubring →
      0 ≤ v.ordDifferential (a • KaehlerDifferential.D ℂ (laurentBaseChange ℂ F₀) x))
    (σ : SL(2, ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧
      ((fun τ : ℍ => realizeOf Γ (a : LaurentSeries ℂ) τ *
          deriv (fun w : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex w)) τ)
        ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im) := by
  subst hF
  exact RealizeDerivSlashDecay.main Γ (hTΓ := ⟨hT⟩) (hF₀ := ⟨rfl⟩) hy a x hreg σ

end ModularCurve

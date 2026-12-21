/-
# Modular uniformization: the Hecke-equivariant `Pic⁰` presentation of `X_H(M)`

The pin's modular mouth

`ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`

moved into the tree from its Reserve isolation. The proof below is the pin's
817-line proof with its
glue and operator rows ported to the tree's vocabulary. The two analytic inputs are
imported from the tree:

* `(C₀)` is the tree theorem
  `ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`
  (`ModularCurve/Period/CriterionC0XH.lean`);
* `(C₁)` is the tree theorem
  `ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
  (`ModularCurve/Period/PeriodDictionary.lean`).

The named predicates `IsConjPartner`, `IsDiamondAutXH`, `XHAbelJacobiMap`,
`IsAbelJacobiHeckeTEquivariant`, `IsAbelJacobiHeckeUEquivariant`,
`IsAbelJacobiDiamondEquivariant`, `IsAbelJacobiConjEquivariant` and
`IsAbelJacobiUniformization` package the pin wrapper's inline conjunction.  The
strong theorem `exists_abelJacobiUniformization` additionally discharges the pin's
Hecke-input and period-lattice-stability hypotheses using
`heckeInputsHAlong` and `periodLatticeOf_gammaH_heckeDiamondStable`; the pin's
exact wrapper statement is proved below from it as
`exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`.

**Wiring.**

spec-pin: Theorems/Thm_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean
spec-pin: P2M/Sol/S_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean
-/
import FLTForHuman.ModularCurve.Period.ModularAJBijection
import FLTForHuman.ModularCurve.Period.HeckeStability
import FLTForHuman.ModularCurve.Period.HeckeAbelJacobi
import FLTForHuman.ModularCurve.XH.HeckeInputs
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
import FLTForHuman.ModularCurve.XH.HeckeOperator
import FLTForHuman.ModularCurve.XH.Operators
import FLTForHuman.ModularForms.ConjInvolution
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.ModularForms.EichlerShimura.EichlerIntegral
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.Defs.GammaHHecke

set_option autoImplicit false

noncomputable section

open UpperHalfPlane AlgebraicCurve Filter
open scoped MatrixGroups Topology ModularForm


namespace ModularCurve

namespace ModularUniformization

/-! ## Named predicates for the Abel–Jacobi interface -/

/-- The conjugation pairing on cusp-form duals: `φ'` is the conjugate partner of `φ`
when it is `-conj` on the `J`-conjugate cusp form. -/
def IsConjPartner (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (φ φ' : Module.Dual ℂ (SH M H)) : Prop :=
  ∀ f g : SH M H,
    (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
      φ' g = -starRingEnd ℂ (φ f)

/-- The `q`-expansion condition characterizing a diamond automorphism of `X_H(M)` over `ℂ`. -/
def IsDiamondAutXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H) : Prop :=
  ∀ (k : ℤ) (f g : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
      (pf pg : PowerSeries ℤ) (hf : ModularCurve.IsIntegralQExp f pf)
      (hg : ModularCurve.IsIntegralQExp g pg) (hg0 : ModularCurve.intSeriesC ℚ pg ≠ 0)
      (γ : SL(2, ℤ)),
      γ ∈ CongruenceSubgroup.Gamma0 M → ((γ 0 0 : ℤ) : ZMod M) = (d : ZMod M) →
      ((σ ⟨ModularCurve.coeffEmb ℂ (ModularCurve.intSeriesC ℚ pf / ModularCurve.intSeriesC ℚ pg),
            ModularCurve.coeffEmb_mem_laurentBaseChange ℂ
              (ModularCurve.div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :
          XH M H) : LaurentSeries ℂ) *
          HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g ∣[k] (γ : GL (Fin 2) ℝ))) =
        HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f ∣[k] (γ : GL (Fin 2) ℝ)))

/-- The type of the Abel–Jacobi map `Pic⁰(X_H(M)) → Dual ℂ (S₂(Γ_H(M))) ⧸ Λ_H`. -/
abbrev XHAbelJacobiMap (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Type :=
  Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)

/-- `v` is equivariant for the `T_ℓ` operators (`ℓ ∤ M`). -/
def IsAbelJacobiHeckeTEquivariant (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : XHAbelJacobiMap M H) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (z : Pic0 ℂ (XH M H)) (φ : Module.Dual ℂ (SH M H)),
    v z = Submodule.Quotient.mk φ →
    v ((have : NeZero ℓ := ⟨hℓ.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H ℓ) z) =
      Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)

/-- `v` is equivariant for the `U_q` operators (`q ∣ M`). -/
def IsAbelJacobiHeckeUEquivariant (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : XHAbelJacobiMap M H) : Prop :=
  ∀ (q : ℕ) (hq : q.Prime), q ∣ M →
    ∀ (z : Pic0 ℂ (XH M H)) (φ : Module.Dual ℂ (SH M H)),
      v z = Submodule.Quotient.mk φ →
      v ((have : NeZero q := ⟨hq.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H q) z) =
        Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap φ)

/-- `v` is equivariant for the diamond operators. -/
def IsAbelJacobiDiamondEquivariant (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : XHAbelJacobiMap M H) : Prop :=
  ∀ (d : (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H),
    IsDiamondAutXH M H d σ →
    ∀ (z : Pic0 ℂ (XH M H)) (φ : Module.Dual ℂ (SH M H)),
      v z = Submodule.Quotient.mk φ →
      v (AlgebraicCurve.SemilinearAut.ofAlgAut σ • z) =
        Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap φ)

/-- `v` is equivariant for complex conjugation. -/
def IsAbelJacobiConjEquivariant (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : XHAbelJacobiMap M H) : Prop :=
  ∀ (z : Pic0 ℂ (XH M H)) (φ φ' : Module.Dual ℂ (SH M H)),
    IsConjPartner M H φ φ' →
    v z = Submodule.Quotient.mk φ →
    v (complexConjAlgEquiv • z) = Submodule.Quotient.mk φ'

/-- The full Abel–Jacobi interface for `X_H(M)`: bijectivity and compatibility with the
`T_ℓ`, `U_q`, diamond and complex-conjugation actions. -/
def IsAbelJacobiUniformization (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : XHAbelJacobiMap M H) : Prop :=
  Function.Bijective v ∧
    IsAbelJacobiHeckeTEquivariant M H v ∧
    IsAbelJacobiHeckeUEquivariant M H v ∧
    IsAbelJacobiDiamondEquivariant M H v ∧
    IsAbelJacobiConjEquivariant M H v

section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => (CohCarrier.GammaH M H)
local notation "SH" => CuspForm Γ 2
local notation "Λ" => ModularCurve.periodLatticeOf Γ

/-! ## The missing converse Abel row -/



/-! ## Period-sum identities for the glue -/

section PeriodIdentities


/-- `∑` of coefficients is invariant under `mapDomain` along a map of `ℍ`. -/
private theorem periodAlongOf_I_slash (γ : SL(2, ℤ)) (f f' : SH)
    (h : (⇑f' : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) (τ : UpperHalfPlane) :
    ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ f' =
      ModularCurve.periodAlongOf Γ (γ • UpperHalfPlane.I) (γ • τ) f := by
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  have hG : ∀ σ : UpperHalfPlane, HasDerivAt ((fun w : UpperHalfPlane => F (γ • w)) ∘ ofComplex)
      (f' σ) ↑σ := by
    intro σ
    have h1 : HasDerivAt (fun z : ℂ => F (γ • ofComplex z)) (f' σ) ↑σ := by
      have hσ : f' σ = (((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) σ) := congrFun h σ
      have hderiv : (((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) σ) =
          ((⇑f : ℍ → ℂ) (γ • σ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑σ ^ (-2 : ℤ)) :=
        ModularForm.SL_slash_apply (⇑f : ℍ → ℂ) γ σ
      rw [hσ, hderiv]
      exact HeckeEis.hasDerivAt_comp_smul (G := F) (g := (⇑f : ℍ → ℂ)) hF.1 γ σ
    exact h1
  rw [ModularCurve.periodAlongOf_eq_sub Γ f' hG UpperHalfPlane.I τ,
    ModularCurve.periodAlongOf_eq_sub Γ f hF.1 (γ • UpperHalfPlane.I) (γ • τ)]

/-- The slash period identity at endpoints. -/
private theorem periodAlongOf_I_smul_sub (γ : SL(2, ℤ)) (f f' : SH)
    (h : (⇑f' : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) (τ : UpperHalfPlane) :
    ModularCurve.periodAlongOf Γ UpperHalfPlane.I (γ • τ) f -
        ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ f' =
      ModularCurve.periodAlongOf Γ UpperHalfPlane.I (γ • UpperHalfPlane.I) f := by
  rw [periodAlongOf_I_slash γ f f' h τ,
    periodAlongOf_eq_periodAlongOf_I_sub (γ • UpperHalfPlane.I) (γ • τ), LinearMap.sub_apply]
  ring

/-- The `mapDomain` slash identity for `periodSum`. -/
private theorem periodSum_mapDomain_smul_apply (γ : SL(2, ℤ)) (f f' : SH)
    (h : (⇑f' : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ))
    (c : UpperHalfPlane →₀ ℤ) (hc : (c.sum fun _ n => n) = 0) :
    (ModularCurve.PeriodSum.periodSum (M := M) (H := H)
      (Finsupp.mapDomain (fun τ => γ • τ) c)) f =
      (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c) f' := by
  classical
  have key : ∀ τ : UpperHalfPlane,
      ModularCurve.periodAlongOf Γ UpperHalfPlane.I (γ • τ) f =
        ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ f' +
          ModularCurve.periodAlongOf Γ UpperHalfPlane.I (γ • UpperHalfPlane.I) f := by
    intro τ
    have h1 := periodAlongOf_I_smul_sub γ f f' h τ
    rw [sub_eq_iff_eq_add] at h1
    rw [h1, add_comm]
  rw [periodSum_mapDomain, ModularCurve.PeriodSum.periodSum_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl (fun x _ => by rw [key x, smul_add]), Finset.sum_add_distrib,
    ← Finset.sum_smul]
  have hc' : (∑ x ∈ c.support, c x) = 0 := hc
  rw [hc', zero_smul, add_zero]

end PeriodIdentities

/-! ## `J`-conjugation helpers -/

section ConjHelpers


private theorem isConjPartner_sub {φ φ' ψ ψ' : Module.Dual ℂ SH}
    (h₁ : IsConjPartner M H φ φ') (h₂ : IsConjPartner M H ψ ψ') :
    IsConjPartner M H (φ - ψ) (φ' - ψ') := by
  intro f g hfg
  rw [LinearMap.sub_apply, LinearMap.sub_apply, h₁ f g hfg, h₂ f g hfg, map_sub]
  ring

private theorem isConjPartner_periodSum_mapDomain_J (c : UpperHalfPlane →₀ ℤ) :
    IsConjPartner M H (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c)
      (ModularCurve.PeriodSum.periodSum (M := M) (H := H)
        (Finsupp.mapDomain (fun τ => UpperHalfPlane.J • τ) c)) := by
  classical
  intro f g hfg
  have key : ∀ τ : UpperHalfPlane,
      ModularCurve.periodAlongOf Γ UpperHalfPlane.I (UpperHalfPlane.J • τ) g =
        -starRingEnd ℂ (ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ f) := by
    intro τ
    rw [ModularCurve.periodAlongOf_eq_neg_conj_periodAlongOf_J_smul Γ f g hfg
      UpperHalfPlane.I (UpperHalfPlane.J • τ), CuspForm.ConjInvolution.J_smul_I, ModularCurve.PlaceDictionaryAction.ConjPlaceTransport.J_smul_J_smul]
  rw [periodSum_mapDomain, ModularCurve.PeriodSum.periodSum_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl (fun x _ => by rw [key x]), map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, mul_neg]

end ConjHelpers

/-! ## Conjugation stability of the period lattice (kept local) -/

section ConjugationStability

private def conjCusp (f : SH) : SH :=
  CuspForm.ConjInvolution.conjOf (CohCarrier.GammaH M H)
    (fun _γ hγ => CohCarrier.jConjSL_mem_GammaH M H hγ) f

omit [NeZero M] in
private theorem conjCusp_apply (f : SH) (τ : UpperHalfPlane) :
    conjCusp f τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ)) :=
  CuspForm.ConjInvolution.conjOf_apply (CohCarrier.GammaH M H)
    (fun _γ hγ => CohCarrier.jConjSL_mem_GammaH M H hγ) f τ

omit [NeZero M] in
private theorem conjCusp_involutive (f : SH) :
    ∀ τ : UpperHalfPlane, f τ = starRingEnd ℂ (conjCusp f (UpperHalfPlane.J • τ)) := by
  intro τ
  rw [conjCusp_apply, ModularCurve.PlaceDictionaryAction.ConjPlaceTransport.J_smul_J_smul,
    Complex.conj_conj]

omit [NeZero M] in
private theorem exists_conjDual_mem (u : Module.Dual ℂ SH) (hu : u ∈ Λ) :
    ∃ v ∈ Λ, ∀ g : SH, v g = -starRingEnd ℂ (u (conjCusp g)) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      exact ⟨ModularCurve.periodOf Γ (CohCarrier.jConjGammaH M H γ),
        Submodule.subset_span (Set.mem_range_self _),
        fun g => CohCarrier.EichlerShimuraGammaH.periodOf_jConj M H g (conjCusp g)
          (conjCusp_apply g) γ⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun g => by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨vx, hvx, hx'⟩ := ihx
      obtain ⟨vy, hvy, hy'⟩ := ihy
      refine ⟨vx + vy, Submodule.add_mem _ hvx hvy, fun g => ?_⟩
      rw [LinearMap.add_apply, hx' g, hy' g]
      simp only [LinearMap.add_apply, map_add]
      ring
  | smul a x hx ih =>
      obtain ⟨vx, hvx, hx'⟩ := ih
      refine ⟨a • vx, Submodule.smul_mem _ a hvx, fun g => ?_⟩
      have hInt : starRingEnd ℂ (a : ℂ) = (a : ℂ) := by
        rw [show (a : ℂ) = ((a : ℝ) : ℂ) from by push_cast; ring, Complex.conj_ofReal]
      have e1 : (a • vx) g = (a : ℂ) * vx g := by
        rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ a (vx g), smul_eq_mul]
      have e2 : (a • x) (conjCusp g) = (a : ℂ) * x (conjCusp g) := by
        rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ a (x (conjCusp g)), smul_eq_mul]
      rw [e1, e2, hx' g, map_mul, hInt]
      ring

omit [NeZero M] in
private theorem mem_periodLatticeOf_of_forall_eq_neg_conj
    (u u' : Module.Dual ℂ SH)
    (hconj : ∀ f g : SH,
      (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
        u' g = -starRingEnd ℂ (u f))
    (hu : u ∈ Λ) : u' ∈ Λ := by
  obtain ⟨v, hv, hveq⟩ := exists_conjDual_mem u hu
  have huv : u' = v := LinearMap.ext fun g => by
    rw [hconj (conjCusp g) g (conjCusp_involutive g), hveq g]
  rw [huv]
  exact hv

end ConjugationStability

/-! ## The Abel–Jacobi map on `Pic⁰(X_H)` -/

section AJClass



/-! ## Hecke `T_ℓ`/`U_q` equivariance of the mouth -/

section HeckeEquiv


/-- `abelJacobi` is equivariant for the Hecke correspondence `heckePic0HBar`,
given `hst` (stability of `Λ` under the dual Hecke action) and `hcomp` (the
divisor-level Hecke period-compatibility row, i.e. the Eichler–Shimura/Hecke
period compatibility). -/
private theorem abelJacobi_heckePic0HBar
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {ℓ : ℕ} [NeZero ℓ]
    (hα : ModularCurve.HeckeAlphaHBarIntegral ℂ M H ℓ)
    (hβ : ModularCurve.HeckeBetaHBarIntegral ℂ M H ℓ)
    [HasPrincipalDivisors ℂ (ModularCurve.laurentBaseChange ℂ
      (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (hFI : FundamentalIdentityAlong ℂ (ModularCurve.heckeBetaHBar ℂ M H ℓ) hβ)
    (hfin : FiniteAlong ℂ (ModularCurve.heckeAlphaHBar ℂ M H ℓ))
    (hN : NormFormulaAlong ℂ (ModularCurve.heckeAlphaHBar ℂ M H ℓ) hfin)
    (Tdual : Module.Dual ℂ SH →ₗ[ℂ] Module.Dual ℂ SH)
    (hst : ∀ v ∈ Λ, Tdual v ∈ Λ)
    (hcomp : ∀ c : UpperHalfPlane →₀ ℤ,
      Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 →
      ∃ c' : UpperHalfPlane →₀ ℤ,
        Finsupp.mapDomain D.pt c' =
            ModularCurve.heckeDivHBar hα hβ (Finsupp.mapDomain D.pt c) ∧
        ModularCurve.PeriodSum.periodSum (M := M) (H := H) c' -
            Tdual (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c) ∈ Λ)
    (z : Pic0 ℂ (XH M H)) (φ : Module.Dual ℂ SH)
    (hz : abelJacobi D z = Submodule.Quotient.mk (p := Λ) φ) :
    abelJacobi D (ModularCurve.heckePic0HBar hα hβ hFI hfin hN z) =
      Submodule.Quotient.mk (p := Λ) (Tdual φ) := by
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  erw [ModularCurve.heckePic0HBar, Pic0.correspondence_mk, abelJacobi_mk,
    Pic0.coe_degZeroCorrespondence]
  change ajClass D (ModularCurve.heckeDivHBar hα hβ (E : Divisor ℂ (XH M H))) = _
  rw [abelJacobi_mk] at hz
  obtain ⟨Dx, hprinx, hE, -⟩ := exists_eq_add_mapDomain_lift D E
  have hdeg := degree_mapDomain_lift_eq_zero D (E := (E : Divisor ℂ (XH M H))) E.2
  have hprin : ModularCurve.heckeDivHBar hα hβ Dx ∈ Divisor.principal (K := ℂ) (F := XH M H) :=
    Divisor.correspondence_mem_principal _ _ hβ hα hfin hN hprinx
  obtain ⟨c', hc', hmem⟩ := hcomp (lift D (E : Divisor ℂ (XH M H))) hdeg
  rw [hE, map_add, map_add, ajClass_eq_zero_of_mem_principal D hprin, zero_add, ← hc',
    ajClass_mapDomain]
  rw [ajClass_apply, ajClassFun, Submodule.Quotient.eq] at hz
  rw [Submodule.Quotient.eq]
  have h1 : ModularCurve.PeriodSum.periodSum (M := M) (H := H) c' -
      Tdual (ModularCurve.PeriodSum.periodSum (M := M) (H := H)
        (lift D (E : Divisor ℂ (XH M H)))) ∈ Λ := hmem
  have h2 := hst _ hz
  rw [map_sub] at h2
  have := add_mem h1 h2
  convert this using 1
  abel

end HeckeEquiv

end AJClass

/-! ## Diamond and conjugation equivariance -/

section DiamondConj

/-- The lift of `d⁻¹` to `Γ₀(M)`, used to realise the diamond `d`. -/
private def gammaUL (M : ℕ) [NeZero M] (d : (ZMod M)ˣ) : CongruenceSubgroup.Gamma0 M :=
  CohCarrier.gammaLift M d⁻¹

private theorem gammaUL_apply_00 (M : ℕ) [NeZero M] (d : (ZMod M)ˣ) :
    ((((gammaUL M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 0 0 : ℤ) : ZMod M) = (d : ZMod M) := by
  have h1 : CohCarrier.gamma0Units M (gammaUL M d) = d⁻¹ :=
    CohCarrier.gamma0Units_gammaLift d⁻¹
  have h2 : ((CohCarrier.gamma0Units M (gammaUL M d))⁻¹ : (ZMod M)ˣ) = d := by
    rw [h1, inv_inv]
  have h3 := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) h2
  simpa only [CohCarrier.inv_gamma0Units] using h3

private def gammaULInv (M : ℕ) [NeZero M] (d : (ZMod M)ˣ) : CongruenceSubgroup.Gamma0 M :=
  (gammaUL M d)⁻¹

private theorem gamma0Units_gammaULInv (M : ℕ) [NeZero M] (d : (ZMod M)ˣ) :
    CohCarrier.gamma0Units M (gammaULInv M d) = d := by
  rw [gammaULInv, map_inv, show CohCarrier.gamma0Units M (gammaUL M d) = d⁻¹ from
    CohCarrier.gamma0Units_gammaLift d⁻¹, inv_inv]

private theorem coe_diamondLinH_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ)
    (f : CuspForm (CohCarrier.GammaH M H) 2) :
    (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (((gammaULInv M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ))) := by
  rw [CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD M H 2) d (gammaULInv M d)
    (gamma0Units_gammaULInv M d) f]
  rfl

private theorem abelJacobi_diamond
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (hstD : ∀ (d : (ZMod M)ˣ), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.diamondLinH 2 d).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (d : (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H)
    (hσ : IsDiamondAutXH M H d σ)
    (z : Pic0 ℂ (XH M H)) (φ : Module.Dual ℂ (SH))
    (hz : abelJacobi D z = Submodule.Quotient.mk (p := Λ) φ) :
    abelJacobi D (AlgebraicCurve.SemilinearAut.ofAlgAut σ • z) =
      Submodule.Quotient.mk (p := Λ) ((CuspForm.diamondLinH 2 d).dualMap φ) := by
  have hΓ : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  set γ : SL(2, ℤ) := ((gammaUL M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) with hγdef
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 M := (gammaUL M d).2
  have htr : ∀ τ : UpperHalfPlane,
      AlgebraicCurve.SemilinearAut.ofAlgAut σ • D.pt τ = D.pt (γ⁻¹ • τ) := fun τ =>
    ModularCurve.ComplexPlaceDictionaryOf.ofAlgAut_smul_pt_eq_pt_inv_smul M H D σ γ hγ
      (fun k f g pf pg hf hg hg0 => hσ k f g pf pg hf hg hg0 γ hγ (gammaUL_apply_00 M d)) τ
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  rw [abelJacobi_smul_eq D (AlgebraicCurve.SemilinearAut.ofAlgAut σ) (fun τ => γ⁻¹ • τ) htr E]
  rw [abelJacobi_mk, ajClass_apply, ajClassFun, Submodule.Quotient.eq] at hz
  rw [Submodule.Quotient.eq]
  obtain ⟨-, -, -, hsum⟩ := exists_eq_add_mapDomain_lift D E
  have key : ModularCurve.PeriodSum.periodSum (M := M) (H := H)
      (Finsupp.mapDomain (fun τ => γ⁻¹ • τ) (lift D (E : Divisor ℂ (XH M H)))) =
      (CuspForm.diamondLinH 2 d).dualMap (ModularCurve.PeriodSum.periodSum (M := M) (H := H)
        (lift D (E : Divisor ℂ (XH M H)))) := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.dualMap_apply]
    exact periodSum_mapDomain_smul_apply γ⁻¹ f (CuspForm.diamondLinH 2 d f)
      (coe_diamondLinH_eq M H d f) _ hsum
  rw [key, ← map_sub]
  exact hstD d _ hz

private theorem abelJacobi_conj
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (z : Pic0 ℂ (XH M H)) (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2))
    (hφ : IsConjPartner M H φ φ')
    (hz : abelJacobi D z = Submodule.Quotient.mk (p := Λ) φ) :
    abelJacobi D (complexConjAlgEquiv • z) = Submodule.Quotient.mk (p := Λ) φ' := by
  have htr : ∀ τ : UpperHalfPlane,
      ModularCurve.arithmeticGalois (ModularCurve.xHFunctionField M H) complexConjAlgEquiv •
          D.pt τ = D.pt (UpperHalfPlane.J • τ) := fun τ =>
    ModularCurve.ComplexPlaceDictionaryOf.arithmeticGalois_complexConjAlgEquiv_smul_pt
      (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)
      (ModularCurve.xHFunctionField M H) rfl D τ
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  rw [ModularCurve.galois_smul_pic0_def,
    abelJacobi_smul_eq D (ModularCurve.arithmeticGalois (ModularCurve.xHFunctionField M H)
      complexConjAlgEquiv) (fun τ => UpperHalfPlane.J • τ) htr E]
  rw [abelJacobi_mk, ajClass_apply, ajClassFun, Submodule.Quotient.eq] at hz
  rw [Submodule.Quotient.eq]
  exact mem_periodLatticeOf_of_forall_eq_neg_conj _ _
    (isConjPartner_sub (isConjPartner_periodSum_mapDomain_J
      (lift D (E : Divisor ℂ (XH M H)))) hφ) hz

end DiamondConj

end Main

section FinalTheorem

/-- The closed modular Abel–Jacobi theorem for `X_H(M)` over `ℂ`.

The map
`abelJacobi : Pic⁰(X_H(M)) → Dual ℂ (S₂(Γ_H(M))) ⧸ Λ_H`
is bijective and intertwines the algebraic Hecke operators with the transpose
`T_ℓ`, `U_q`, diamond and complex-conjugation operators on cusp forms.

This is the analytic-uniformization interface supplying the complex
`Pic⁰` presentation of `X_H(M)` to:
* `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf`
* `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf_complexConjugation`

The former is the consumer on the Deligne–Serre weight-one modularity-lifting
cone (at `H = ⊥`). The Hecke-input and period-lattice stability hypotheses are
no longer assumptions of this statement: they are supplied by
`ModularCurve.heckeInputsHAlong`, `ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable`
and the private conjugation-stability lemma above (copied from
`Reserve/AbelJacobi/CriterionAtXH.lean` so that this module does not import the
retired bridge interface, which contains unproved statements). -/
theorem exists_abelJacobiUniformization
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ v : XHAbelJacobiMap M H, IsAbelJacobiUniformization M H v := by
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) (ModularCurve.xHFunctionField M H) rfl
  obtain ⟨hstT, hstU, hstD⟩ :=
    ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable M H
  refine ⟨abelJacobi D, ?_⟩
  unfold IsAbelJacobiUniformization
  refine ⟨⟨abelJacobi_injective D, abelJacobi_surjective D⟩, ?_, ?_, ?_, ?_⟩
  · unfold IsAbelJacobiHeckeTEquivariant
    intro ℓ hℓ hℓM z φ hz
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ :=
      ModularCurve.heckeInputsHAlong ℂ M H ℓ
    have : HasPrincipalDivisors ℂ (ModularCurve.laurentBaseChange ℂ
        (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ))) := hP
    show abelJacobi D (ModularCurve.heckeOperatorHAlong ℂ M H ℓ z) = _
    rw [ModularCurve.heckeOperatorHAlong_eq h0 hα hβ hFI hfin hN]
    refine abelJacobi_heckePic0HBar D hα hβ hFI hfin hN
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap (hstT ℓ hℓ hℓM) (fun c hc => ?_) z φ hz
    obtain ⟨c', hc', hT, -⟩ :=
      ModularCurve.ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
        M H D ℓ hℓ h0 hα hβ c hc
    refine ⟨c', hc', ?_⟩
    simpa only [ModularCurve.PeriodSum.periodSum_apply] using hT hℓM
  · unfold IsAbelJacobiHeckeUEquivariant
    intro q hq hqM z φ hz
    have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ :=
      ModularCurve.heckeInputsHAlong ℂ M H q
    have : HasPrincipalDivisors ℂ (ModularCurve.laurentBaseChange ℂ
        (ModularCurve.xHTopFunctionFieldC ℚ M H (M * q))) := hP
    show abelJacobi D (ModularCurve.heckeOperatorHAlong ℂ M H q z) = _
    rw [ModularCurve.heckeOperatorHAlong_eq h0 hα hβ hFI hfin hN]
    refine abelJacobi_heckePic0HBar D hα hβ hFI hfin hN
      (CuspForm.heckeULinH 2 q).dualMap (hstU q hq hqM) (fun c hc => ?_) z φ hz
    obtain ⟨c', hc', -, hU⟩ :=
      ModularCurve.ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
        M H D q hq h0 hα hβ c hc
    refine ⟨c', hc', ?_⟩
    simpa only [ModularCurve.PeriodSum.periodSum_apply] using hU hqM
  · unfold IsAbelJacobiDiamondEquivariant
    intro d σ hσ z φ hz
    exact abelJacobi_diamond D hstD d σ hσ z φ hz
  · unfold IsAbelJacobiConjEquivariant
    intro z φ φ' hφ hz
    exact abelJacobi_conj D z φ φ' hφ hz

end FinalTheorem

end ModularUniformization

export ModularUniformization (
  IsConjPartner
  IsDiamondAutXH
  XHAbelJacobiMap
  IsAbelJacobiHeckeTEquivariant
  IsAbelJacobiHeckeUEquivariant
  IsAbelJacobiDiamondEquivariant
  IsAbelJacobiConjEquivariant
  IsAbelJacobiUniformization
  exists_abelJacobiUniformization)

/-- The pin's exact modular mouth statement, with the Hecke-input and
period-lattice-stability hypotheses kept explicit.  It follows from the closed
form `ModularUniformization.exists_abelJacobiUniformization` by unfolding the
named predicates. -/
theorem exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hinC : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.HeckeInputsHAlong ℂ M H ℓ)
    (hstT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstU : ∀ (q : ℕ), q.Prime → q ∣ M → ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeULinH 2 q).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstD : ∀ (d : (ZMod M)ˣ), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.diamondLinH 2 d).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstC : ∀ (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
      (∀ f g : CuspForm (CohCarrier.GammaH M H) 2,
        (∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ))) →
          φ' g = -(starRingEnd ℂ) (φ f)) →
      φ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H) →
        φ' ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) :
    ∃ v : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →+
        (Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) ⧸ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)),
      Function.Bijective v ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
          (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        v z = Submodule.Quotient.mk φ →
        v ((haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H ℓ) z) =
          Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)) ∧
      (∀ (q : ℕ) (hq : q.Prime), q ∣ M →
          ∀ (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        v z = Submodule.Quotient.mk φ →
        v ((haveI : NeZero q := ⟨hq.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H q) z) =
          Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap φ)) ∧
      (∀ (d : (ZMod M)ˣ)
          (σ : ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) ≃ₐ[ℂ]
            ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))),
        (∀ (k : ℤ) (f g : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
            (pf pg : PowerSeries ℤ) (hf : ModularCurve.IsIntegralQExp f pf) (hg : ModularCurve.IsIntegralQExp g pg)
            (hg0 : ModularCurve.intSeriesC ℚ pg ≠ 0) (γ : SL(2, ℤ)),
            γ ∈ CongruenceSubgroup.Gamma0 M → ((γ 0 0 : ℤ) : ZMod M) = (d : ZMod M) →
            ((σ ⟨ModularCurve.coeffEmb ℂ (ModularCurve.intSeriesC ℚ pf / ModularCurve.intSeriesC ℚ pg),
                  ModularCurve.coeffEmb_mem_laurentBaseChange ℂ
                    (ModularCurve.div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :
                ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))) : LaurentSeries ℂ) *
                HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g ∣[k] (γ : GL (Fin 2) ℝ))) =
              HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f ∣[k] (γ : GL (Fin 2) ℝ)))) →
        ∀ (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
          v z = Submodule.Quotient.mk φ →
          v (AlgebraicCurve.SemilinearAut.ofAlgAut σ • z) =
            Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap φ)) ∧
      ∀ (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
        (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        (∀ f g : CuspForm (CohCarrier.GammaH M H) 2,
          (∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ))) →
            φ' g = -(starRingEnd ℂ) (φ f)) →
        v z = Submodule.Quotient.mk φ →
        v (complexConjAlgEquiv • z) = Submodule.Quotient.mk φ' := by
  have _ := hinC
  have _ := hstT
  have _ := hstU
  have _ := hstD
  have _ := hstC
  obtain ⟨v, hv⟩ := ModularUniformization.exists_abelJacobiUniformization M H
  refine ⟨v, ?_⟩
  simpa only [IsAbelJacobiUniformization, IsAbelJacobiHeckeTEquivariant,
    IsAbelJacobiHeckeUEquivariant, IsAbelJacobiDiamondEquivariant,
    IsAbelJacobiConjEquivariant, IsConjPartner, IsDiamondAutXH] using hv

end ModularCurve

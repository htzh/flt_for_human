/-
# Modular uniformization: the Hecke-equivariant `Pic⁰` presentation of `X_H(M)`

The pin's modular mouth

`ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`

isolated in `Reserve/AbelJacobi/ModularUniformization.lean`. The proof below is the pin's
817-line proof with its
glue and operator rows ported to the tree's vocabulary. Two facts are assumed where
the tree does not yet have them:

* `(C₀)` is the tree theorem
  `ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`
  (`ModularCurve/Period/CriterionC0XH.lean`);
* `(C₁)` is the one missing analytic input. It is stated here as
  `ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
  with a `sorry` body; every other declaration in this module is proved.
-/
import FLTForHuman.ModularCurve.Period.AbelJacobiMap
import FLTForHuman.ModularCurve.Period.CriterionC0XH
import FLTForHuman.ModularCurve.Period.HeckeStability
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
import FLTForHuman.ModularCurve.XH.HeckeOperator
import FLTForHuman.ModularCurve.XH.Operators
import FLTForHuman.ModularForms.ConjInvolution
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.ModularForms.EichlerShimura.EichlerIntegral
import FLTForHuman.ModularForms.Defs.GammaH

set_option autoImplicit false

noncomputable section

open UpperHalfPlane AlgebraicCurve Filter
open scoped MatrixGroups Topology ModularForm


namespace ModularCurve

namespace ComplexPlaceDictionaryOf

/-- **`(C₁)` at `X_H(M)`** — the pin's row
`ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
(133 lines). This is the one analytic obligation of the modular mouth not yet in the tree;
it is stubbed here so that the rest of the consumer is isolated and typechecked. -/
theorem isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := by
  sorry

end ComplexPlaceDictionaryOf
namespace ModularUniformization

section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => (CohCarrier.GammaH M H)
local notation "SH" => CuspForm Γ 2
local notation "Λ" => ModularCurve.periodLatticeOf Γ

/-! ## The missing converse Abel row -/



/-! ## Period-sum identities for the glue -/

section PeriodIdentities


private theorem periodAlongOf_eq_periodAlongOf_I_sub (τ₀ τ₁ : UpperHalfPlane) :
    ModularCurve.periodAlongOf Γ τ₀ τ₁ =
      ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ₁ -
        ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ₀ := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  rw [LinearMap.sub_apply, ModularCurve.periodAlongOf_eq_sub Γ f hF.1,
    ModularCurve.periodAlongOf_eq_sub Γ f hF.1, ModularCurve.periodAlongOf_eq_sub Γ f hF.1]
  ring

/-- `periodSum` applied to `mapDomain` along a map of `ℍ`. -/
private theorem periodSum_mapDomain (g : UpperHalfPlane → UpperHalfPlane) (c : UpperHalfPlane →₀ ℤ) :
    (ModularCurve.PeriodSum.periodSum (M := M) (H := H) (Finsupp.mapDomain g c)) =
      c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I (g τ) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single,
      ModularCurve.PeriodSum.periodSum_single, ih,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul]),
      Finsupp.sum_single_index (by simp)]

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


private def IsPartner (φ φ' : Module.Dual ℂ SH) : Prop :=
  ∀ f g : SH,
    (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
      φ' g = -starRingEnd ℂ (φ f)

omit [NeZero M] in
private theorem IsPartner.sub {φ φ' ψ ψ' : Module.Dual ℂ SH} (h₁ : IsPartner φ φ')
    (h₂ : IsPartner ψ ψ') : IsPartner (φ - ψ) (φ' - ψ') := by
  intro f g hfg
  rw [LinearMap.sub_apply, LinearMap.sub_apply, h₁ f g hfg, h₂ f g hfg, map_sub]
  ring

private theorem isPartner_periodSum_mapDomain_J (c : UpperHalfPlane →₀ ℤ) :
    IsPartner (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c)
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

/-! ## The Abel–Jacobi map on `Pic⁰(X_H)` -/

section AJClass



/-- A fixed `j`-line in `XH(M)`. -/
private def jH0 : XH M H := (ModularCurve.AbelJacobiMap.exists_jH M H).choose

private theorem jH0_coe : (jH0 (M := M) (H := H) : LaurentSeries ℂ) = ModularCurve.jqModC ℂ :=
  (ModularCurve.AbelJacobiMap.exists_jH M H).choose_spec

/-- The function part of a chosen decomposition `E = div(fn E) + pt_* (lift E)`. -/
private def fn (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : XH M H :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose

/-- The exponent part of the chosen decomposition. -/
private def lift (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : UpperHalfPlane →₀ ℤ :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose_spec.choose

private theorem fn_ne_zero (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : fn D E ≠ 0 :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose_spec.choose_spec.1

private theorem decomp_spec (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) (v : Place ℂ (XH M H)) :
    E v = v.ord (fn D E) + Finsupp.mapDomain D.pt (lift D E) v :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose_spec.choose_spec.2 v

private theorem exists_div (x : XH M H) (hx : x ≠ 0) :
    ∃ Dx : Divisor ℂ (XH M H), (∀ v, Dx v = v.ord x) ∧ Divisor.degree Dx = 0 := by
  have : HasPrincipalDivisors ℂ (XH M H) := ModularCurve.hasPrincipalDivisors_XH M H
  exact HasPrincipalDivisors.exists_divisor x hx

/-- A chosen decomposition of a point divisor relation, using `(C₀)` at `X_H`. -/
private theorem periodSum_mem_of_forall_eq_ord (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {c : UpperHalfPlane →₀ ℤ} {x : XH M H}
    (hx : x ≠ 0) (h : ∀ v, Finsupp.mapDomain D.pt c v = v.ord x) :
    ModularCurve.PeriodSum.periodSum (M := M) (H := H) c ∈ Λ := by
  rw [ModularCurve.PeriodSum.periodSum_apply]
  exact ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
    M H D c ⟨x, hx, h⟩

private theorem mk_periodSum_eq_of_rel (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {c₁ c₂ : UpperHalfPlane →₀ ℤ} {x : XH M H}
    (hx : x ≠ 0)
    (h : ∀ v, Finsupp.mapDomain D.pt c₁ v = Finsupp.mapDomain D.pt c₂ v + v.ord x) :
    (Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c₁) : (Module.Dual ℂ SH) ⧸ Λ) =
      (Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c₂) : (Module.Dual ℂ SH) ⧸ Λ) := by
  rw [Submodule.Quotient.eq, ← map_sub]
  refine periodSum_mem_of_forall_eq_ord D hx fun v => ?_
  simp only [Finsupp.mapDomain_sub, Finsupp.sub_apply]
  rw [h v]
  ring

private def ajClassFun (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : (Module.Dual ℂ SH ⧸ Λ) :=
  Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) (lift D E))

private theorem ajClassFun_eq (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {E : Divisor ℂ (XH M H)} {x : XH M H} {c : UpperHalfPlane →₀ ℤ}
    (hx : x ≠ 0) (h : ∀ v, E v = v.ord x + Finsupp.mapDomain D.pt c v) :
    ajClassFun D E =
      Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c) := by
  refine mk_periodSum_eq_of_rel D (x := x * (fn D E)⁻¹)
    (mul_ne_zero hx (inv_ne_zero (fn_ne_zero D E))) fun v => ?_
  have h1 := decomp_spec D E v
  have h2 := h v
  rw [v.ord_mul hx (inv_ne_zero (fn_ne_zero D E)), v.ord_inv]
  linarith

private theorem ajClassFun_add (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E₁ E₂ : Divisor ℂ (XH M H)) :
    ajClassFun D (E₁ + E₂) = ajClassFun D E₁ + ajClassFun D E₂ := by
  have h : ∀ v, (E₁ + E₂) v = v.ord (fn D E₁ * fn D E₂) +
      Finsupp.mapDomain D.pt (lift D E₁ + lift D E₂) v := by
    intro v
    rw [Finsupp.coe_add, Pi.add_apply, decomp_spec D E₁ v, decomp_spec D E₂ v,
      v.ord_mul (fn_ne_zero D E₁) (fn_ne_zero D E₂), Finsupp.mapDomain_add,
      Finsupp.coe_add, Pi.add_apply]
    ring
  rw [ajClassFun_eq D (mul_ne_zero (fn_ne_zero D E₁) (fn_ne_zero D E₂)) h, map_add,
    Submodule.Quotient.mk_add]
  rfl

private def ajClass (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
    Divisor ℂ (XH M H) →+ (Module.Dual ℂ SH ⧸ Λ) :=
  AddMonoidHom.mk' (ajClassFun D) (ajClassFun_add D)

private theorem ajClass_apply (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : ajClass D E = ajClassFun D E := rfl

private theorem ajClass_mapDomain (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ) :
    ajClass D (Finsupp.mapDomain D.pt c) =
      Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c) :=
  ajClassFun_eq D (x := 1) one_ne_zero fun v => by simp

private theorem ajClass_eq_zero_of_mem_principal (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {E : Divisor ℂ (XH M H)}
    (hE : E ∈ Divisor.principal (K := ℂ) (F := XH M H)) : ajClass D E = 0 := by
  obtain ⟨x, hx, h⟩ := hE
  rw [ajClass_apply, ajClassFun_eq D (c := 0) hx fun v => by simp [h v], map_zero,
    Submodule.Quotient.mk_zero]

private theorem degree_mapDomain_lift_eq_zero (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {E : Divisor ℂ (XH M H)}
    (hE : Divisor.degree E = 0) :
    Divisor.degree (Finsupp.mapDomain D.pt (lift D E)) = 0 := by
  obtain ⟨Dx, hDx, hdeg⟩ := exists_div (fn D E) (fn_ne_zero D E)
  have : Finsupp.mapDomain D.pt (lift D E) = E - Dx := by
    ext v
    rw [Finsupp.coe_sub, Pi.sub_apply, decomp_spec D E v, hDx v]
    ring
  rw [this, map_sub, hE, hdeg, sub_zero]

private theorem exists_eq_add_mapDomain_lift (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    ∃ Dx : Divisor ℂ (XH M H), Dx ∈ Divisor.principal (K := ℂ) (F := XH M H) ∧
      (E : Divisor ℂ (XH M H)) = Dx + Finsupp.mapDomain D.pt (lift D (E : Divisor ℂ (XH M H))) ∧
      ((lift D (E : Divisor ℂ (XH M H))).sum fun _ n => n) = 0 := by
  obtain ⟨Dx, hDx, hdegx⟩ := exists_div (fn D (E : Divisor ℂ (XH M H))) (fn_ne_zero D (E : Divisor ℂ (XH M H)))
  refine ⟨Dx, ⟨fn D (E : Divisor ℂ (XH M H)), fn_ne_zero D (E : Divisor ℂ (XH M H)), hDx⟩, ?_, ?_⟩
  · ext v
    rw [Finsupp.coe_add, Pi.add_apply, decomp_spec D (E : Divisor ℂ (XH M H)) v, hDx v]
  · rw [← ModularCurve.HeckeAbelJacobiH.degree_mapDomain_pt D]
    exact degree_mapDomain_lift_eq_zero D E.2

private def abelJacobi (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
    Pic0 ℂ (XH M H) →+ ((Module.Dual ℂ SH ⧸ Λ)) :=
  QuotientAddGroup.lift _ ((ajClass D).comp (Divisor.degZero (K := ℂ) (F := XH M H)).subtype)
    (by
      intro E hE
      rw [AddSubgroup.mem_addSubgroupOf] at hE
      exact ajClass_eq_zero_of_mem_principal D hE)

private theorem abelJacobi_mk (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    abelJacobi D (Pic0.mk E) = ajClass D (E : Divisor ℂ (XH M H)) :=
  rfl

private theorem abelJacobi_injective (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
    Function.Injective (abelJacobi D) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  rw [abelJacobi_mk, ajClass_apply, ajClassFun, Submodule.Quotient.mk_eq_zero,
    ModularCurve.PeriodSum.periodSum_apply] at hz
  have hdeg := degree_mapDomain_lift_eq_zero D (E := (E : Divisor ℂ (XH M H))) E.2
  obtain ⟨y, hy, hEy⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
      M H D (lift D (E : Divisor ℂ (XH M H))) hdeg hz
  refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
  rw [AddSubgroup.mem_addSubgroupOf]
  refine ⟨fn D (E : Divisor ℂ (XH M H)) * y,
    mul_ne_zero (fn_ne_zero D _) hy, fun v => ?_⟩
  rw [v.ord_mul (fn_ne_zero D _) hy, ← hEy v]
  exact decomp_spec D (E : Divisor ℂ (XH M H)) v

private def twoPoint (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (τ₀ τ₁ : UpperHalfPlane) : Divisor.degZero (K := ℂ) (F := XH M H) :=
  ⟨Finsupp.mapDomain D.pt (Finsupp.single τ₁ 1 - Finsupp.single τ₀ 1), by
    rw [Divisor.mem_degZero, ModularCurve.HeckeAbelJacobiH.degree_mapDomain_pt D,
      Finsupp.sum_sub_index (fun _ _ _ => rfl)]
    simp⟩

private theorem abelJacobi_twoPoint (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (τ₀ τ₁ : UpperHalfPlane) :
    abelJacobi D (Pic0.mk (twoPoint D τ₀ τ₁)) =
      Submodule.Quotient.mk (p := Λ) (ModularCurve.periodAlongOf Γ τ₀ τ₁) := by
  rw [abelJacobi_mk, twoPoint, ajClass_mapDomain, map_sub,
    ModularCurve.PeriodSum.periodSum_single, ModularCurve.PeriodSum.periodSum_single,
    one_smul, one_smul]
  congr 1
  exact (periodAlongOf_eq_periodAlongOf_I_sub τ₀ τ₁).symm


section SurjAndTransport


private theorem abelJacobi_surjective
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
    Function.Surjective (abelJacobi D) := by
  intro y
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (p := Λ) y
  have key : AddSubgroup.closure (Set.range fun p : ℍ × ℍ => ModularCurve.periodAlongOf Γ p.1 p.2) ≤
      (abelJacobi D).range.comap (Submodule.mkQ Λ).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨Pic0.mk (twoPoint D p.1 p.2), abelJacobi_twoPoint D p.1 p.2⟩
  have hφ : φ ∈ AddSubgroup.closure
      (Set.range fun p : ℍ × ℍ => ModularCurve.periodAlongOf Γ p.1 p.2) := by
    rw [ModularCurve.addSubgroupClosure_range_periodAlongOf_eq_top Γ]; trivial
  exact key hφ

/-- The `SemilinearAut` transport on `mapDomain` from `pt`-transport. -/
private theorem smul_mapDomain_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (g : SemilinearAut ℂ (XH M H)) (m : UpperHalfPlane → UpperHalfPlane)
    (hg : ∀ τ : UpperHalfPlane, g • D.pt τ = D.pt (m τ)) (c : UpperHalfPlane →₀ ℤ) :
    g • (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) =
      Finsupp.mapDomain D.pt (Finsupp.mapDomain m c) := by
  rw [SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext τ
  simp only [Function.comp_apply, hg]

private theorem abelJacobi_smul_eq
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (g : SemilinearAut ℂ (XH M H)) (m : UpperHalfPlane → UpperHalfPlane)
    (hg : ∀ τ : UpperHalfPlane, g • D.pt τ = D.pt (m τ))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    abelJacobi D (g • Pic0.mk E) =
      Submodule.Quotient.mk (p := Λ)
        (ModularCurve.PeriodSum.periodSum (M := M) (H := H)
          (Finsupp.mapDomain m (lift D (E : Divisor ℂ (XH M H))))) := by
  rw [SemilinearAut.pic0_smul_mk, abelJacobi_mk, SemilinearAut.coe_degZeroSMulHom]
  obtain ⟨Dx, hprinx, hE, -⟩ := exists_eq_add_mapDomain_lift D E
  have h1 : g • (E : Divisor ℂ (XH M H)) =
      g • Dx + Finsupp.mapDomain D.pt (Finsupp.mapDomain m (lift D (E : Divisor ℂ (XH M H)))) := by
    conv_lhs => rw [hE]
    rw [smul_add, smul_mapDomain_pt D g m hg]
  rw [h1, map_add, ajClass_eq_zero_of_mem_principal D (SemilinearAut.smul_mem_principal g hprinx),
    zero_add, ajClass_mapDomain]

end SurjAndTransport

/-! ## Hecke `T_ℓ`/`U_q` equivariance of the mouth -/

section HeckeEquiv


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
    (hcard : ∀ c : UpperHalfPlane →₀ ℤ,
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
  obtain ⟨c', hc', hmem⟩ := hcard (lift D (E : Divisor ℂ (XH M H))) hdeg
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
    (hσ : ∀ (k : ℤ) (f g : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
        (pf pg : PowerSeries ℤ) (hf : ModularCurve.IsIntegralQExp f pf)
        (hg : ModularCurve.IsIntegralQExp g pg) (hg0 : ModularCurve.intSeriesC ℚ pg ≠ 0)
        (γ : SL(2, ℤ)),
        γ ∈ CongruenceSubgroup.Gamma0 M → ((γ 0 0 : ℤ) : ZMod M) = (d : ZMod M) →
        ((σ ⟨ModularCurve.coeffEmb ℂ (ModularCurve.intSeriesC ℚ pf / ModularCurve.intSeriesC ℚ pg),
              ModularCurve.coeffEmb_mem_laurentBaseChange ℂ
                (ModularCurve.div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ : XH M H) :
              LaurentSeries ℂ) *
            HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g ∣[k] (γ : GL (Fin 2) ℝ))) =
          HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f ∣[k] (γ : GL (Fin 2) ℝ))))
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
    (hstC : ∀ (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
      (∀ f g : CuspForm (CohCarrier.GammaH M H) 2,
        (∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ))) →
          φ' g = -(starRingEnd ℂ) (φ f)) →
      φ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H) →
        φ' ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (z : Pic0 ℂ (XH M H)) (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2))
    (hφ : IsPartner (M := M) (H := H) φ φ')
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
  exact hstC _ _ ((isPartner_periodSum_mapDomain_J (M := M) (H := H)
    (lift D (E : Divisor ℂ (XH M H)))).sub hφ) hz

end DiamondConj

end Main

section FinalTheorem

theorem exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hinC : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), have : NeZero ℓ := ⟨hℓ.ne_zero⟩;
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
    ∃ v : Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →+
        (Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) ⧸ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)),
      Function.Bijective v ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
          (z : Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        v z = Submodule.Quotient.mk φ →
        v ((have : NeZero ℓ := ⟨hℓ.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H ℓ) z) =
          Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)) ∧
      (∀ (q : ℕ) (hq : q.Prime), q ∣ M →
          ∀ (z : Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        v z = Submodule.Quotient.mk φ →
        v ((have : NeZero q := ⟨hq.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H q) z) =
          Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap φ)) ∧
      (∀ (d : (ZMod M)ˣ)
          (σ : ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) ≃ₐ[ℂ]
            ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))),
        (∀ (k : ℤ) (f g : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
            (pf pg : PowerSeries ℤ) (hf : ModularCurve.IsIntegralQExp f pf)
            (hg : ModularCurve.IsIntegralQExp g pg) (hg0 : ModularCurve.intSeriesC ℚ pg ≠ 0)
            (γ : SL(2, ℤ)),
            γ ∈ CongruenceSubgroup.Gamma0 M → ((γ 0 0 : ℤ) : ZMod M) = (d : ZMod M) →
            ((σ ⟨ModularCurve.coeffEmb ℂ (ModularCurve.intSeriesC ℚ pf / ModularCurve.intSeriesC ℚ pg),
                  ModularCurve.coeffEmb_mem_laurentBaseChange ℂ
                    (ModularCurve.div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :
                ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))) : LaurentSeries ℂ) *
                HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g ∣[k] (γ : GL (Fin 2) ℝ))) =
              HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f ∣[k] (γ : GL (Fin 2) ℝ)))) →
        ∀ (z : Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
          v z = Submodule.Quotient.mk φ →
          v (AlgebraicCurve.SemilinearAut.ofAlgAut σ • z) =
            Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap φ)) ∧
      ∀ (z : Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
        (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        (∀ f g : CuspForm (CohCarrier.GammaH M H) 2,
          (∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ))) →
            φ' g = -(starRingEnd ℂ) (φ f)) →
        v z = Submodule.Quotient.mk φ →
        v (complexConjAlgEquiv • z) = Submodule.Quotient.mk φ' := by
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) (ModularCurve.xHFunctionField M H) rfl
  refine ⟨abelJacobi D, ⟨abelJacobi_injective D, abelJacobi_surjective D⟩, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ hℓM z φ hz
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ := hinC ℓ hℓ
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
  · intro q hq hqM z φ hz
    have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ := hinC q hq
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
  · intro d σ hσ z φ hz
    exact abelJacobi_diamond D hstD d σ hσ z φ hz
  · intro z φ φ' hφ hz
    exact abelJacobi_conj D hstC z φ φ' hφ hz

end FinalTheorem

end ModularUniformization

export ModularUniformization (exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf)

end ModularCurve

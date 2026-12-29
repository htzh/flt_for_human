/-
# The Hecke-free modular Abel–Jacobi bijection

The bare Abel–Jacobi bijection
`abelJacobi : Pic⁰(X_H(M)) → Dual ℂ (S₂(Γ_H(M))) ⧸ Λ_H`
and its two directions (injectivity from `(C₁)` and surjectivity from `(C₀)` plus the
period-spanning theorem), together with the period-sum computation on divisors of the form
`mapDomain D.pt c`.  This module deliberately imports only the three Hecke-free inputs
`AbelJacobiMap`, `CriterionC0XH`, and `PeriodDictionary`; the Hecke, diamond, and
conjugation equivariance wrapper lives in `ModularUniformization.lean` above it.
-/
module

public import FLTForHuman.ModularCurve.Period.AbelJacobiMap
public import FLTForHuman.ModularCurve.Period.CriterionC0XH
public import FLTForHuman.ModularCurve.Period.PeriodDictionary

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open UpperHalfPlane AlgebraicCurve Filter
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve

namespace ModularUniformization

section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => (CohCarrier.GammaH M H)
local notation "SH" => CuspForm Γ 2
local notation "Λ" => ModularCurve.periodLatticeOf Γ

/-! ## Period-sum identities used by the bijection -/

theorem periodAlongOf_eq_periodAlongOf_I_sub (τ₀ τ₁ : UpperHalfPlane) :
    ModularCurve.periodAlongOf Γ τ₀ τ₁ =
      ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ₁ -
        ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ₀ := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  rw [LinearMap.sub_apply, ModularCurve.periodAlongOf_eq_sub Γ f hF.1,
    ModularCurve.periodAlongOf_eq_sub Γ f hF.1, ModularCurve.periodAlongOf_eq_sub Γ f hF.1]
  ring

/-- `periodSum` applied to `mapDomain` along a map of `ℍ`. -/
theorem periodSum_mapDomain (g : UpperHalfPlane → UpperHalfPlane) (c : UpperHalfPlane →₀ ℤ) :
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

/-! ## The Abel–Jacobi map on `Pic⁰(X_H)` -/

section AJClass



/-- A fixed `j`-line in `XH(M)`. -/
def jH0 : XH M H := (ModularCurve.AbelJacobiMap.exists_jH M H).choose

theorem jH0_coe : (jH0 (M := M) (H := H) : LaurentSeries ℂ) = ModularCurve.jqModC ℂ :=
  (ModularCurve.AbelJacobiMap.exists_jH M H).choose_spec

/-- The function part of a chosen decomposition `E = div(fn E) + pt_* (lift E)`. -/
def fn (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : XH M H :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose

/-- The exponent part of the chosen decomposition. -/
def lift (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : UpperHalfPlane →₀ ℤ :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose_spec.choose

theorem fn_ne_zero (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : fn D E ≠ 0 :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose_spec.choose_spec.1

theorem decomp_spec (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) (v : Place ℂ (XH M H)) :
    E v = v.ord (fn D E) + Finsupp.mapDomain D.pt (lift D E) v :=
  (ModularCurve.AbelJacobiMap.exists_decomp M H D (jH0 (M := M) (H := H)) jH0_coe E).choose_spec.choose_spec.2 v

theorem exists_div (x : XH M H) (hx : x ≠ 0) :
    ∃ Dx : Divisor ℂ (XH M H), (∀ v, Dx v = v.ord x) ∧ Divisor.degree Dx = 0 := by
  have : HasPrincipalDivisors ℂ (XH M H) := ModularCurve.hasPrincipalDivisors_XH M H
  exact HasPrincipalDivisors.exists_divisor x hx

/-- A chosen decomposition of a point divisor relation, using `(C₀)` at `X_H`. -/
theorem periodSum_mem_of_forall_eq_ord (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {c : UpperHalfPlane →₀ ℤ} {x : XH M H}
    (hx : x ≠ 0) (h : ∀ v, Finsupp.mapDomain D.pt c v = v.ord x) :
    ModularCurve.PeriodSum.periodSum (M := M) (H := H) c ∈ Λ := by
  rw [ModularCurve.PeriodSum.periodSum_apply]
  exact ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
    M H D c ⟨x, hx, h⟩

theorem mk_periodSum_eq_of_rel (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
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

def ajClassFun (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : (Module.Dual ℂ SH ⧸ Λ) :=
  Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) (lift D E))

theorem ajClassFun_eq (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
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

theorem ajClassFun_add (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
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

def ajClass (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
    Divisor ℂ (XH M H) →+ (Module.Dual ℂ SH ⧸ Λ) :=
  AddMonoidHom.mk' (ajClassFun D) (ajClassFun_add D)

theorem ajClass_apply (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor ℂ (XH M H)) : ajClass D E = ajClassFun D E := rfl

theorem ajClass_mapDomain (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ) :
    ajClass D (Finsupp.mapDomain D.pt c) =
      Submodule.Quotient.mk (p := Λ) (ModularCurve.PeriodSum.periodSum (M := M) (H := H) c) :=
  ajClassFun_eq D (x := 1) one_ne_zero fun v => by simp

theorem ajClass_eq_zero_of_mem_principal (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {E : Divisor ℂ (XH M H)}
    (hE : E ∈ Divisor.principal (K := ℂ) (F := XH M H)) : ajClass D E = 0 := by
  obtain ⟨x, hx, h⟩ := hE
  rw [ajClass_apply, ajClassFun_eq D (c := 0) hx fun v => by simp [h v], map_zero,
    Submodule.Quotient.mk_zero]

theorem degree_mapDomain_lift_eq_zero (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    {E : Divisor ℂ (XH M H)}
    (hE : Divisor.degree E = 0) :
    Divisor.degree (Finsupp.mapDomain D.pt (lift D E)) = 0 := by
  obtain ⟨Dx, hDx, hdeg⟩ := exists_div (fn D E) (fn_ne_zero D E)
  have : Finsupp.mapDomain D.pt (lift D E) = E - Dx := by
    ext v
    rw [Finsupp.coe_sub, Pi.sub_apply, decomp_spec D E v, hDx v]
    ring
  rw [this, map_sub, hE, hdeg, sub_zero]

theorem exists_eq_add_mapDomain_lift (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    ∃ Dx : Divisor ℂ (XH M H), Dx ∈ Divisor.principal (K := ℂ) (F := XH M H) ∧
      (E : Divisor ℂ (XH M H)) = Dx + Finsupp.mapDomain D.pt (lift D (E : Divisor ℂ (XH M H))) ∧
      ((lift D (E : Divisor ℂ (XH M H))).sum fun _ n => n) = 0 := by
  obtain ⟨Dx, hDx, hdegx⟩ := exists_div (fn D (E : Divisor ℂ (XH M H))) (fn_ne_zero D (E : Divisor ℂ (XH M H)))
  refine ⟨Dx, ⟨fn D (E : Divisor ℂ (XH M H)), fn_ne_zero D (E : Divisor ℂ (XH M H)), hDx⟩, ?_, ?_⟩
  · ext v
    rw [Finsupp.coe_add, Pi.add_apply, decomp_spec D (E : Divisor ℂ (XH M H)) v, hDx v]
  · rw [← ModularCurve.degree_mapDomain_pt M H D]
    exact degree_mapDomain_lift_eq_zero D E.2

def abelJacobi (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
    Pic0 ℂ (XH M H) →+ ((Module.Dual ℂ SH ⧸ Λ)) :=
  QuotientAddGroup.lift _ ((ajClass D).comp (Divisor.degZero (K := ℂ) (F := XH M H)).subtype)
    (by
      intro E hE
      rw [AddSubgroup.mem_addSubgroupOf] at hE
      exact ajClass_eq_zero_of_mem_principal D hE)

theorem abelJacobi_mk (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    abelJacobi D (Pic0.mk E) = ajClass D (E : Divisor ℂ (XH M H)) :=
  rfl

theorem abelJacobi_injective (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H)) :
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

def twoPoint (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (τ₀ τ₁ : UpperHalfPlane) : Divisor.degZero (K := ℂ) (F := XH M H) :=
  ⟨Finsupp.mapDomain D.pt (Finsupp.single τ₁ 1 - Finsupp.single τ₀ 1), by
    rw [Divisor.mem_degZero, ModularCurve.degree_mapDomain_pt M H D,
      Finsupp.sum_sub_index (fun _ _ _ => rfl)]
    simp⟩

theorem abelJacobi_twoPoint (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (τ₀ τ₁ : UpperHalfPlane) :
    abelJacobi D (Pic0.mk (twoPoint D τ₀ τ₁)) =
      Submodule.Quotient.mk (p := Λ) (ModularCurve.periodAlongOf Γ τ₀ τ₁) := by
  rw [abelJacobi_mk, twoPoint, ajClass_mapDomain, map_sub,
    ModularCurve.PeriodSum.periodSum_single, ModularCurve.PeriodSum.periodSum_single,
    one_smul, one_smul]
  congr 1
  exact (periodAlongOf_eq_periodAlongOf_I_sub τ₀ τ₁).symm


section SurjAndTransport


theorem abelJacobi_surjective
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
theorem smul_mapDomain_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ (ModularCurve.xHFunctionField M H))
    (g : SemilinearAut ℂ (XH M H)) (m : UpperHalfPlane → UpperHalfPlane)
    (hg : ∀ τ : UpperHalfPlane, g • D.pt τ = D.pt (m τ)) (c : UpperHalfPlane →₀ ℤ) :
    g • (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) =
      Finsupp.mapDomain D.pt (Finsupp.mapDomain m c) := by
  rw [SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext τ
  simp only [Function.comp_apply, hg]

theorem abelJacobi_smul_eq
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

end AJClass

/-- The modular Abel–Jacobi uniformization, with its value on the divisor presented by an
exponent of `ℍ` recorded.  This is the form consumed by the comparison of the modular and
curve period lattices. -/
theorem exists_abelJacobi_bijective_mapDomain
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H)) :
    ∃ v : Pic0 ℂ (ModularCurve.XH M H) →+
        (Module.Dual ℂ (ModularCurve.SH M H) ⧸
          ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)),
      Function.Bijective v ∧
      ∀ (c : UpperHalfPlane →₀ ℤ)
        (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (ModularCurve.XH M H)) = 0),
        v (Pic0.mk ⟨Finsupp.mapDomain D.pt c, hdeg⟩) =
          Submodule.Quotient.mk (p := ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
            (ModularCurve.PeriodSum.periodSum c) := by
  refine ⟨abelJacobi D, ⟨abelJacobi_injective D, abelJacobi_surjective D⟩, ?_⟩
  intro c hdeg
  rw [abelJacobi_mk]
  exact ajClass_mapDomain D c

end Main

end ModularUniformization

end ModularCurve

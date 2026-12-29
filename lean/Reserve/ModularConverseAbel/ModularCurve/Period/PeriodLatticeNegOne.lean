/-
  Enlarging a finite-index subgroup `Γ ≤ SL(2, ℤ)` by `-1` and its effect on periods.

  For `Γ ≤ SL(2, ℤ)` the subgroup `Γ⁺ = Γ ⊔ ⟨-1⟩` has the same weight-two cusp forms as `Γ`,
  because weight two is even and the slash by `-1` is the identity.  The module constructs the
  linear equivalence `CuspForm Γ⁺ 2 ≃ₗ[ℂ] CuspForm Γ 2` given by restriction, and identifies its
  dual with the inclusion of the duals: periods along `τ₀ → τ₁`, periods at `γ ∈ Γ`, the periods
  `periodOf Γ⁺ γ` and `periodOf Γ⁺ (-γ)`, and the period lattices `periodLatticeOf Γ` and
  `periodLatticeOf Γ⁺` match under the dual map.

  spec-pin: Theorems/Thm_ModularCurve_exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf.lean
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import FLTForHuman.LinearAlgebra.Matrix.SpecialLinearGroupSign
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ModularCurve

namespace Ws49

namespace PlusMinus

variable (Γ : Subgroup SL(2, ℤ))

/-- The subgroup `Γ ⊔ ⟨-1⟩` of `SL(2, ℤ)`. -/
abbrev pm : Subgroup SL(2, ℤ) := Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))

/-- `Γ` is contained in `Γ ⊔ ⟨-1⟩`. -/
theorem le_pm : Γ ≤ pm Γ := le_sup_left

/-- `-1` lies in `Γ ⊔ ⟨-1⟩`. -/
theorem neg_one_mem_pm : (-1 : SL(2, ℤ)) ∈ pm Γ :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

/-- `Γ ⊔ ⟨-1⟩` is closed under negation. -/
theorem neg_mem_pm {γ : SL(2, ℤ)} (h : γ ∈ pm Γ) : -γ ∈ pm Γ := by
  rw [← neg_one_mul]
  exact Subgroup.mul_mem _ (neg_one_mem_pm Γ) h

/-- An element of `Γ ⊔ ⟨-1⟩` is in `Γ` or its negative is. -/
theorem mem_pm_iff {γ : SL(2, ℤ)} : γ ∈ pm Γ ↔ γ ∈ Γ ∨ -γ ∈ Γ :=
  Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff Γ γ

/-- `Γ ⊔ ⟨-1⟩` has finite index when `Γ` does. -/
scoped instance finiteIndex_pm [Γ.FiniteIndex] : (pm Γ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (le_pm Γ)

/-- The inclusion of `Γ` into `Γ ⊔ ⟨-1⟩` remains an inclusion after mapping to `GL₂(ℝ)`. -/
theorem map_le_map : ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
    ((pm Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
  Subgroup.map_mono (le_pm Γ)

/-- Weight-two slash by `-1` is the identity. -/
theorem slash_neg_one_two (f : ℍ → ℂ) : f ∣[(2 : ℤ)] (-1 : SL(2, ℤ)) = f := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have hsmul : (-1 : SL(2, ℤ)) • τ = τ := by
    rw [ModularGroup.SL_neg_smul, one_smul]
  have hden : denom (-1 : SL(2, ℤ)) τ = -1 := by
    simp [denom]
  rw [hsmul, hden]
  norm_num

/-- Weight-two slash by `-γ` equals weight-two slash by `γ`. -/
theorem slash_neg_two (f : ℍ → ℂ) (γ : SL(2, ℤ)) : f ∣[(2 : ℤ)] (-γ) = f ∣[(2 : ℤ)] γ := by
  rw [← neg_one_mul, SlashAction.slash_mul, slash_neg_one_two]

/-- Restriction of a weight-two cusp form from `Γ ⊔ ⟨-1⟩` to `Γ`. -/
def res (f : CuspForm (pm Γ) 2) : CuspForm Γ 2 where
  toFun := f
  slash_action_eq' γ hγ := SlashInvariantFormClass.slash_action_eq f γ (map_le_map Γ hγ)
  holo' := f.holo'
  zero_at_cusps' hc := CuspFormClass.zero_at_cusps f (hc.mono (map_le_map Γ))

/-- The underlying function of a restricted cusp form is unchanged. -/
@[scoped simp] theorem res_apply (f : CuspForm (pm Γ) 2) (τ : ℍ) : res Γ f τ = f τ := rfl

/-- The coercion of a restricted cusp form is the coercion of the original. -/
theorem coe_res (f : CuspForm (pm Γ) 2) : ⇑(res Γ f) = ⇑f := rfl

def _root_.ModularCurve.Ws49.PlusMinus.ext [Γ.FiniteIndex] (g : CuspForm Γ 2) :
    CuspForm (pm Γ) 2 where
  toFun := g
  slash_action_eq' γ hγ := by
    obtain ⟨γ, hγ', rfl⟩ := hγ
    rcases (mem_pm_iff Γ).mp hγ' with h | h
    · exact SlashInvariantFormClass.slash_action_eq g _ ⟨γ, h, rfl⟩
    · have e1 : (⇑g) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ) =
          (⇑g) ∣[(2 : ℤ)] γ := rfl
      rw [e1, ← slash_neg_two, ModularForm.SL_slash]
      exact SlashInvariantFormClass.slash_action_eq g _ ⟨-γ, h, rfl⟩
  holo' := g.holo'
  zero_at_cusps' {c} hc := by
    have hc' : IsCusp c ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      exact hc
    exact CuspFormClass.zero_at_cusps g hc'

/-- The underlying function of the extension of a cusp form from `Γ` is unchanged. -/
@[scoped simp] theorem ext_apply [Γ.FiniteIndex] (g : CuspForm Γ 2) (τ : ℍ) : ext Γ g τ = g τ := rfl

/-- The linear equivalence `CuspForm (Γ ⊔ ⟨-1⟩) 2 ≃ₗ[ℂ] CuspForm Γ 2` given by restriction. -/
def resEquiv [Γ.FiniteIndex] : CuspForm (pm Γ) 2 ≃ₗ[ℂ] CuspForm Γ 2 where
  toFun := res Γ
  invFun := ext Γ
  map_add' f f' := by ext τ; rfl
  map_smul' c f := by ext τ; rfl
  left_inv f := by ext τ; rfl
  right_inv g := by ext τ; rfl

/-- `resEquiv` acts on a form by restriction. -/
@[scoped simp] theorem resEquiv_apply [Γ.FiniteIndex] (f : CuspForm (pm Γ) 2) (τ : ℍ) :
    resEquiv Γ f τ = f τ := rfl

/-- The inverse of `resEquiv` acts on a form by extension. -/
@[scoped simp] theorem resEquiv_symm_apply [Γ.FiniteIndex] (g : CuspForm Γ 2) (τ : ℍ) :
    (resEquiv Γ).symm g τ = g τ := rfl

/-- Periods along `τ₀ → τ₁` are unchanged by restriction. -/
theorem periodAlongOf_res (f : CuspForm (pm Γ) 2) (τ₀ τ₁ : ℍ) :
    periodAlongOf Γ τ₀ τ₁ (res Γ f) = periodAlongOf (pm Γ) τ₀ τ₁ f := by
  rw [periodAlongOf_apply, periodAlongOf_apply]
  rfl

/-- The dual map of `resEquiv` takes periods of `Γ` to periods of `Γ ⊔ ⟨-1⟩`. -/
theorem dualMap_periodAlongOf [Γ.FiniteIndex] (τ₀ τ₁ : ℍ) :
    (resEquiv Γ).toLinearMap.dualMap (periodAlongOf Γ τ₀ τ₁) = periodAlongOf (pm Γ) τ₀ τ₁ := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.dualMap_apply]
  exact periodAlongOf_res Γ f τ₀ τ₁

/-- `periodOf` is `periodAlongOf` along `I → γ • I`. -/
theorem periodOf_eq (γ : Γ) :
    periodOf Γ γ = periodAlongOf Γ UpperHalfPlane.I ((γ : SL(2, ℤ)) • UpperHalfPlane.I) :=
  rfl

/-- The dual map of `resEquiv` takes `periodOf Γ γ` to the corresponding period in `Γ ⊔ ⟨-1⟩`. -/
theorem dualMap_periodOf [Γ.FiniteIndex] (γ : Γ) :
    (resEquiv Γ).toLinearMap.dualMap (periodOf Γ γ) = periodOf (pm Γ) ⟨γ, le_pm Γ γ.2⟩ := by
  rw [periodOf_eq, dualMap_periodAlongOf]
  rfl

/-- `periodOf Γ⁺` is invariant under replacing `γ` by `-γ`. -/
theorem periodOf_neg (γ : SL(2, ℤ)) (h₁ : γ ∈ pm Γ) (h₂ : -γ ∈ pm Γ) :
    periodOf (pm Γ) ⟨-γ, h₂⟩ = periodOf (pm Γ) ⟨γ, h₁⟩ := by
  show periodAlongOf (pm Γ) UpperHalfPlane.I ((-γ) • UpperHalfPlane.I) =
    periodAlongOf (pm Γ) UpperHalfPlane.I (γ • UpperHalfPlane.I)
  rw [ModularGroup.SL_neg_smul]

/-- The dual map sends the range of `periodOf Γ` onto the range of `periodOf Γ⊔⟨-1⟩`. -/
theorem image_range_periodOf [Γ.FiniteIndex] :
    (resEquiv Γ).toLinearMap.dualMap '' Set.range (periodOf Γ) = Set.range (periodOf (pm Γ)) := by
  ext φ
  constructor
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨⟨γ, le_pm Γ γ.2⟩, (dualMap_periodOf Γ γ).symm⟩
  · rintro ⟨γ', rfl⟩
    rcases (mem_pm_iff Γ).mp γ'.2 with h | h
    · refine ⟨periodOf Γ ⟨γ', h⟩, ⟨_, rfl⟩, ?_⟩
      rw [dualMap_periodOf]
    · refine ⟨periodOf Γ ⟨-(γ' : SL(2, ℤ)), h⟩, ⟨_, rfl⟩, ?_⟩
      rw [dualMap_periodOf]
      exact periodOf_neg Γ (γ' : SL(2, ℤ)) γ'.2 (neg_mem_pm Γ γ'.2)

/-- The dual map of `resEquiv` as a `ℤ`-linear map. -/
def dualZ [Γ.FiniteIndex] :
    Module.Dual ℂ (CuspForm Γ 2) →ₗ[ℤ] Module.Dual ℂ (CuspForm (pm Γ) 2) :=
  ((resEquiv Γ).toLinearMap.dualMap).toAddMonoidHom.toIntLinearMap

/-- `dualZ` applies the dual map of `resEquiv`. -/
@[scoped simp] theorem dualZ_apply [Γ.FiniteIndex] (φ : Module.Dual ℂ (CuspForm Γ 2)) :
    dualZ Γ φ = (resEquiv Γ).toLinearMap.dualMap φ := rfl

/-- `dualZ` is injective. -/
theorem dualZ_injective [Γ.FiniteIndex] : Function.Injective (dualZ Γ) := fun φ ψ h => by
  simp only [dualZ_apply] at h
  exact (resEquiv Γ).toLinearMap.dualMap_injective_of_surjective (resEquiv Γ).surjective h

/-- `dualZ` carries `periodLatticeOf Γ` onto `periodLatticeOf Γ⊔⟨-1⟩`. -/
theorem map_periodLatticeOf [Γ.FiniteIndex] :
    (periodLatticeOf Γ).map (dualZ Γ) = periodLatticeOf (pm Γ) := by
  rw [periodLatticeOf, periodLatticeOf, Submodule.map_span]
  congr 1
  have : ⇑(dualZ Γ) = ⇑((resEquiv Γ).toLinearMap.dualMap) := rfl
  rw [this, image_range_periodOf]

/-- Membership in `periodLatticeOf Γ` is equivalent to membership of its dual image in
`periodLatticeOf Γ⊔⟨-1⟩`. -/
theorem mem_periodLatticeOf_iff [Γ.FiniteIndex] (φ : Module.Dual ℂ (CuspForm Γ 2)) :
    φ ∈ periodLatticeOf Γ ↔ (resEquiv Γ).toLinearMap.dualMap φ ∈ periodLatticeOf (pm Γ) := by
  rw [← map_periodLatticeOf, ← dualZ_apply]
  constructor
  · exact Submodule.mem_map_of_mem
  · intro h
    obtain ⟨ψ, hψ, hψφ⟩ := Submodule.mem_map.mp h
    rwa [← dualZ_injective Γ hψφ]

end PlusMinus

end Ws49

open scoped MatrixGroups in
/-- **Enlarging by `-1`:** there is a linear equivalence
`CuspForm (Γ ⊔ ⟨-1⟩) 2 ≃ₗ[ℂ] CuspForm Γ 2` given by restriction, whose dual map identifies
periods along segments, periods at `γ ∈ Γ`, the periods at `γ` and `-γ`, and the two period
lattices. -/
theorem exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ e : CuspForm ((Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ))) 2 ≃ₗ[ℂ] CuspForm Γ 2,
      (∀ f : CuspForm ((Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ))) 2,
        ∀ τ : UpperHalfPlane, e f τ = f τ) ∧
      (∀ g : CuspForm Γ 2, ∀ τ : UpperHalfPlane, e.symm g τ = g τ) ∧
      (∀ τ₀ τ₁ : UpperHalfPlane,
        e.toLinearMap.dualMap (ModularCurve.periodAlongOf Γ τ₀ τ₁) =
          ModularCurve.periodAlongOf (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) τ₀ τ₁) ∧
      (∀ γ : Γ, e.toLinearMap.dualMap (ModularCurve.periodOf Γ γ) =
          ModularCurve.periodOf (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)))
            ⟨γ, Subgroup.mem_sup_left γ.2⟩) ∧
      (∀ (γ : SL(2, ℤ)) (h₁ : γ ∈ Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)))
          (h₂ : -γ ∈ Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))),
        ModularCurve.periodOf (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) ⟨-γ, h₂⟩ =
          ModularCurve.periodOf (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) ⟨γ, h₁⟩) ∧
      (∀ φ : Module.Dual ℂ (CuspForm Γ 2),
        φ ∈ ModularCurve.periodLatticeOf Γ ↔
          e.toLinearMap.dualMap φ ∈
            ModularCurve.periodLatticeOf (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)))) :=
  ⟨Ws49.PlusMinus.resEquiv Γ,
    fun _ _ => rfl, fun _ _ => rfl,
    Ws49.PlusMinus.dualMap_periodAlongOf Γ,
    Ws49.PlusMinus.dualMap_periodOf Γ,
    Ws49.PlusMinus.periodOf_neg Γ,
    Ws49.PlusMinus.mem_periodLatticeOf_iff Γ⟩

end ModularCurve

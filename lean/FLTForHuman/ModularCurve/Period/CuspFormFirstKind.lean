/-
# The differential dictionary between weight-two cusp forms and first-kind differentials of `X_H(M)`

Constructs
`cuspFormFirstKindEquiv : CuspForm (Γ_H(M)) 2 ≃ₗ[ℂ] FirstKind (X_H(M))`
together with its `q`-expansion dictionary and the explicit `t = j` description
`Φ f = x • D j`, normalized by `x · θ(j) = q(f)`.

The construction uses the `Γ_H(M)` spanning family with integral `q`-coefficients (trace from
the `Γ₁(M)` integral basis), the `Γ_H(M)` regularity step over `ℚ̄`, the constant-field-extension
theorem for regular differentials, and the `q`-expansion inverse direction.  No modular
Riemann-bilinear, multiplier, or Petersson chain is used.
-/
import FLTForHuman.ModularCurve.Period.CuspFormRegularDifferentials
import FLTForHuman.ModularCurve.X1.RegularDifferentialsCuspForm
import FLTForHuman.ModularCurve.X1.IntegralityDifferential
import FLTForHuman.ModularCurve.Period.CuspFormDifferentialGammaH
import FLTForHuman.ModularCurve.QExpCalculus
import FLTForHuman.ModularCurve.QExpansionDifferentialLift
import FLTForHuman.ModularCurve.X1.CoeffMap
import FLTForHuman.ModularCurve.X1.FunctionFieldFinrankIsAlgClosed
import FLTForHuman.ModularCurve.XH.Curve
import FLTForHuman.ModularForms.Gamma1CuspStructure
import FLTForHuman.AlgebraicCurve.Differential.CorrespondenceRegularCFE
import FLTForHuman.ModularCurve.X1.Structure
import FLTForHuman.ModularForms.QCoeffClass
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open scoped MatrixGroups ModularForm TensorProduct
open AlgebraicCurve UpperHalfPlane HahnSeries
noncomputable section

namespace ModularCurve
namespace CuspFormFirstKind

local notation "ℚbar" => AlgebraicClosure ℚ

abbrev FB (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : IntermediateField ℚbar (LaurentSeries ℚbar) :=
  ModularCurve.qExpFunctionFieldC ℚbar (CohCarrier.GammaH M H)

abbrev FX (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : IntermediateField ℂ (LaurentSeries ℂ) :=
  ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)

/-- A fixed embedding of the algebraic closure of `ℚ` into `ℂ`. -/
noncomputable def iota0 : ℚbar →+* ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := ℚbar) (M := ℂ)).toRingHom

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The coefficient-change ring hom from the `ℚ̄`-function field to the `ℂ`-curve field. -/
def iotaF : ↥(FB M H) →+* ↥(FX M H) where
  toFun x := ⟨ModularCurve.coeffMap iota0 (x : LaurentSeries ℚbar), by
    rw [show (FX M H : IntermediateField ℂ (LaurentSeries ℂ)) =
        ModularCurve.qExpFunctionFieldC ℂ (CohCarrier.GammaH M H) from
      ModularCurve.laurentBaseChange_XH_eq M H]
    exact ModularCurve.QExpAutBaseChange.coeffMap_mem iota0 _ x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

@[simp] theorem coe_iotaF (x : ↥(FB M H)) :
    ((iotaF M H x : ↥(FX M H)) : LaurentSeries ℂ) =
      ModularCurve.coeffMap iota0 (x : LaurentSeries ℚbar) := rfl

section Main

local instance instAlgKC : Algebra ℚbar ℂ := iota0.toAlgebra
local instance instAlgFBFX : Algebra ↥(FB M H) ↥(FX M H) := (iotaF M H).toAlgebra
local instance instAlgKX : Algebra ℚbar ↥(FX M H) :=
  ((algebraMap ℂ ↥(FX M H)).comp iota0).toAlgebra

local instance instTowerKCX : IsScalarTower ℚbar ℂ ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem iotaF_algebraMap (a : ℚbar) :
    iotaF M H (algebraMap ℚbar ↥(FB M H) a) =
      algebraMap ℂ ↥(FX M H) (iota0 a) := by
  apply Subtype.ext
  rw [coe_iotaF]
  change ModularCurve.coeffMap iota0 (algebraMap ℚbar (LaurentSeries ℚbar) a) =
    algebraMap ℂ (LaurentSeries ℂ) (iota0 a)
  exact ModularCurve.QExpAutBaseChange.coeffMap_algebraMap' iota0 a

local instance instTowerKFX : IsScalarTower ℚbar ↥(FB M H) ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun a => (iotaF_algebraMap M H a).symm)

local instance instSMulComm : SMulCommClass ℂ ↥(FB M H) ↥(FX M H) :=
  ⟨fun k f y => by simp only [Algebra.smul_def]; ring⟩

theorem iotaF_coeffEmb (y : LaurentSeries ℚ) (hy : y ∈ ModularCurve.xHFunctionField M H) :
    (iotaF M H ⟨ModularCurve.coeffEmb ℚbar y, by
      exact ModularCurve.QExpAutBaseChange.coeffMap_mem (algebraMap ℚ ℚbar) _ hy⟩ :
        ↥(FX M H)) =
      ⟨ModularCurve.coeffEmb ℂ y, ModularCurve.coeffEmb_mem_laurentBaseChange ℂ hy⟩ := by
  apply Subtype.ext
  rw [coe_iotaF]
  change ModularCurve.coeffMap iota0 (ModularCurve.coeffMap (algebraMap ℚ ℚbar) y) =
    ModularCurve.coeffMap (algebraMap ℚ ℂ) y
  rw [ModularCurve.coeffMap_coeffMap]
  exact ModularCurve.coeffMap_congr
    (RingHom.ext_rat _ _) y

theorem mem_adjoin_range_iotaF_of_mem_coeffEmb (y : LaurentSeries ℚ)
    (hy : y ∈ ModularCurve.xHFunctionField M H) :
    (⟨ModularCurve.coeffEmb ℂ y, ModularCurve.coeffEmb_mem_laurentBaseChange ℂ hy⟩ :
        ↥(FX M H)) ∈
      IntermediateField.adjoin ℂ (Set.range (algebraMap ↥(FB M H) ↥(FX M H))) := by
  let x₀ : ↥(FB M H) :=
    ⟨ModularCurve.coeffEmb ℚbar y, by
      exact ModularCurve.QExpAutBaseChange.coeffMap_mem (algebraMap ℚ ℚbar) _ hy⟩
  have hmem : algebraMap ↥(FB M H) ↥(FX M H) x₀ ∈
      IntermediateField.adjoin ℂ (Set.range (algebraMap ↥(FB M H) ↥(FX M H))) :=
    IntermediateField.subset_adjoin ℂ _ ⟨x₀, rfl⟩
  have heq : algebraMap ↥(FB M H) ↥(FX M H) x₀ =
      (⟨ModularCurve.coeffEmb ℂ y, ModularCurve.coeffEmb_mem_laurentBaseChange ℂ hy⟩ :
        ↥(FX M H)) := by
    change iotaF M H x₀ = _
    exact iotaF_coeffEmb M H y hy
  rwa [heq] at hmem

theorem adjoin_range_iotaF :
    IntermediateField.adjoin ℂ (Set.range (algebraMap ↥(FB M H) ↥(FX M H))) = ⊤ := by
  let B : IntermediateField ℂ ↥(FX M H) :=
    IntermediateField.adjoin ℂ (Set.range (algebraMap ↥(FB M H) ↥(FX M H)))
  have hle : B.map (FX M H).val ≤ FX M H := by
    rintro y ⟨x, -, rfl⟩
    exact x.2
  have hge : FX M H ≤ B.map (FX M H).val := by
    change ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H) ≤ _
    rw [ModularCurve.laurentBaseChange]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro y ⟨y₀, hy₀, rfl⟩
    refine ⟨⟨ModularCurve.coeffEmb ℂ y₀, ?_⟩, ?_, rfl⟩
    · exact ModularCurve.coeffEmb_mem_laurentBaseChange ℂ hy₀
    · exact mem_adjoin_range_iotaF_of_mem_coeffEmb M H y₀ hy₀
  have hmap : B.map (FX M H).val = FX M H := le_antisymm hle hge
  have htop : (⊤ : IntermediateField ℂ ↥(FX M H)).map (FX M H).val = FX M H := by
    apply le_antisymm
    · rintro y ⟨x, -, rfl⟩; exact x.2
    · intro y hy
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
  apply IntermediateField.map_injective (FX M H).val
  exact hmap.trans htop.symm

theorem map_mem_regularDifferentials {ω : Ω[↥(FB M H)⁄ℚbar]}
    (hω : ω ∈ AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :
    KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) ω ∈
      AlgebraicCurve.regularDifferentials ℂ ↥(FX M H) := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  obtain ⟨x, _, htr, hfd⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
      ℚbar (CohCarrier.GammaH M H) hT
  haveI : FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set ↥(FB M H))) ↥(FB M H) := hfd
  haveI : AlgebraicCurve.IsCurveOver ℚbar ↥(FB M H) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr hfd
  haveI : AlgebraicCurve.IsCurveOver ℂ ↥(FX M H) := ModularCurve.isCurveOver_XH M H
  have hfg : ∃ x : ↥(FB M H), Transcendental ℚbar x ∧
      FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set ↥(FB M H))) ↥(FB M H) :=
    ⟨x, htr, hfd⟩
  have hfgX : ∃ x : ↥(FX M H), Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set ↥(FX M H))) ↥(FX M H) :=
    ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
      (CohCarrier.GammaH M H) hT
  have hid : (AlgHom.id ℚbar ↥(FB M H)).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  have hidX : (AlgHom.id ℂ ↥(FX M H)).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  have h := AlgebraicCurve.Differential.map_correspondence_regularDifferentials_of_constantFieldExtension
    ℚbar ↥(FB M H) hfg ↥(FB M H) hfg
    (AlgHom.id ℚbar ↥(FB M H)) (AlgHom.id ℚbar ↥(FB M H)) hid hid
    ℂ ↥(FX M H) hfgX (adjoin_range_iotaF M H)
    ↥(FX M H) hfgX (adjoin_range_iotaF M H)
    (AlgHom.id ℂ ↥(FX M H)) (AlgHom.id ℂ ↥(FX M H))
    (fun _ => rfl) (fun _ => rfl) hidX hidX
  exact h.2.2.1 ω hω

theorem map_span_regularDifferentials {eta : Ω[↥(FX M H)⁄ℂ]}
    (heta : eta ∈ AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) :
    eta ∈ Submodule.span ℂ
      ((KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H)) ''
        (AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H) : Set (Ω[↥(FB M H)⁄ℚbar]))) := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  obtain ⟨x, -, htr, hfd⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
      ℚbar (CohCarrier.GammaH M H) hT
  haveI : FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set ↥(FB M H))) ↥(FB M H) := hfd
  haveI : AlgebraicCurve.IsCurveOver ℚbar ↥(FB M H) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr hfd
  haveI : AlgebraicCurve.IsCurveOver ℂ ↥(FX M H) := ModularCurve.isCurveOver_XH M H
  have hfg : ∃ x : ↥(FB M H), Transcendental ℚbar x ∧
      FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set ↥(FB M H))) ↥(FB M H) :=
    ⟨x, htr, hfd⟩
  have hfgX : ∃ x : ↥(FX M H), Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set ↥(FX M H))) ↥(FX M H) :=
    ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
      (CohCarrier.GammaH M H) hT
  have hid : (AlgHom.id ℚbar ↥(FB M H)).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  have hidX : (AlgHom.id ℂ ↥(FX M H)).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  have h := AlgebraicCurve.Differential.map_correspondence_regularDifferentials_of_constantFieldExtension
    ℚbar ↥(FB M H) hfg ↥(FB M H) hfg
    (AlgHom.id ℚbar ↥(FB M H)) (AlgHom.id ℚbar ↥(FB M H)) hid hid
    ℂ ↥(FX M H) hfgX (adjoin_range_iotaF M H)
    ↥(FX M H) hfgX (adjoin_range_iotaF M H)
    (AlgHom.id ℂ ↥(FX M H)) (AlgHom.id ℂ ↥(FX M H))
    (fun _ => rfl) (fun _ => rfl) hidX hidX
  exact h.2.2.2 eta heta

theorem diffQExp_FX_injective :
    Function.Injective (ModularCurve.diffQExp (FX M H)) := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  have hx_mem : ModularCurve.jqModC ℂ ∈ FX M H :=
    ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange ℂ (CohCarrier.GammaH M H)
  let xj : ↥(FX M H) := ⟨ModularCurve.jqModC ℂ, by
    change ModularCurve.jqModC ℂ ∈
      ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H))
    exact hx_mem⟩
  have hxj : (xj : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl
  have htr : Transcendental ℂ xj := by
    have hinj : Function.Injective (algebraMap ↥(FX M H) (LaurentSeries ℂ)) :=
      (algebraMap ↥(FX M H) (LaurentSeries ℂ)).injective
    rw [← transcendental_algebraMap_iff hinj]
    change Transcendental ℂ (ModularCurve.jqModC ℂ)
    exact ModularCurve.transcendental_jqModC ℂ
  have hfgX : ∃ x : ↥(FX M H), Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set ↥(FX M H))) ↥(FX M H) :=
    ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
      (CohCarrier.GammaH M H) hT
  obtain ⟨y, -, hyfin⟩ := hfgX
  haveI := hyfin
  have hfd : FiniteDimensional (IntermediateField.adjoin ℂ ({xj} : Set ↥(FX M H))) ↥(FX M H) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental (K := ℂ) (F := ↥(FX M H))
      y htr
  haveI := hfd
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({xj} : Set ↥(FX M H))) ↥(FX M H) :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({xj} : Set ↥(FX M H))) ↥(FX M H) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hinj := ModularCurve.OmegaGammaHCharZeroProof.qE_injective (FX M H) xj hxj htr
  intro ω₁ ω₂ h
  apply hinj
  rw [ModularCurve.qExpansionDiffAlong_val_eq_diffQExp,
    ModularCurve.qExpansionDiffAlong_val_eq_diffQExp]
  exact h

theorem diffQExp_map_baseChange (ω : Ω[↥(FB M H)⁄ℚbar]) :
    ModularCurve.diffQExp (FX M H)
        (KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) ω) =
      ModularCurve.coeffMap iota0 (ModularCurve.diffQExp (FB M H) ω) := by
  have hspan : ω ∈ Submodule.span ↥(FB M H)
      (Set.range (KaehlerDifferential.D ℚbar ↥(FB M H))) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨y, rfl⟩
      rw [KaehlerDifferential.map_D, ModularCurve.diffQExp_D, ModularCurve.diffQExp_D]
      change ModularCurve.qEuler ℂ ((iotaF M H y : ↥(FX M H)) : LaurentSeries ℂ) =
        ModularCurve.coeffMap iota0
          (ModularCurve.qEuler ℚbar (y : LaurentSeries ℚbar))
      rw [coe_iotaF, ModularCurve.QExpansionLift.coeffMap_qEuler]
  | zero =>
      simp only [map_zero]
  | add a b _ _ ha hb =>
      simp only [map_add, ha, hb]
  | smul f a _ ha =>
      rw [LinearMap.map_smul]
      change ModularCurve.diffQExp (FX M H)
        (algebraMap ↥(FB M H) ↥(FX M H) f •
          KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) a) =
        ModularCurve.coeffMap iota0 (ModularCurve.diffQExp (FB M H) (f • a))
      rw [ModularCurve.diffQExp_smul (FB M H) f a,
        ModularCurve.diffQExp_smul (FX M H)
          (algebraMap ↥(FB M H) ↥(FX M H) f)
          (KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) a)]
      rw [map_mul, ha]
      change ((iotaF M H f : ↥(FX M H)) : LaurentSeries ℂ) *
          ModularCurve.coeffMap iota0
            (ModularCurve.diffQExp (FB M H) a) =
        ModularCurve.coeffMap iota0 (f : LaurentSeries ℚbar) *
          ModularCurve.coeffMap iota0 (ModularCurve.diffQExp (FB M H) a)
      rw [coe_iotaF]

end Main


section Spanning

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

abbrev Γ1GL (M : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 M)

abbrev ΓHGL (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CohCarrier.GammaH M H)

theorem Γ1GL_le_ΓHGL : Γ1GL M ≤ ΓHGL M H :=
  Subgroup.map_mono (CohCarrier.Gamma1_le_GammaH M H)

local instance instFiniteRelIndexΓ1ΓH : (Γ1GL M).IsFiniteRelIndex (ΓHGL M H) := by
  have h1 : (Γ1GL M).IsArithmetic := inferInstance
  have h2 : (ΓHGL M H).IsArithmetic := inferInstance
  exact (h1.is_commensurable.trans h2.is_commensurable.symm).1

/-- `Fintype.ofFinite` is not a global instance; the quotient `Γ_H ⧸ Γ₁` is finite by the
relative-index instance above.  This local instance lets the statements below mention
`Fintype.card` directly (the proof bodies also use `letI := Fintype.ofFinite` locally). -/
local instance instFintypeQuotientΓ1ΓH :
    Fintype ((ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H)) :=
  Fintype.ofFinite _

private lemma quotientFunc_add_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    {k : ℤ} (f g : CuspForm 𝒢 k) (q : ℋ ⧸ (𝒢.subgroupOf ℋ)) :
    SlashInvariantForm.quotientFunc (f + g) q =
      SlashInvariantForm.quotientFunc f q + SlashInvariantForm.quotientFunc g q := by
  induction q using Quotient.inductionOn with
  | h r => simp [SlashAction.add_slash]

private lemma quotientFunc_smul_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    [𝒢.HasDetOne] [ℋ.HasDetOne] {k : ℤ} (c : ℂ) (f : CuspForm 𝒢 k)
    (q : ℋ ⧸ (𝒢.subgroupOf ℋ)) :
    SlashInvariantForm.quotientFunc (c • f) q =
      c • SlashInvariantForm.quotientFunc f q := by
  induction q using Quotient.inductionOn with
  | h r =>
      simp only [SlashInvariantForm.quotientFunc_mk, FunLike.coe_smul]
      rw [ModularForm.smul_slash]
      congr 1
      have hdet : ((↑r : GL (Fin 2) ℝ)⁻¹).det = 1 := by
        rw [← Subgroup.coe_inv]
        exact Subgroup.HasDetOne.det_eq (inv_mem r.2)
      simp [σ, hdet]

private lemma trace_add_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    {k : ℤ} (f g : CuspForm 𝒢 k) :
    CuspForm.trace ℋ (f + g) = CuspForm.trace ℋ f + CuspForm.trace ℋ g := by
  ext τ
  simp only [CuspForm.coe_trace, FunLike.coe_add, Pi.add_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => congrFun (quotientFunc_add_cusp f g q) τ

private lemma trace_smul_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    [𝒢.HasDetOne] [ℋ.HasDetOne] {k : ℤ} (c : ℂ) (f : CuspForm 𝒢 k) :
    CuspForm.trace ℋ (c • f) = c • CuspForm.trace ℋ f := by
  ext τ
  simp only [CuspForm.coe_trace, FunLike.coe_smul, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => congrFun (quotientFunc_smul_cusp c f q) τ

private lemma quotientFunc_zero_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)}
    [𝒢.IsFiniteRelIndex ℋ] {k : ℤ} (q : ℋ ⧸ (𝒢.subgroupOf ℋ)) :
    SlashInvariantForm.quotientFunc (0 : CuspForm 𝒢 k) q = 0 := by
  induction q using Quotient.inductionOn with
  | h r => simp

private lemma trace_zero_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    {k : ℤ} : CuspForm.trace ℋ (0 : CuspForm 𝒢 k) = 0 := by
  ext τ
  rw [CuspForm.coe_trace]
  simp only [Finset.sum_apply]
  simp [quotientFunc_zero_cusp]

private lemma trace_sum_smul_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    [𝒢.HasDetOne] [ℋ.HasDetOne] {k : ℤ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (g : ι → CuspForm 𝒢 k) :
    CuspForm.trace ℋ (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i • CuspForm.trace ℋ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trace_zero_cusp]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, trace_add_cusp, trace_smul_cusp, ih]

private lemma conj_mem_Γ1GL_ΓHGL {γ : GL (Fin 2) ℝ} (hγ : γ ∈ ΓHGL M H)
    {x : GL (Fin 2) ℝ} (hx : x ∈ Γ1GL M) : γ * x * γ⁻¹ ∈ Γ1GL M := by
  obtain ⟨γ₀, hγ₀, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨x₀, hx₀, rfl⟩ := Subgroup.mem_map.mp hx
  refine Subgroup.mem_map.mpr ⟨γ₀ * x₀ * γ₀⁻¹, ?_, ?_⟩
  · exact ModularForm.Level.conj_mem_Gamma1 (CohCarrier.GammaH_le_Gamma0 H hγ₀) hx₀
  · simp [map_mul, map_inv]

private lemma isCusp_smul_mem_Γ1GL {c : OnePoint ℝ} (hc : IsCusp c (Γ1GL M))
    {γ : GL (Fin 2) ℝ} (hγ : γ ∈ ΓHGL M H) : IsCusp (γ • c) (Γ1GL M) :=
  (isCusp_iff_of_relIndex_ne_zero (Γ1GL_le_ΓHGL M H)
    (Subgroup.relIndex_ne_zero (H := Γ1GL M) (K := ΓHGL M H)) (γ • c)).mpr
    (IsCusp.smul_of_mem (IsCusp.mono (Γ1GL_le_ΓHGL M H) hc) hγ)

private noncomputable def translateCuspH {k : ℤ} (f : CuspForm (Γ1GL M) k)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ ΓHGL M H) : CuspForm (Γ1GL M) k where
  toFun := (⇑f : ℍ → ℂ) ∣[k] γ
  slash_action_eq' δ hδ := by
    have hconj : γ * δ * γ⁻¹ ∈ Γ1GL M := conj_mem_Γ1GL_ΓHGL M H hγ hδ
    have hfix : (⇑f : ℍ → ℂ) ∣[k] (γ * δ * γ⁻¹) = ⇑f := f.slash_action_eq' _ hconj
    calc (⇑f ∣[k] γ) ∣[k] δ
        = ⇑f ∣[k] (γ * δ) := (SlashAction.slash_mul k γ δ ⇑f).symm
      _ = ⇑f ∣[k] ((γ * δ * γ⁻¹) * γ) := by
            rw [show (γ * δ * γ⁻¹) * γ = γ * δ by group]
      _ = (⇑f ∣[k] (γ * δ * γ⁻¹)) ∣[k] γ := SlashAction.slash_mul k (γ * δ * γ⁻¹) γ ⇑f
      _ = ⇑f ∣[k] γ := by rw [hfix]
  holo' := f.holo'.slash k γ
  zero_at_cusps' hc := by
    rw [← OnePoint.IsZeroAt.smul_iff]
    exact f.zero_at_cusps' (isCusp_smul_mem_Γ1GL M H hc hγ)

private lemma coe_translateCuspH {k : ℤ} (f : CuspForm (Γ1GL M) k)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ ΓHGL M H) :
    (⇑(translateCuspH M H f γ hγ) : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[k] γ := rfl

private lemma coe_finset_sum_cusp {ι : Type*} (s : Finset ι)
    (F : ι → CuspForm (Γ1GL M) 2) :
    (⇑(∑ i ∈ s, F i) : ℍ → ℂ) = ∑ i ∈ s, (⇑(F i) : ℍ → ℂ) := by
  let φ : CuspForm (Γ1GL M) 2 →+ (ℍ → ℂ) :=
    { toFun := fun f => ⇑f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum φ F s

private lemma trace_restrictCuspH (w : CuspForm (ΓHGL M H) 2) :
    CuspForm.trace (ΓHGL M H)
        (ModularCurve.OmegaGammaHCharZeroProof.restrictCusp (Γ1GL_le_ΓHGL M H) w) =
      (Fintype.card ((ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H)) : ℂ) • w := by
  ext τ
  rw [CuspForm.coe_trace]
  simp only [Finset.sum_apply]
  have hq : ∀ q : (ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H),
      SlashInvariantForm.quotientFunc
          (ModularCurve.OmegaGammaHCharZeroProof.restrictCusp (Γ1GL_le_ΓHGL M H) w) q =
        ⇑w := by
    intro q
    conv_lhs => rw [← Quotient.out_eq q]
    rw [SlashInvariantForm.quotientFunc_mk]
    exact w.slash_action_eq' ((q.out : ΓHGL M H) : GL (Fin 2) ℝ)⁻¹
      (inv_mem (q.out : ΓHGL M H).2)
  trans (∑ q : (ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H), (⇑w : ℍ → ℂ) τ)
  · exact Finset.sum_congr rfl fun q _ => congrFun (hq q) τ
  · simp [Finset.sum_const, smul_eq_mul]


private lemma one_mem_strictPeriods_Γ1GL :
    (1 : ℝ) ∈ (Γ1GL M).strictPeriods := by
  exact GammaHFormBasis.one_mem_strictPeriods_Gamma1 M

private def qCoeffLM (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (k : ℤ) (m : ℕ) :
    CuspForm Γ k →ₗ[ℂ] ℂ where
  toFun f := ModularFormClass.qCoeff (⇑f : ℍ → ℂ) m
  map_add' f g := by
    simp only [FunLike.coe_add]
    exact ModularFormClass.qCoeff_add' hΓ f g m
  map_smul' c f := by
    simp only [FunLike.coe_smul, smul_eq_mul]
    exact ModularFormClass.qCoeff_const_smul' hΓ f c m

private lemma qCoeff_sum_cusp {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → CuspForm (Γ1GL M) 2) (m : ℕ) :
    ModularFormClass.qCoeff (⇑(∑ i ∈ s, c i • f i) : ℍ → ℂ) m =
      ∑ i ∈ s, c i * ModularFormClass.qCoeff (⇑(f i) : ℍ → ℂ) m := by
  let Q := qCoeffLM (Γ1GL M) (one_mem_strictPeriods_Γ1GL M) 2 m
  have h : Q (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * Q (f i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  exact h

private lemma sum_mem_range_intCast {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, f i ∈ Set.range ((↑) : ℤ → ℂ)) :
    ∑ i ∈ s, f i ∈ Set.range ((↑) : ℤ → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨z₁, hz₁⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨z₂, hz₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      exact ⟨z₁ + z₂, by rw [Int.cast_add, hz₁, hz₂]⟩

theorem exists_spanning_qCoeff_intCast :
    ∃ (n : ℕ) (T : Fin n → CuspForm (CohCarrier.GammaH M H) 2)
      (a : Fin n → ℕ → ℤ),
      (∀ i m, ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m = (a i m : ℂ)) ∧
      Submodule.span ℂ (Set.range T) = ⊤ := by
  classical
  obtain ⟨n, b, hb⟩ := CuspForm.exists_basis_gamma1_qCoeff_slash_mem_range_intCast M 2
  let T : Fin n → CuspForm (CohCarrier.GammaH M H) 2 := fun i =>
    CuspForm.trace (ΓHGL M H) (b i)
  have hTcoeff : ∀ i m,
      ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m ∈ Set.range ((↑) : ℤ → ℂ) := by
    intro i m
    let Q := (ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H)
    letI := Fintype.ofFinite Q
    let tq : Q → CuspForm (Γ1GL M) 2 := fun q =>
      translateCuspH M H (b i) ((q.out : ΓHGL M H) : GL (Fin 2) ℝ)⁻¹
        (inv_mem (q.out : ΓHGL M H).2)
    have hfun : (⇑(T i) : ℍ → ℂ) = ⇑(∑ q : Q, tq q) := by
      ext τ
      have hsumcoe : (⇑(∑ q : Q, tq q) : ℍ → ℂ) τ =
          ∑ q : Q, (⇑(tq q) : ℍ → ℂ) τ := by
        rw [coe_finset_sum_cusp, Finset.sum_apply]
      rw [hsumcoe]
      rw [CuspForm.coe_trace, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      conv_lhs => rw [← Quotient.out_eq q]
      rw [SlashInvariantForm.quotientFunc_mk]
      rfl
    have hsum : ModularFormClass.qCoeff (⇑(∑ q : Q, tq q) : ℍ → ℂ) m =
        ∑ q : Q, ModularFormClass.qCoeff (⇑(tq q) : ℍ → ℂ) m := by
      let Qmap := qCoeffLM (Γ1GL M) (one_mem_strictPeriods_Γ1GL M) 2 m
      change Qmap (∑ q : Q, tq q) = _
      rw [map_sum]
      rfl
    rw [hfun, hsum]
    refine sum_mem_range_intCast Finset.univ
      (fun q : Q => ModularFormClass.qCoeff (⇑(tq q) : ℍ → ℂ) m) ?_
    intro q _
    have htq : (⇑(tq q) : ℍ → ℂ) =
        (⇑(b i) : ℍ → ℂ) ∣[(2 : ℤ)] ((q.out : ΓHGL M H) : GL (Fin 2) ℝ)⁻¹ := rfl
    rw [htq]
    obtain ⟨γ₀, hγ₀, hγeq⟩ :=
      Subgroup.mem_map.mp (inv_mem (q.out : ΓHGL M H).2)
    rw [← hγeq]
    exact hb i γ₀ (CohCarrier.GammaH_le_Gamma0 H hγ₀) m
  have hInt : ∀ i m, ∃ z : ℤ,
      ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m = (z : ℂ) := by
    intro i m
    obtain ⟨z, hz⟩ := hTcoeff i m
    exact ⟨z, hz.symm⟩
  choose a ha using hInt
  refine ⟨n, T, a, ?_, ?_⟩
  · intro i m
    exact ha i m
  · apply eq_top_iff.mpr
    intro w _
    let w₁ : CuspForm (Γ1GL M) 2 :=
      ModularCurve.OmegaGammaHCharZeroProof.restrictCusp (Γ1GL_le_ΓHGL M H) w
    have hw₁ : w₁ = ∑ i, b.repr w₁ i • b i := (b.sum_repr w₁).symm
    let c : Fin n → ℂ := fun i => b.repr w₁ i
    have hlin : CuspForm.trace (ΓHGL M H) w₁ = ∑ i, c i • T i := by
      conv_lhs => rw [hw₁]
      simpa [T, c] using
        trace_sum_smul_cusp (𝒢 := Γ1GL M) (ℋ := ΓHGL M H)
          (Finset.univ : Finset (Fin n)) c b
    have htr := (trace_restrictCuspH M H w).symm.trans hlin
    let Q := (ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H)
    letI := Fintype.ofFinite Q
    have hcard : (Fintype.card Q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hw : w = (Fintype.card Q : ℂ)⁻¹ • ∑ i, c i • T i := by
      calc w = (Fintype.card Q : ℂ)⁻¹ • ((Fintype.card Q : ℂ) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hcard, one_smul]
        _ = (Fintype.card Q : ℂ)⁻¹ • ∑ i, c i • T i := by rw [htr]
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

end Spanning


section MainProof

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local instance instAlgKC2 : Algebra ℚbar ℂ := iota0.toAlgebra
local instance instAlgFBFX2 : Algebra ↥(FB M H) ↥(FX M H) := (iotaF M H).toAlgebra
local instance instAlgKX2 : Algebra ℚbar ↥(FX M H) :=
  ((algebraMap ℂ ↥(FX M H)).comp iota0).toAlgebra
local instance instTowerKCX2 : IsScalarTower ℚbar ℂ ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance instTowerKFX2 : IsScalarTower ℚbar ↥(FB M H) ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun a => (iotaF_algebraMap M H a).symm)
local instance instSMulComm2 : SMulCommClass ℂ ↥(FB M H) ↥(FX M H) :=
  ⟨fun k f y => by simp only [Algebra.smul_def]; ring⟩

theorem exists_eta_qExpansion :
    ∃ (n : ℕ) (T : Fin n → CuspForm (CohCarrier.GammaH M H) 2)
      (a : Fin n → ℕ → ℤ)
      (eta : Fin n → ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))),
      (∀ i m, ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m = (a i m : ℂ)) ∧
      (∀ i, ModularCurve.diffQExp (FX M H)
          (eta i : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n => (a i n : ℂ))) ∧
      Submodule.span ℂ (Set.range T) = ⊤ := by
  obtain ⟨n, T, a, ha, hspan⟩ := exists_spanning_qCoeff_intCast M H
  have hxi : ∀ i : Fin n, ∃ x j : ↥(FB M H),
      (j : LaurentSeries ℚbar) = ModularCurve.jqModC ℚbar ∧
      (x : LaurentSeries ℚbar) * ModularCurve.thetaL ℚbar (ModularCurve.jqModC ℚbar) =
        HahnSeries.ofPowerSeries ℤ ℚbar
          (PowerSeries.mk fun m => (a i m : ℚbar)) := by
    intro i
    exact ModularCurve.exists_mul_thetaL_eq_of_qCoeff_intCast M H iota0 (T i) (a i) (ha i)
  choose x j hj hx using hxi
  let ω : Fin n → Ω[↥(FB M H)⁄ℚbar] := fun i =>
    x i • KaehlerDifferential.D ℚbar ↥(FB M H) (j i)
  have hωreg : ∀ i, ω i ∈ AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H) := by
    intro i
    exact ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq
      M (CohCarrier.GammaH M H) (CohCarrier.Gamma1_le_GammaH M H) (T i) (a i) (ha i)
      (x i) (j i) (hj i) (hx i)
  have hωq : ∀ i, ModularCurve.diffQExp (FB M H) (ω i) =
      HahnSeries.ofPowerSeries ℤ ℚbar
        (PowerSeries.mk fun m => (a i m : ℚbar)) := by
    intro i
    change ModularCurve.diffQExp (FB M H)
      (x i • KaehlerDifferential.D ℚbar ↥(FB M H) (j i)) = _
    rw [ModularCurve.diffQExp_smul_D, ModularCurve.qEuler_eq_thetaL, hj i, hx i]
  let eta : Fin n → ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) := fun i =>
    ⟨KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) (ω i),
      map_mem_regularDifferentials M H (hωreg i)⟩
  have hηq : ∀ i, ModularCurve.diffQExp (FX M H)
      (eta i : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n => (a i n : ℂ)) := by
    intro i
    change ModularCurve.diffQExp (FX M H)
      (KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) (ω i)) = _
    rw [diffQExp_map_baseChange M H (ω i), hωq i,
      ModularCurve.QExpansionLift.coeffMap_ofPowerSeries_eq]
    congr 1
    ext m
    simp [PowerSeries.coeff_map]
  exact ⟨n, T, a, eta, ha, hηq, hspan⟩

end MainProof


section Construct

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

private lemma coeff_ofPowerSeries_mk (a : ℕ → ℂ) (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (fun n => a n))).coeff m =
      if 0 ≤ m then a m.toNat else 0 := by
  split_ifs with hm
  · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, Int.toNat_natCast]
  · exact ModularCurve.ofPowerSeries_coeff_of_neg _ (lt_of_not_ge hm)

private lemma qCoeff_sum_ΓH {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → CuspForm (CohCarrier.GammaH M H) 2) (m : ℕ) :
    ModularFormClass.qCoeff
        (⇑(∑ i ∈ s, c i • f i) : ℍ → ℂ) m =
      ∑ i ∈ s, c i * ModularFormClass.qCoeff (⇑(f i) : ℍ → ℂ) m := by
  let Q := qCoeffLM (ΓHGL M H) (COMMq.one_mem_strictPeriods_GammaH M H) 2 m
  have h : Q (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * Q (f i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  exact h

private lemma ofPowerSeries_qExpansion_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (T : ι → CuspForm (CohCarrier.GammaH M H) 2) (a : ι → ℕ → ℤ)
    (ha : ∀ i m, ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m = (a i m : ℂ)) :
    HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1
          (⇑(∑ i ∈ s, c i • T i) : ℍ → ℂ)) =
      ∑ i ∈ s, c i • HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.mk fun n => (a i n : ℂ)) := by
  apply HahnSeries.ext
  funext m
  rcases lt_or_ge m 0 with hm | hm
  · rw [ModularCurve.ofPowerSeries_coeff_of_neg _ hm, HahnSeries.coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [HahnSeries.coeff_smul, smul_eq_mul, ModularCurve.ofPowerSeries_coeff_of_neg _ hm,
      mul_zero]
  · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    change ModularFormClass.qCoeff
      (⇑(∑ i ∈ s, c i • T i) : ℍ → ℂ) m' = _
    rw [qCoeff_sum_ΓH M H s c T m', HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, ha i m']

theorem exists_injective_regularDifferentials :
    ∃ Φ : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ]
        ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)),
      Function.Injective Φ ∧
      (∀ f, ModularCurve.diffQExp (FX M H)
          (Φ f : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ))) := by
  classical
  obtain ⟨n, T, a, eta, ha, heta, hspan⟩ := exists_eta_qExpansion M H
  let φ : (Fin n → ℂ) →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2 :=
    Fintype.linearCombination ℂ T
  let ψ : (Fin n → ℂ) →ₗ[ℂ]
      ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) :=
    Fintype.linearCombination ℂ eta
  have hφsurj : Function.Surjective φ := by
    intro w
    have hw : w ∈ Submodule.span ℂ (Set.range T) := by
      rw [hspan]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    refine ⟨c, ?_⟩
    rw [Fintype.linearCombination_apply]
    exact hc
  have hdQψ : ∀ c : Fin n → ℂ,
      ModularCurve.diffQExp (FX M H) ((ψ c : Ω[↥(FX M H)⁄ℂ])) =
        ∑ i, c i • HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.mk fun m => (a i m : ℂ)) := by
    intro c
    have hψc : (ψ c : Ω[↥(FX M H)⁄ℂ]) =
        ∑ i, c i • (eta i : Ω[↥(FX M H)⁄ℂ]) := by
      change ((Fintype.linearCombination ℂ eta c :
        ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) :
          Ω[↥(FX M H)⁄ℂ]) = _
      rw [Fintype.linearCombination_apply]
      simp
    rw [hψc]
    let dQ := (ModularCurve.diffQExp (FX M H)).restrictScalars ℂ
    change dQ (∑ i, c i • (eta i : Ω[↥(FX M H)⁄ℂ])) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change c i • ModularCurve.diffQExp (FX M H) (eta i : Ω[↥(FX M H)⁄ℂ]) = _
    rw [heta i]
  have hrel : ∀ c : Fin n → ℂ,
      (∑ i, c i • T i) = 0 →
        ∀ m : ℕ, ∑ i, c i * (a i m : ℂ) = 0 := by
    intro c hc m
    let Q := qCoeffLM (ΓHGL M H) (COMMq.one_mem_strictPeriods_GammaH M H) 2 m
    have h0 : Q (φ c) = 0 := by
      have hφc : φ c = ∑ i, c i • T i := Fintype.linearCombination_apply ℂ T c
      rw [hφc, hc, map_zero]
    have hφc : φ c = ∑ i, c i • T i := Fintype.linearCombination_apply ℂ T c
    rw [hφc, map_sum] at h0
    have hsum : ∑ i, c i * ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m = 0 := by
      simpa [Q, qCoeffLM, map_smul, smul_eq_mul] using h0
    calc ∑ i, c i * (a i m : ℂ) = ∑ i, c i * ModularFormClass.qCoeff (⇑(T i) : ℍ → ℂ) m := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ha i m]
      _ = 0 := hsum
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply Subtype.ext
    apply diffQExp_FX_injective M H
    simp only [map_zero, Submodule.coe_zero]
    have hφc : φ c = ∑ i, c i • T i := Fintype.linearCombination_apply ℂ T c
    have hc' : (∑ i, c i • T i) = 0 := by rw [← hφc]; exact hc
    rw [hdQψ c]
    apply HahnSeries.ext
    funext m
    rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero]
    rcases lt_or_ge m 0 with hm | hm
    · apply Finset.sum_eq_zero
      intro i _
      rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_ofPowerSeries_mk,
        ite_eq_right (not_le.mpr hm), mul_zero]
    · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
      simp only [HahnSeries.coeff_smul, smul_eq_mul, coeff_ofPowerSeries_mk,
        ite_eq_left (Int.natCast_nonneg m'), Int.toNat_natCast]
      exact hrel c hc' m'
  let lift : ((Fin n → ℂ) ⧸ LinearMap.ker φ) →ₗ[ℂ]
      ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) :=
    (LinearMap.ker φ).liftQ ψ hker
  let Φ : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ]
      ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) :=
    lift.comp (φ.quotKerEquivOfSurjective hφsurj).symm.toLinearMap
  have hΦT : ∀ i, Φ (T i) = eta i := by
    intro i
    have hpi : φ (Pi.single i 1) = T i := by
      rw [Fintype.linearCombination_apply]
      simp
    change (LinearMap.ker φ).liftQ ψ hker
      ((φ.quotKerEquivOfSurjective hφsurj).symm (T i)) = eta i
    rw [← hpi, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [Fintype.linearCombination_apply]
    simp
  have hΦdiff : ∀ f : CuspForm (CohCarrier.GammaH M H) 2,
      ModularCurve.diffQExp (FX M H)
        (Φ f : Ω[↥(FX M H)⁄ℂ]) =
      HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) := by
    intro f
    obtain ⟨c, rfl⟩ := hφsurj f
    have hΦφc : Φ (φ c) = ψ c := by
      change (LinearMap.ker φ).liftQ ψ hker
        ((φ.quotKerEquivOfSurjective hφsurj).symm (φ c)) = ψ c
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [hΦφc, hdQψ c]
    have hφc : φ c = ∑ i, c i • T i := Fintype.linearCombination_apply ℂ T c
    rw [show (⇑(φ c) : ℍ → ℂ) = ⇑(∑ i, c i • T i) from by rw [Fintype.linearCombination_apply]]
    exact (ofPowerSeries_qExpansion_sum M H Finset.univ c T a ha).symm
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    have hq : HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) = 0 := by
      rw [← hΦdiff f, hf]
      simp only [map_zero, Submodule.coe_zero]
    have hqcoeff : ∀ m : ℕ, ModularFormClass.qCoeff (⇑f : ℍ → ℂ) m = 0 := by
      intro m
      have h := congrArg (fun z : LaurentSeries ℂ => z.coeff (m : ℤ)) hq
      rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at h
      exact h
    have hstrict : (1 : ℝ) ∈
        ((CohCarrier.GammaH M H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
          Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
      COMMq.one_mem_strictPeriods_GammaH M H
    refine ModularFormClass.eq_of_forall_qCoeff_eq (f := f)
      (g := (0 : CuspForm (CohCarrier.GammaH M H) 2)) hstrict fun m => ?_
    rw [hqcoeff m]
    show (0 : ℂ) = (UpperHalfPlane.qExpansion 1 (0 : ℍ → ℂ)).coeff m
    rw [UpperHalfPlane.qExpansion_zero, map_zero]
  exact ⟨Φ, hΦinj, hΦdiff⟩

end Construct


section DimBound

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local instance instAlgKC3 : Algebra ℚbar ℂ := iota0.toAlgebra
local instance instAlgFBFX3 : Algebra ↥(FB M H) ↥(FX M H) := (iotaF M H).toAlgebra
local instance instAlgKX3 : Algebra ℚbar ↥(FX M H) :=
  ((algebraMap ℂ ↥(FX M H)).comp iota0).toAlgebra
local instance instTowerKCX3 : IsScalarTower ℚbar ℂ ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance instTowerKFX3 : IsScalarTower ℚbar ↥(FB M H) ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun a => (iotaF_algebraMap M H a).symm)
local instance instSMulComm3 : SMulCommClass ℂ ↥(FB M H) ↥(FX M H) :=
  ⟨fun k f y => by simp only [Algebra.smul_def]; ring⟩

theorem finrank_cuspForm_le_regularDifferentials_bar :
    Module.finrank ℂ (CuspForm (CohCarrier.GammaH M H) 2) ≤
      Module.finrank ℚbar
        ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) := by
  classical
  haveI : FiniteDimensional ℂ (CuspForm (CohCarrier.GammaH M H) 2) :=
    CuspForm.finiteDimensional_of_isArithmetic (CohCarrier.GammaH M H) 2
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  obtain ⟨x₀, -, htr₀, hfd₀⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
      ℚbar (CohCarrier.GammaH M H) hT
  haveI : FiniteDimensional (IntermediateField.adjoin ℚbar ({x₀} : Set ↥(FB M H))) ↥(FB M H) := hfd₀
  haveI : AlgebraicCurve.IsCurveOver ℚbar ↥(FB M H) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr₀ hfd₀
  haveI : Algebra.EssFiniteType ℚbar ↥(FB M H) :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional htr₀ hfd₀
  haveI : AlgebraicCurve.HasCanonicalDivisor (K := ℚbar) (F := ↥(FB M H)) :=
    AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver
  have hfin : Module.Finite ℚbar
      ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :=
    (AlgebraicCurve.finite_and_finrank_regularDifferentials_eq_genus
      (K := ℚbar) (F := ↥(FB M H))).1
  obtain ⟨n, T, a, ha, hspan⟩ := exists_spanning_qCoeff_intCast M H
  obtain ⟨κ, σ, hσinj, hσspan, hli⟩ := exists_linearIndependent' (K := ℂ) T
  let T' : κ → CuspForm (CohCarrier.GammaH M H) 2 := T ∘ σ
  let a' : κ → ℕ → ℤ := a ∘ σ
  have ha' : ∀ i m, ModularFormClass.qCoeff (⇑(T' i) : ℍ → ℂ) m = (a' i m : ℂ) :=
    fun i m => ha (σ i) m
  have hspan' : Submodule.span ℂ (Set.range T') = ⊤ := by
    rw [show T' = T ∘ σ from rfl, hσspan, hspan]
  let bH : Module.Basis κ ℂ (CuspForm (CohCarrier.GammaH M H) 2) := Module.Basis.mk hli hspan'.ge
  haveI : Finite κ := Module.Finite.finite_basis bH
  letI : Fintype κ := Fintype.ofFinite κ
  have hxi : ∀ i : κ, ∃ x j : ↥(FB M H),
      (j : LaurentSeries ℚbar) = ModularCurve.jqModC ℚbar ∧
      (x : LaurentSeries ℚbar) * ModularCurve.thetaL ℚbar (ModularCurve.jqModC ℚbar) =
        HahnSeries.ofPowerSeries ℤ ℚbar
          (PowerSeries.mk fun m => (a' i m : ℚbar)) := by
    intro i
    exact ModularCurve.exists_mul_thetaL_eq_of_qCoeff_intCast M H iota0 (T' i) (a' i) (ha' i)
  choose x j hj hx using hxi
  let ω : κ → Ω[↥(FB M H)⁄ℚbar] := fun i =>
    x i • KaehlerDifferential.D ℚbar ↥(FB M H) (j i)
  have hωreg : ∀ i, ω i ∈ AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H) := by
    intro i
    exact ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq
      M (CohCarrier.GammaH M H) (CohCarrier.Gamma1_le_GammaH M H) (T' i) (a' i) (ha' i)
      (x i) (j i) (hj i) (hx i)
  have hωq : ∀ i, ModularCurve.diffQExp (FB M H) (ω i) =
      HahnSeries.ofPowerSeries ℤ ℚbar
        (PowerSeries.mk fun m => (a' i m : ℚbar)) := by
    intro i
    change ModularCurve.diffQExp (FB M H)
      (x i • KaehlerDifferential.D ℚbar ↥(FB M H) (j i)) = _
    rw [ModularCurve.diffQExp_smul_D, ModularCurve.qEuler_eq_thetaL, hj i, hx i]
  let ωreg : κ → ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :=
    fun i => ⟨ω i, hωreg i⟩
  let Mmap : (κ → ℚbar) →ₗ[ℚbar]
      ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :=
    Fintype.linearCombination ℚbar ωreg
  have hMker : ∀ c : κ → ℚbar, Mmap c = 0 → c = 0 := by
    intro c hc
    have hcΩ : ((Mmap c : ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H))) :
        Ω[↥(FB M H)⁄ℚbar]) = 0 := by
      rw [hc, Submodule.coe_zero]
    have hMΩ : ((Mmap c : ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H))) :
        Ω[↥(FB M H)⁄ℚbar]) = ∑ i, c i • ω i := by
      simp [Mmap, ωreg, Fintype.linearCombination_apply]
    let dQ := (ModularCurve.diffQExp (FB M H)).restrictScalars ℚbar
    have hd : dQ (∑ i, c i • ω i) = 0 := by
      rw [← hMΩ, hcΩ]
      exact map_zero dQ
    have hsumval : dQ (∑ i, c i • ω i) =
        ∑ i, c i • HahnSeries.ofPowerSeries ℤ ℚbar
          (PowerSeries.mk fun m => (a' i m : ℚbar)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change c i • ModularCurve.diffQExp (FB M H) (ω i) = _
      rw [hωq i]
    have hrel : ∀ m : ℕ, ∑ i, c i * (a' i m : ℚbar) = 0 := by
      intro m
      have h := congrArg (fun z : LaurentSeries ℚbar => z.coeff (m : ℤ)) hd
      rw [hsumval] at h
      rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h
      have hcoef : ∀ i, (HahnSeries.ofPowerSeries ℤ ℚbar
          (PowerSeries.mk fun n => (a' i n : ℚbar))).coeff (m : ℤ) = (a' i m : ℚbar) := by
        intro i
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, hcoef] at h
      exact h
    let cC : κ → ℂ := fun i => iota0 (c i)
    let f : CuspForm (CohCarrier.GammaH M H) 2 := ∑ i, cC i • T' i
    have hfcoeff : ∀ m : ℕ, ModularFormClass.qCoeff (⇑f : ℍ → ℂ) m = 0 := by
      intro m
      change ModularFormClass.qCoeff
        (⇑(∑ i, cC i • T' i) : ℍ → ℂ) m = 0
      rw [qCoeff_sum_ΓH M H Finset.univ cC T' m]
      have hsum : ∑ i, cC i * ModularFormClass.qCoeff (⇑(T' i) : ℍ → ℂ) m =
          ∑ i, cC i * (a' i m : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ha' i m]
      rw [hsum]
      have hrelC : ∑ i, iota0 (c i) * (a' i m : ℂ) = 0 := by
        have h0 := congrArg iota0 (hrel m)
        simpa using h0
      exact hrelC
    have hfzero : f = 0 := by
      refine ModularFormClass.eq_of_forall_qCoeff_eq
        (COMMq.one_mem_strictPeriods_GammaH M H) (f := f)
        (g := (0 : CuspForm (CohCarrier.GammaH M H) 2)) fun m => ?_
      rw [hfcoeff m]
      show (0 : ℂ) = (UpperHalfPlane.qExpansion 1 (0 : ℍ → ℂ)).coeff m
      rw [UpperHalfPlane.qExpansion_zero, map_zero]
    have hsumzero : ∑ i, cC i • T' i = 0 := by
      change f = 0 at hfzero
      exact hfzero
    have hcC : ∀ i, cC i = 0 := fun i =>
      Fintype.linearIndependent_iff.mp hli cC hsumzero i
    funext i
    exact iota0.injective ((hcC i).trans (map_zero iota0).symm)
  have hMinj : Function.Injective Mmap := by
    intro c d hcd
    have hsub : c - d = 0 := by
      apply hMker
      rw [map_sub, hcd, sub_self]
    exact sub_eq_zero.mp hsub
  haveI := hfin
  have hdim : Module.finrank ℚbar (κ → ℚbar) ≤
      Module.finrank ℚbar
        ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :=
    LinearMap.finrank_le_finrank_of_injective hMinj
  rw [Module.finrank_eq_card_basis bH]
  rw [show Fintype.card κ = Module.finrank ℚbar (κ → ℚbar) from
    (Module.finrank_fintype_fun_eq_card ℚbar).symm]
  exact hdim

end DimBound


section InverseData

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The coefficient-change ring hom from the `ℚ̄`-function field to `LaurentSeries ℂ`. -/
private noncomputable def phi (ι : ℚbar →+* ℂ) : ↥(FB M H) →+* LaurentSeries ℂ :=
  (ModularCurve.coeffMap ι).comp (FB M H).toSubfield.subtype

private lemma phi_apply (ι : ℚbar →+* ℂ) (x : ↥(FB M H)) :
    phi M H ι x = ModularCurve.coeffMap ι (x : LaurentSeries ℚbar) := rfl

private lemma phi_algebraMap (ι : ℚbar →+* ℂ) (c : ℚbar) :
    phi M H ι (algebraMap ℚbar ↥(FB M H) c) =
      algebraMap ℂ (LaurentSeries ℂ) (ι c) := by
  rw [phi_apply]
  exact ModularCurve.QExpAutBaseChange.coeffMap_algebraMap' ι c

private lemma isIntegral_phi (ι : ℚbar →+* ℂ) (a : ↥(FB M H)) {y : ↥(FB M H)}
    (hy : IsIntegral (Algebra.adjoin ℚbar ({a} : Set ↥(FB M H))) y) :
    IsIntegral (Algebra.adjoin ℂ ({phi M H ι a} : Set (LaurentSeries ℂ))) (phi M H ι y) := by
  have hmem : ∀ r : ↥(FB M H),
      r ∈ Algebra.adjoin ℚbar ({a} : Set ↥(FB M H)) →
      phi M H ι r ∈ Algebra.adjoin ℂ ({phi M H ι a} : Set (LaurentSeries ℂ)) := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
        rw [Set.mem_singleton_iff] at hr
        subst hr
        exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap c =>
        rw [phi_algebraMap]
        exact Subalgebra.algebraMap_mem _ _
    | add r s _ _ hr hs => rw [map_add]; exact add_mem hr hs
    | mul r s _ _ hr hs => rw [map_mul]; exact mul_mem hr hs
  let ψ : Algebra.adjoin ℚbar ({a} : Set ↥(FB M H)) →+*
      Algebra.adjoin ℂ ({phi M H ι a} : Set (LaurentSeries ℂ)) :=
    ((phi M H ι).comp
        (Algebra.adjoin ℚbar ({a} : Set ↥(FB M H))).val.toRingHom).codRestrict
      (Algebra.adjoin ℂ ({phi M H ι a} : Set (LaurentSeries ℂ))) (fun r => hmem r r.2)
  refine IsIntegral.map_of_comp_eq ψ (phi M H ι) ?_ hy
  ext r
  rfl

private lemma mem_FB_jqModC :
    ModularCurve.jqModC ℚbar ∈ FB M H :=
  ModularCurve.intFormRatiosC_subset ℚbar (CohCarrier.GammaH M H)
    (ModularCurve.jqModC_mem_intFormRatiosC ℚbar (CohCarrier.GammaH M H))

theorem exists_cuspForm_of_mem_regularDifferentials_bar
    (ω : Ω[↥(FB M H)⁄ℚbar])
    (hω : ω ∈ AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :
    ∃ f : CuspForm (CohCarrier.GammaH M H) 2,
      ModularCurve.coeffMap iota0 (ModularCurve.diffQExp (FB M H) ω) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) := by
  classical
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  obtain ⟨x₀, -, htr₀, hfd₀⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
      ℚbar (CohCarrier.GammaH M H) hT
  haveI : FiniteDimensional (IntermediateField.adjoin ℚbar ({x₀} : Set ↥(FB M H))) ↥(FB M H) := hfd₀
  haveI : AlgebraicCurve.IsCurveOver ℚbar ↥(FB M H) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr₀ hfd₀
  let jbar : ↥(FB M H) := ⟨ModularCurve.jqModC ℚbar, mem_FB_jqModC M H⟩
  have hjbar : (jbar : LaurentSeries ℚbar) = ModularCurve.jqModC ℚbar := rfl
  have htr : Transcendental ℚbar jbar := by
    have hinj : Function.Injective (algebraMap ↥(FB M H) (LaurentSeries ℚbar)) :=
      (algebraMap ↥(FB M H) (LaurentSeries ℚbar)).injective
    rw [← transcendental_algebraMap_iff hinj]
    change Transcendental ℚbar (ModularCurve.jqModC ℚbar)
    exact ModularCurve.transcendental_jqModC ℚbar
  have hfdj : FiniteDimensional (IntermediateField.adjoin ℚbar ({jbar} : Set ↥(FB M H))) ↥(FB M H) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental (K := ℚbar) (F := ↥(FB M H))
      x₀ htr
  haveI := hfdj
  haveI : Algebra.IsAlgebraic
      ↥(IntermediateField.adjoin ℚbar ({jbar} : Set ↥(FB M H))) ↥(FB M H) :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable
      ↥(IntermediateField.adjoin ℚbar ({jbar} : Set ↥(FB M H))) ↥(FB M H) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hD : KaehlerDifferential.D ℚbar ↥(FB M H) jbar ≠ 0 :=
    KaehlerDifferential.D_ne_zero_of_transcendental ℚbar jbar htr
  have hrank : Module.finrank ↥(FB M H) Ω[↥(FB M H)⁄ℚbar] = 1 :=
    AlgebraicCurve.IsCurveOver.finrank_kaehler
  obtain ⟨x, hx⟩ := (finrank_eq_one_iff_of_nonzero'
    (KaehlerDifferential.D ℚbar ↥(FB M H) jbar) hD).mp hrank ω
  have hxreg : x • KaehlerDifferential.D ℚbar ↥(FB M H) jbar ∈
      AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H) := by
    rw [hx]
    exact hω
  obtain ⟨h₁, h₂⟩ :=
    ModularCurve.isIntegral_and_isIntegral_of_smul_D_mem_regularDifferentials_qExpFunctionFieldC
      M (CohCarrier.GammaH M H) (CohCarrier.Gamma1_le_GammaH M H)
      (CohCarrier.GammaH_le_Gamma0 H) jbar hjbar x hxreg
  let n : ℕ := Module.finrank
    ↥(IntermediateField.adjoin ℚbar ({jbar} : Set ↥(FB M H))) ↥(FB M H)
  have h₁' := isIntegral_phi M H iota0 jbar h₁
  have h₂' := isIntegral_phi M H iota0 jbar⁻¹ h₂
  have hphi_sub : ∀ c : ℚbar, phi M H iota0 (algebraMap ℚbar ↥(FB M H) c) =
      algebraMap ℂ (LaurentSeries ℂ) (iota0 c) := fun c => phi_algebraMap M H iota0 c
  have hphi_j : phi M H iota0 jbar = ModularCurve.jqModC ℂ := by
    rw [phi_apply]
    change ModularCurve.coeffMap iota0 (ModularCurve.jqModC ℚbar) = _
    exact ModularCurve.coeffMap_jqModC iota0
  have hphi_inv : phi M H iota0 jbar⁻¹ = (ModularCurve.jqModC ℂ)⁻¹ := by
    rw [map_inv₀, hphi_j]
  have hphi_1728 : phi M H iota0 (algebraMap ℚbar ↥(FB M H) 1728) =
      algebraMap ℂ (LaurentSeries ℂ) 1728 := by
    rw [hphi_sub, map_ofNat]
  rw [hphi_j] at h₁'
  rw [hphi_inv] at h₂'
  simp only [map_mul, map_pow, map_sub, hphi_j, map_ofNat] at h₁' h₂'
  have h₁'' : IsIntegral (Algebra.adjoin ℂ ({ModularCurve.jqModC ℂ} : Set (LaurentSeries ℂ)))
      ((phi M H iota0 x) ^ 6 * ModularCurve.jqModC ℂ ^ (4 * 1) *
        (ModularCurve.jqModC ℂ - algebraMap ℂ (LaurentSeries ℂ) 1728) ^ (3 * 1)) := by
    simpa only [mul_one, map_ofNat] using h₁'
  have h₂'' : IsIntegral (Algebra.adjoin ℂ ({(ModularCurve.jqModC ℂ)⁻¹} : Set (LaurentSeries ℂ)))
      ((phi M H iota0 x) ^ (2 * n) * ModularCurve.jqModC ℂ ^ (1 * n + 1) *
        (ModularCurve.jqModC ℂ - algebraMap ℂ (LaurentSeries ℂ) 1728) ^ (1 * n)) := by
    simpa only [one_mul, map_ofNat] using h₂'
  have hXmem : phi M H iota0 x ∈
      ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) := by
    rw [phi_apply]
    have hmem : ModularCurve.coeffMap iota0 (x : LaurentSeries ℚbar) ∈
        ModularCurve.qExpFunctionFieldC ℂ (CohCarrier.GammaH M H) :=
      ModularCurve.QExpAutBaseChange.coeffMap_mem iota0 (CohCarrier.GammaH M H) x.2
    rw [ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq ℂ (CohCarrier.GammaH M H)]
    exact hmem
  obtain ⟨f, hf⟩ :=
    ModularCurve.exists_cuspForm_qExpansion_eq_mul_thetaL_pow_of_isIntegral_qExpFunctionFieldC
      (CohCarrier.GammaH M H) hT 1 le_rfl (phi M H iota0 x) hXmem n h₁'' h₂''
  refine ⟨f, ?_⟩
  have hΘ : ModularCurve.diffQExp (FB M H) ω =
      (x : LaurentSeries ℚbar) *
        ModularCurve.qEuler ℚbar (jbar : LaurentSeries ℚbar) := by
    rw [← hx]
    exact ModularCurve.diffQExp_smul_D _ _ _
  show ModularCurve.coeffMap iota0 (ModularCurve.diffQExp (FB M H) ω) =
    HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ))
  rw [hΘ, map_mul, ModularCurve.QExpansionLift.coeffMap_qEuler,
    ModularCurve.qEuler_eq_thetaL]
  have hcjq : ModularCurve.coeffMap iota0 (jbar : LaurentSeries ℚbar) =
      ModularCurve.jqModC ℂ := by
    change ModularCurve.coeffMap iota0 (ModularCurve.jqModC ℚbar) = _
    exact ModularCurve.coeffMap_jqModC iota0
  rw [hcjq]
  change phi M H iota0 x * ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) =
    HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ))
  rw [pow_one] at hf
  exact hf.symm

end InverseData


section QExpLinear

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

private lemma qExpansion_sum_smul {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → CuspForm Γ k) :
    UpperHalfPlane.qExpansion 1 (⇑(∑ i ∈ s, c i • f i) : ℍ → ℂ) =
      ∑ i ∈ s, c i • UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      show UpperHalfPlane.qExpansion 1 (0 : ℍ → ℂ) = 0
      rw [UpperHalfPlane.qExpansion_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change UpperHalfPlane.qExpansion 1
        ((⇑(c a • f a) : ℍ → ℂ) + (⇑(∑ i ∈ s, c i • f i) : ℍ → ℂ)) = _
      rw [ModularForm.qExpansion_add one_pos hΓ (c a • f a) (∑ i ∈ s, c i • f i)]
      change UpperHalfPlane.qExpansion 1 (c a • (⇑(f a) : ℍ → ℂ)) +
          UpperHalfPlane.qExpansion 1 (⇑(∑ i ∈ s, c i • f i) : ℍ → ℂ) =
        c a • UpperHalfPlane.qExpansion 1 (⇑(f a) : ℍ → ℂ) +
          ∑ i ∈ s, c i • UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ)
      rw [ModularForm.qExpansion_smul one_pos hΓ (c a) (f a)]
      rw [ih]

private lemma coe_sum_smul_submodule {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {p : Submodule R M} {ι : Type*} (s : Finset ι) (c : ι → R) (v : ι → p) :
    ((∑ i ∈ s, c i • v i : p) : M) = ∑ i ∈ s, c i • (v i : M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Submodule.coe_smul, ih]

end QExpLinear

section FinalProof

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local instance instAlgKC5 : Algebra ℚbar ℂ := iota0.toAlgebra
local instance instAlgFBFX5 : Algebra ↥(FB M H) ↥(FX M H) := (iotaF M H).toAlgebra
local instance instAlgKX5 : Algebra ℚbar ↥(FX M H) :=
  ((algebraMap ℂ ↥(FX M H)).comp iota0).toAlgebra
local instance instTowerKCX5 : IsScalarTower ℚbar ℂ ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance instTowerKFX5 : IsScalarTower ℚbar ↥(FB M H) ↥(FX M H) :=
  IsScalarTower.of_algebraMap_eq (fun a => (iotaF_algebraMap M H a).symm)
local instance instSMulComm5 : SMulCommClass ℂ ↥(FB M H) ↥(FX M H) :=
  ⟨fun k f y => by simp only [Algebra.smul_def]; ring⟩

theorem exists_linearEquiv_cuspForm_firstKind :
    ∃ e : CuspForm (CohCarrier.GammaH M H) 2 ≃ₗ[ℂ]
        AlgebraicCurve.FirstKind (ModularCurve.XH M H),
      ∀ f, ModularCurve.diffQExp (FX M H)
        (e f : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) := by
  classical
  obtain ⟨Φ, hΦinj, hΦdiff⟩ := exists_injective_regularDifferentials M H
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  obtain ⟨x₀, -, htr₀, hfd₀⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
      ℚbar (CohCarrier.GammaH M H) hT
  haveI : FiniteDimensional (IntermediateField.adjoin ℚbar ({x₀} : Set ↥(FB M H))) ↥(FB M H) := hfd₀
  haveI : AlgebraicCurve.IsCurveOver ℚbar ↥(FB M H) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr₀ hfd₀
  haveI : Algebra.EssFiniteType ℚbar ↥(FB M H) :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional htr₀ hfd₀
  haveI : AlgebraicCurve.HasCanonicalDivisor (K := ℚbar) (F := ↥(FB M H)) :=
    AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver
  have hfinBar : Module.Finite ℚbar
      ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :=
    (AlgebraicCurve.finite_and_finrank_regularDifferentials_eq_genus
      (K := ℚbar) (F := ↥(FB M H))).1
  letI : Module.Finite ℚbar
      ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) := hfinBar
  let r : ℕ := Module.finrank ℚbar
    ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H))
  let Bbar : Module.Basis (Fin r) ℚbar
      ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) :=
    Module.finBasis ℚbar ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H))
  let ωbar : Fin r → Ω[↥(FB M H)⁄ℚbar] := fun i =>
    (Bbar i : Ω[↥(FB M H)⁄ℚbar])
  have hωbar : ∀ i, ωbar i ∈
      AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H) := fun i => (Bbar i).2
  have hfex : ∀ i : Fin r, ∃ f : CuspForm (CohCarrier.GammaH M H) 2,
      ModularCurve.coeffMap iota0 (ModularCurve.diffQExp (FB M H) (ωbar i)) =
        HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) :=
    fun i => exists_cuspForm_of_mem_regularDifferentials_bar M H (ωbar i) (hωbar i)
  choose f hf using hfex
  let etaBasis : Fin r → ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) := fun i =>
    ⟨KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) (ωbar i),
      map_mem_regularDifferentials M H (hωbar i)⟩
  let etaΩ : Fin r → Ω[↥(FX M H)⁄ℂ] := fun i =>
    (etaBasis i : Ω[↥(FX M H)⁄ℂ])
  have hκ_coeff : ∀ (a : ℚbar) (v : Ω[↥(FB M H)⁄ℚbar]),
      KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) (a • v) =
        (iota0 a) • KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) v := by
    intro a v
    rw [show a • v = (algebraMap ℚbar ↥(FB M H) a) • v from rfl, LinearMap.map_smul]
    change (algebraMap ↥(FB M H) ↥(FX M H) (algebraMap ℚbar ↥(FB M H) a)) •
        KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) v =
      (algebraMap ℂ ↥(FX M H) (iota0 a)) •
        KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) v
    congr 1
    rw [← IsScalarTower.algebraMap_apply ℚbar ↥(FB M H) ↥(FX M H)]
    rfl
  have hspanΩ : Submodule.span ℂ (Set.range etaΩ) =
      AlgebraicCurve.regularDifferentials ℂ ↥(FX M H) := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (etaBasis i).2)
    · intro eta hη
      have hmem := map_span_regularDifferentials M H hη
      have hS : ((KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H)) ''
          (AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H) : Set (Ω[↥(FB M H)⁄ℚbar]))) ⊆
          Submodule.span ℂ (Set.range etaΩ) := by
        rintro _ ⟨ω, hω, rfl⟩
        let ωreg : ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) := ⟨ω, hω⟩
        have hrepr : ωreg = ∑ i, Bbar.repr ωreg i • Bbar i := (Bbar.sum_repr ωreg).symm
        have hωeq : ω = ∑ i, Bbar.repr ωreg i • (Bbar i : Ω[↥(FB M H)⁄ℚbar]) := by
          calc ω = ((ωreg : ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H))) :
                Ω[↥(FB M H)⁄ℚbar]) := rfl
            _ = ((∑ i, Bbar.repr ωreg i • Bbar i :
                  ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H))) :
                  Ω[↥(FB M H)⁄ℚbar]) := by
                exact congrArg (fun z : ↥(AlgebraicCurve.regularDifferentials ℚbar ↥(FB M H)) =>
                  (z : Ω[↥(FB M H)⁄ℚbar])) hrepr
            _ = ∑ i, Bbar.repr ωreg i • (Bbar i : Ω[↥(FB M H)⁄ℚbar]) :=
                coe_sum_smul_submodule Finset.univ (fun i => Bbar.repr ωreg i) Bbar
        rw [hωeq, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [hκ_coeff]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact (Submodule.span_le.mpr hS) hmem
  have hspan : Submodule.span ℂ (Set.range etaBasis) = ⊤ := by
    apply eq_top_iff.mpr
    intro eta _
    have hmem : (eta : Ω[↥(FX M H)⁄ℂ]) ∈ Submodule.span ℂ (Set.range etaΩ) := by
      rw [hspanΩ]
      exact eta.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    apply Subtype.ext
    have hcoe : ((∑ i, c i • etaBasis i : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) :
        Ω[↥(FX M H)⁄ℂ]) = ∑ i, c i • etaΩ i := by
      exact coe_sum_smul_submodule Finset.univ c etaBasis
    rw [hcoe]
    exact hc
  let φ : (Fin r → ℂ) →ₗ[ℂ]
      ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) :=
    Fintype.linearCombination ℂ etaBasis
  let ψ : (Fin r → ℂ) →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2 :=
    Fintype.linearCombination ℂ f
  have hφsurj : Function.Surjective φ := by
    intro eta
    have hmem : eta ∈ Submodule.span ℂ (Set.range etaBasis) := by
      rw [hspan]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    rw [Fintype.linearCombination_apply]
    exact hc
  have hηdiff : ∀ i, ModularCurve.diffQExp (FX M H) (etaΩ i) =
      HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ)) := by
    intro i
    change ModularCurve.diffQExp (FX M H)
      (KaehlerDifferential.map ℚbar ℂ ↥(FB M H) ↥(FX M H) (ωbar i)) = _
    rw [diffQExp_map_baseChange M H (ωbar i)]
    exact hf i
  have hkerψ : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hφc : φ c = ∑ i, c i • etaBasis i := Fintype.linearCombination_apply ℂ etaBasis c
    have hcΩ : ((∑ i, c i • etaBasis i :
        ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) : Ω[↥(FX M H)⁄ℂ]) = 0 := by
      rw [← hφc, hc, Submodule.coe_zero]
    have hsum_coe : ((∑ i, c i • etaBasis i :
        ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) : Ω[↥(FX M H)⁄ℂ]) =
        ∑ i, c i • etaΩ i := by
      exact coe_sum_smul_submodule Finset.univ c etaBasis
    have hdQzero : (ModularCurve.diffQExp (FX M H)).restrictScalars ℂ
        (∑ i, c i • etaΩ i) = 0 := by
      rw [← hsum_coe, hcΩ, map_zero]
    have hL : (ModularCurve.diffQExp (FX M H)).restrictScalars ℂ
        (∑ i, c i • etaΩ i) =
        ∑ i, c i • HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ)) := by
      let dQ := (ModularCurve.diffQExp (FX M H)).restrictScalars ℂ
      change dQ (∑ i, c i • etaΩ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change c i • ModularCurve.diffQExp (FX M H) (etaΩ i) = _
      rw [hηdiff i]
    have hψc : ψ c = ∑ i, c i • f i := by
      change Fintype.linearCombination ℂ f c = _
      rw [Fintype.linearCombination_apply]
    have hR : HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑(ψ c) : ℍ → ℂ)) =
        ∑ i, c i • HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ)) := by
      rw [hψc]
      rw [qExpansion_sum_smul (Γ := ΓHGL M H)
        (COMMq.one_mem_strictPeriods_GammaH M H) Finset.univ c f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.smul_def]
    have h0 : HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑(ψ c) : ℍ → ℂ)) = 0 := by
      rw [hR, ← hL, hdQzero]
    have hqexp0 : UpperHalfPlane.qExpansion 1 (⇑(ψ c) : ℍ → ℂ) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      simpa using h0
    have hqcoeff : ∀ m : ℕ,
        ModularFormClass.qCoeff (⇑(ψ c) : ℍ → ℂ) m = 0 := by
      intro m
      have h := congrArg (fun z : PowerSeries ℂ => PowerSeries.coeff m z) hqexp0
      simpa [ModularFormClass.qCoeff] using h
    refine ModularFormClass.eq_of_forall_qCoeff_eq
      (COMMq.one_mem_strictPeriods_GammaH M H) (f := ψ c)
      (g := (0 : CuspForm (CohCarrier.GammaH M H) 2)) fun m => ?_
    rw [hqcoeff m]
    show (0 : ℂ) = (UpperHalfPlane.qExpansion 1 (0 : ℍ → ℂ)).coeff m
    rw [UpperHalfPlane.qExpansion_zero, map_zero]
  let lift : ((Fin r → ℂ) ⧸ LinearMap.ker φ) →ₗ[ℂ]
      CuspForm (CohCarrier.GammaH M H) 2 :=
    (LinearMap.ker φ).liftQ ψ hkerψ
  let Ψ : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) →ₗ[ℂ]
      CuspForm (CohCarrier.GammaH M H) 2 :=
    lift.comp (φ.quotKerEquivOfSurjective hφsurj).symm.toLinearMap
  have hΨeta : ∀ i, Ψ (etaBasis i) = f i := by
    intro i
    have hpi : φ (Pi.single i 1) = etaBasis i := by
      rw [Fintype.linearCombination_apply]
      simp
    change (LinearMap.ker φ).liftQ ψ hkerψ
      ((φ.quotKerEquivOfSurjective hφsurj).symm (etaBasis i)) = f i
    rw [← hpi, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [Fintype.linearCombination_apply]
    simp
  have hΨdiff : ∀ eta : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)),
      ModularCurve.diffQExp (FX M H) (eta : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑(Ψ eta) : ℍ → ℂ)) := by
    intro eta
    obtain ⟨c, rfl⟩ := hφsurj eta
    have hΨφc : Ψ (φ c) = ψ c := by
      change (LinearMap.ker φ).liftQ ψ hkerψ
        ((φ.quotKerEquivOfSurjective hφsurj).symm (φ c)) = ψ c
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [hΨφc]
    have hφc : φ c = ∑ i, c i • etaBasis i := Fintype.linearCombination_apply ℂ etaBasis c
    have hηsum : ((φ c : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) :
        Ω[↥(FX M H)⁄ℂ]) = ∑ i, c i • etaΩ i := by
      rw [hφc]
      exact coe_sum_smul_submodule Finset.univ c etaBasis
    let dQ := (ModularCurve.diffQExp (FX M H)).restrictScalars ℂ
    have hL : dQ ((φ c : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) :
        Ω[↥(FX M H)⁄ℂ]) =
        ∑ i, c i • HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ)) := by
      rw [hηsum]
      change dQ (∑ i, c i • etaΩ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change c i • ModularCurve.diffQExp (FX M H) (etaΩ i) = _
      rw [hηdiff i]
    have hψc : ψ c = ∑ i, c i • f i := by
      change Fintype.linearCombination ℂ f c = _
      rw [Fintype.linearCombination_apply]
    have hR : HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑(ψ c) : ℍ → ℂ)) =
        ∑ i, c i • HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑(f i) : ℍ → ℂ)) := by
      rw [hψc]
      rw [qExpansion_sum_smul (Γ := ΓHGL M H)
        (COMMq.one_mem_strictPeriods_GammaH M H) Finset.univ c f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.smul_def]
    change ModularCurve.diffQExp (FX M H) ((φ c : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) :
      Ω[↥(FX M H)⁄ℂ]) = _
    change dQ ((φ c : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H))) :
      Ω[↥(FX M H)⁄ℂ]) = _
    rw [hL, ← hR]
  have hleft : ∀ f₀ : CuspForm (CohCarrier.GammaH M H) 2, Ψ (Φ f₀) = f₀ := by
    intro f₀
    have hq1 : ModularCurve.diffQExp (FX M H) (Φ f₀ : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f₀ : ℍ → ℂ)) :=
      hΦdiff f₀
    have hq2 : ModularCurve.diffQExp (FX M H) (Φ f₀ : Ω[↥(FX M H)⁄ℂ]) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑(Ψ (Φ f₀)) : ℍ → ℂ)) :=
      hΨdiff (Φ f₀)
    have hq : UpperHalfPlane.qExpansion 1 (⇑f₀ : ℍ → ℂ) =
        UpperHalfPlane.qExpansion 1 (⇑(Ψ (Φ f₀)) : ℍ → ℂ) := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      exact hq1.symm.trans hq2
    refine (ModularFormClass.eq_of_forall_qCoeff_eq
      (COMMq.one_mem_strictPeriods_GammaH M H) (f := f₀) (g := Ψ (Φ f₀)) fun m => ?_).symm
    have h := congrArg (fun z : PowerSeries ℂ => PowerSeries.coeff m z) hq
    simpa [ModularFormClass.qCoeff] using h
  have hright : ∀ eta : ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)),
      Φ (Ψ eta) = eta := by
    intro eta
    have h : ModularCurve.diffQExp (FX M H) (Φ (Ψ eta) : Ω[↥(FX M H)⁄ℂ]) =
        ModularCurve.diffQExp (FX M H) (eta : Ω[↥(FX M H)⁄ℂ]) := by
      rw [hΦdiff (Ψ eta)]
      exact (hΨdiff eta).symm
    exact Subtype.ext (diffQExp_FX_injective M H h)
  have hsurj : Function.Surjective Φ := fun eta => ⟨Ψ eta, hright eta⟩
  let e : CuspForm (CohCarrier.GammaH M H) 2 ≃ₗ[ℂ]
      ↥(AlgebraicCurve.regularDifferentials ℂ ↥(FX M H)) :=
    LinearEquiv.ofBijective Φ ⟨hΦinj, hsurj⟩
  have he_coe : ∀ f₀, (e f₀ : Ω[↥(FX M H)⁄ℂ]) = (Φ f₀ : Ω[↥(FX M H)⁄ℂ]) := by
    intro f₀
    rfl
  refine ⟨e, ?_⟩
  intro f₀
  rw [he_coe f₀]
  exact hΦdiff f₀

end FinalProof


/-- The differential dictionary `CuspForm (Γ_H(M)) 2 ≃ₗ[ℂ] FirstKind (X_H(M))`. -/
noncomputable def cuspFormFirstKindEquiv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    CuspForm (CohCarrier.GammaH M H) 2 ≃ₗ[ℂ]
      AlgebraicCurve.FirstKind (ModularCurve.XH M H) :=
  Classical.choose (exists_linearEquiv_cuspForm_firstKind M H)

/-- The `j`-invariant as an element of `X_H(M)`'s function field. -/
noncomputable def jX (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : ↥(FX M H) :=
  ⟨ModularCurve.jqModC ℂ,
    ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange ℂ (CohCarrier.GammaH M H)⟩

/-- Its `q`-expansion dictionary. -/
theorem cuspFormFirstKindEquiv_diffQExp (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : CuspForm (CohCarrier.GammaH M H) 2) :
    ModularCurve.diffQExp (FX M H)
        (cuspFormFirstKindEquiv M H f : Ω[↥(FX M H)⁄ℂ]) =
      HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) :=
  Classical.choose_spec (exists_linearEquiv_cuspForm_firstKind M H) f

/-- The `t = j` description of the dictionary: `Φ f = (f / θ(j)) • Dj`, with the numerator
normalized by its `q`-expansion `f / θ(j)`. -/
theorem cuspFormFirstKindEquiv_eq_smul_D_j (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : CuspForm (CohCarrier.GammaH M H) 2) :
    ∃ x : ↥(FX M H),
      (cuspFormFirstKindEquiv M H f : Ω[↥(FX M H)⁄ℂ]) =
          x • KaehlerDifferential.D ℂ ↥(FX M H) (jX M H) ∧
      (x : LaurentSeries ℂ) * ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) =
        HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ)) := by
  classical
  haveI : AlgebraicCurve.IsCurveOver ℂ ↥(FX M H) := ModularCurve.isCurveOver_XH M H
  have hjX : (jX M H : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  have htr : Transcendental ℂ (jX M H) := by
    have hinj : Function.Injective (algebraMap ↥(FX M H) (LaurentSeries ℂ)) :=
      (algebraMap ↥(FX M H) (LaurentSeries ℂ)).injective
    rw [← transcendental_algebraMap_iff hinj]
    change Transcendental ℂ (ModularCurve.jqModC ℂ)
    exact ModularCurve.transcendental_jqModC ℂ
  have hfgX : ∃ y : ↥(FX M H), Transcendental ℂ y ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({y} : Set ↥(FX M H))) ↥(FX M H) :=
    ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
      (CohCarrier.GammaH M H) hT
  obtain ⟨y, -, hyfin⟩ := hfgX
  haveI := hyfin
  have hfdj : FiniteDimensional (IntermediateField.adjoin ℂ ({jX M H} : Set ↥(FX M H))) ↥(FX M H) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental (K := ℂ) (F := ↥(FX M H))
      y htr
  haveI := hfdj
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({jX M H} : Set ↥(FX M H))) ↥(FX M H) :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({jX M H} : Set ↥(FX M H))) ↥(FX M H) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hD : KaehlerDifferential.D ℂ ↥(FX M H) (jX M H) ≠ 0 :=
    KaehlerDifferential.D_ne_zero_of_transcendental ℂ (jX M H) htr
  have hrank : Module.finrank ↥(FX M H) Ω[↥(FX M H)⁄ℂ] = 1 :=
    AlgebraicCurve.IsCurveOver.finrank_kaehler
  obtain ⟨x, hx⟩ := (finrank_eq_one_iff_of_nonzero'
    (KaehlerDifferential.D ℂ ↥(FX M H) (jX M H)) hD).mp hrank
      (cuspFormFirstKindEquiv M H f : Ω[↥(FX M H)⁄ℂ])
  refine ⟨x, hx.symm, ?_⟩
  have hq := congrArg (ModularCurve.diffQExp (FX M H)) hx
  rw [ModularCurve.diffQExp_smul_D, hjX, ModularCurve.qEuler_eq_thetaL] at hq
  exact hq.trans (cuspFormFirstKindEquiv_diffQExp M H f)

end CuspFormFirstKind
end ModularCurve

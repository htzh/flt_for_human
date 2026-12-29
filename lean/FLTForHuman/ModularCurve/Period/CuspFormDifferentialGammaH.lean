/-
# The `q`-expansion regularity step at `Γ_H(M)` over `ℚ̄`

A numerator `x` whose `q`-expansion equation `x * θ(j) = Σ a n q^n` matches a weight-two cusp
form `f` of level `Γ_H(M)` produces a *regular* differential `x • d j` on
`qExpFunctionFieldC ℚ̄ Γ_H(M)`. This is the pinned row

`ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq`

(`P2M/Sol/S_ModularCurve_smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq.lean`,
583 lines; the `Theorems/` wrapper of the same name carries the statement).

The proof is the pin's, declaration for declaration, except for the level-one comparison
`exists_reg_F1`: instead of constructing the tensor equivalence
`ℂ ⊗[ℚ̄] Ω_reg(x1FunctionFieldBar M) ≃ S₂(Γ₁(M))` from a Hecke eigenbasis, it uses the two
`q`-expansion-to-differential rows `exists_coeffMap_diffQExp_x1FunctionFieldBar_eq_qExpansion`
(`QExpansionDifferentialLift`) and
`mem_regularDifferentials_x1FunctionFieldBar_of_coeffMap_diffQExp_eq_qExpansion` (`X1.GenusBound`).
Thus this module no longer imports `ModularForms.PrimitiveFormBasis` or
`X1.RegularDifferentialsCuspForm`, cutting the `PrimitiveFormBasis`/`Petersson*` leak into the
bridge instance. `qExpansionDiffAlong` is `diffQExp` on a `q`-expansion function field, and
regularity still descends from `Γ₁(M)` to `Γ_H(M)` along the finite extension through the order
formula for `ordDifferential` under a Kähler map.

The pin declares no public helper here: every row below is the pin's own internal lemma, kept
public so that the consumers can cite them by name. Provenance is cited per section rather than
per declaration.

The two `set_option` bounds below are an instance-search bound, not a proof-search one.

References (public mirror, pinned `aa2d8b3`):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq.lean>,
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq.lean>

spec-pin: Theorems/Thm_ModularCurve_smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq.lean
spec-pin: P2M/Sol/S_ModularCurve_smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq.lean
-/
module

public import FLTForHuman.ModularCurve.Period.QExpansionDiff
public import FLTForHuman.ModularCurve.Period.QExpansionDerivative
public import FLTForHuman.ModularCurve.X1.CoeffMap
public import FLTForHuman.ModularCurve.QExpansionDifferentialLift
public import FLTForHuman.ModularCurve.X1.GenusBound
public import FLTForHuman.ModularCurve.X1.FunctionFieldIsAlgClosed
public import FLTForHuman.ModularCurve.X1.Defs
public import FLTForHuman.ModularCurve.Defs.Jq
public import FLTForHuman.ModularCurve.Defs.JqCoeff
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.Differential.Coefficient
public import FLTForHuman.AlgebraicCurve.Differential.Hurwitz
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve KaehlerDifferential HahnSeries CongruenceSubgroup
open scoped MatrixGroups TensorProduct

namespace ModularCurve

namespace OmegaGammaHCharZeroProof

local notation "ℚbar" => AlgebraicClosure ℚ

/-! ### The `q`-expansion differential -/

section QExp

variable {L : Type*} [Field L] (E : IntermediateField L (LaurentSeries L))

local notation "qE" => qExpansionDiffAlong (IntermediateField.val E)

theorem qE_add (η η' : Ω[E⁄L]) : qE (η + η') = qE η + qE η' := map_add _ _ _

theorem qE_zero : qE (0 : Ω[E⁄L]) = 0 := map_zero _

theorem qE_D (x : E) : qE (D L E x) = thetaL L (x : LaurentSeries L) :=
  (isQExpansionDiffAlong_qExpansionDiffAlong E.val).1 x

theorem qE_smul (g : E) (η : Ω[E⁄L]) : qE (g • η) = (g : LaurentSeries L) * qE η :=
  (isQExpansionDiffAlong_qExpansionDiffAlong E.val).2 g η

theorem qE_smul_D (x y : E) :
    qE (x • D L E y) = (x : LaurentSeries L) * thetaL L (y : LaurentSeries L) := by
  rw [qE_smul, qE_D]

theorem thetaL_eq_qEuler (x : LaurentSeries L) : thetaL L x = qEuler L x :=
  (qEuler_eq_thetaL x).symm

theorem diffQExp_add (η η' : Ω[E⁄L]) : diffQExp E (η + η') = diffQExp E η + diffQExp E η' :=
  map_add _ _ _

theorem diffQExp_zero : diffQExp E (0 : Ω[E⁄L]) = 0 := map_zero _

theorem qE_eq_diffQExp (η : Ω[E⁄L]) : qE η = diffQExp E η :=
  qExpansionDiffAlong_val_eq_diffQExp E η

theorem thetaL_jqModC_ne_zero : thetaL L (jqModC L) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : LaurentSeries L => x.coeff (-1 : ℤ)) h
  rw [thetaL_apply, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    show (-1 : ℤ) - 1 + 1 = -1 by norm_num, Ring.choose_one_right,
    coeff_jqModC_neg_one] at h1
  simp at h1

/-- A differential is determined by its `q`-expansion once the `q`-variable generates. -/
theorem qE_injective (j : E) (hj : (j : LaurentSeries L) = jqModC L) (htr : Transcendental L j)
    [Algebra.IsSeparable (IntermediateField.adjoin L ({j} : Set E)) E] :
    Function.Injective qE := by
  intro ω₁ ω₂ hω
  obtain ⟨c₁, hc₁, -⟩ := KaehlerDifferential.exists_unique_smul_D_of_transcendental L j htr ω₁
  obtain ⟨c₂, hc₂, -⟩ := KaehlerDifferential.exists_unique_smul_D_of_transcendental L j htr ω₂
  rw [hc₁, hc₂, qE_smul_D, qE_smul_D, hj] at hω
  have h := mul_right_cancel₀ (thetaL_jqModC_ne_zero (L := L)) hω
  rw [hc₁, hc₂, show c₁ = c₂ from Subtype.ext h]

end QExp

/-! ### The field data at `Γ_H(M)` and at `Γ₁(M)` -/

section Fields

theorem T_mem_Gamma1 (M : ℕ) : ModularGroup.T ∈ Gamma1 M := by
  rw [Gamma1_mem]
  simp [ModularGroup.T]

theorem curve_structure (K : Type*) [Field K] [IsAlgClosed K] (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ) :
    (∃ x : qExpFunctionFieldC K Γ, (x : LaurentSeries K) = jqModC K ∧ Transcendental K x ∧
        FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
          (qExpFunctionFieldC K Γ)) ∧
      IsCurveOver K ↥(qExpFunctionFieldC K Γ) ∧ Algebra.EssFiniteType K ↥(qExpFunctionFieldC K Γ) := by
  haveI : PerfectField K := IsAlgClosed.perfectField K
  obtain ⟨x, hxj, htr, hfd⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed K Γ hT
  exact ⟨⟨x, hxj, htr, hfd⟩, isCurveOver_of_transcendental_of_perfectField htr hfd,
    essFiniteType_of_transcendental_of_finiteDimensional htr hfd⟩

theorem x1FunctionFieldBar_eq (M : ℕ) :
    x1FunctionFieldBar M = qExpFunctionFieldC ℚbar (Gamma1 M) :=
  laurentBaseChange_qExpFunctionFieldC_eq (AlgebraicClosure ℚ) (Gamma1 M)

variable {M : ℕ} {Γ : Subgroup SL(2, ℤ)}

abbrev FH (Γ : Subgroup SL(2, ℤ)) : IntermediateField ℚbar (LaurentSeries ℚbar) :=
  qExpFunctionFieldC ℚbar Γ

abbrev F1 (M : ℕ) : IntermediateField ℚbar (LaurentSeries ℚbar) :=
  qExpFunctionFieldC ℚbar (Gamma1 M)

theorem FH_le_F1 (hΓ₁ : Gamma1 M ≤ Γ) : FH Γ ≤ F1 M := qExpFunctionFieldC_mono ℚbar hΓ₁

theorem T_mem (hΓ₁ : Gamma1 M ≤ Γ) : ModularGroup.T ∈ Γ := hΓ₁ (T_mem_Gamma1 M)

theorem finiteIndex [NeZero M] (hΓ₁ : Gamma1 M ≤ Γ) : Γ.FiniteIndex :=
  Subgroup.finiteIndex_of_le hΓ₁

end Fields

/-! ### The finite extension `F1 M ⧸ FH Γ`

`F1 M` is a finite extension of `FH Γ`: `F1 M` is finite over `ℚ̄[j]`, `ℚ̄[j] ≤ FH Γ` since the
`q`-expansion field of any level contains `j`, and finiteness passes to the intermediate field.
The pin proves it by hand (its `finite_incl`), and the argument is transcribed: the pin's
generating field is spanned over `FH Γ` because each of its elements is the image of one. -/

section Finiteness

variable {M : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- `F1 M` as an `FH Γ`-algebra, through the inclusion of the two `q`-expansion fields. -/
@[reducible] def algIncl (h : FH Γ ≤ F1 M) : Algebra (FH Γ) (F1 M) :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem algebraMap_incl_apply (h : FH Γ ≤ F1 M) (y : FH Γ) :
    letI := algIncl h
    algebraMap (FH Γ) (F1 M) y = IntermediateField.inclusion h y := rfl

theorem coe_algebraMap_incl (h : FH Γ ≤ F1 M) (y : FH Γ) :
    letI := algIncl h
    ((algebraMap (FH Γ) (F1 M) y : F1 M) : LaurentSeries ℚbar) = (y : LaurentSeries ℚbar) := by
  rw [algebraMap_incl_apply]
  exact IntermediateField.coe_inclusion h y

theorem isScalarTower_incl (h : FH Γ ≤ F1 M) :
    letI := algIncl h
    IsScalarTower ℚbar (FH Γ) (F1 M) := by
  letI := algIncl h
  refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
  rw [algebraMap_incl_apply]
  apply Subtype.ext
  rw [IntermediateField.coe_inclusion]
  exact (IntermediateField.coe_algebraMap_apply (S := F1 M) c).trans
    (IntermediateField.coe_algebraMap_apply (S := FH Γ) c).symm

variable (h : FH Γ ≤ F1 M) (j : FH Γ) (x₁ : F1 M)
  (hjx : (j : LaurentSeries ℚbar) = (x₁ : LaurentSeries ℚbar))
  (hfd : FiniteDimensional (IntermediateField.adjoin ℚbar ({x₁} : Set (F1 M))) (F1 M))

include h hjx hfd in
theorem finite_incl : letI := algIncl h; Module.Finite (FH Γ) (F1 M) := by
  letI := algIncl h
  haveI := isScalarTower_incl h
  set R := IntermediateField.adjoin ℚbar ({x₁} : Set (F1 M)) with hR
  have hrange : ∀ r : R, ∃ s : FH Γ, algebraMap (FH Γ) (F1 M) s = (r : F1 M) := by
    have hle : R ≤ (IntermediateField.inclusion h).fieldRange := by
      rw [hR, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      refine ⟨j, ?_⟩
      apply Subtype.ext
      change ((IntermediateField.inclusion h j : F1 M) : LaurentSeries ℚbar) = _
      rw [IntermediateField.coe_inclusion]
      exact hjx
    intro r
    obtain ⟨s, hs⟩ := AlgHom.mem_fieldRange.mp (hle r.2)
    exact ⟨s, hs⟩
  obtain ⟨G, hG⟩ := Module.finite_def.mp hfd
  refine Module.finite_def.mpr ⟨G, ?_⟩
  rw [eq_top_iff]
  rintro t -
  have ht : t ∈ Submodule.span R (G : Set (F1 M)) := by rw [hG]; exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
      obtain ⟨s, hs⟩ := hrange r
      have : (r • y : F1 M) = s • y := by
        rw [Algebra.smul_def, Algebra.smul_def, hs]
        rfl
      rw [this]
      exact Submodule.smul_mem _ s hy

end Finiteness

/-! ### The level-one comparison

The pin compares `q`-coefficients at level `Γ₁(M)` using its tensor equivalence
`ℂ ⊗[ℚ̄] Ω_reg(x1FunctionFieldBar M) ≃ S₂(Γ₁(M))`. A `ℚ̄`-basis of the regular differentials
turns that into a coordinate computation: the `ℂ`-coordinates of a cusp form `g` are rational,
so the pin's `exists_reg_F1` produces a *regular* differential whose `q`-expansion is
`Σ a n q^n`. -/

section LevelOne

open ModularForm ModularFormClass
open UpperHalfPlane hiding I

variable (M : ℕ)

abbrev S2 : Type := CuspForm (Gamma1 M) 2

lemma one_mem_strictPeriods :
    (1 : ℝ) ∈ ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

variable {M}

/-- A cusp form of a smaller level is a cusp form of a bigger one. -/
def restrictCusp {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ' ≤ Γ) (f : CuspForm Γ k) :
    CuspForm Γ' k where
  toFun := f
  slash_action_eq' A hA := f.slash_action_eq' A (h hA)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono h)

theorem coe_restrictCusp {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ' ≤ Γ)
    (f : CuspForm Γ k) : (⇑(restrictCusp h f) : ℍ → ℂ) = f := rfl

/-- The `q`-series of a cusp form with integer coefficients, over `ℚ̄`. -/
def red (a : ℕ → ℤ) : LaurentSeries ℚbar :=
  HahnSeries.ofPowerSeries ℤ ℚbar (PowerSeries.mk fun n => (a n : ℚbar))

theorem red_coeff_nat (a : ℕ → ℤ) (n : ℕ) : (red a).coeff (n : ℤ) = (a n : ℚbar) := by
  rw [red, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

theorem red_coeff_neg (a : ℕ → ℤ) {n : ℤ} (hn : n < 0) : (red a).coeff n = 0 := by
  rw [red, ofPowerSeries_coeff_of_neg _ hn]

variable (M) [NeZero M]

local notation "qE1" =>
  qExpansionDiffAlong (IntermediateField.val (qExpFunctionFieldC ℚbar (Gamma1 M)))

abbrev Reg : Submodule ℚbar (Ω[F1 M⁄ℚbar]) := regularDifferentials ℚbar (F1 M)

theorem qE1_injective : Function.Injective qE1 := by
  obtain ⟨⟨x₁, hx₁, htr, hfd⟩, -, -⟩ := curve_structure ℚbar (Gamma1 M) (T_mem_Gamma1 M)
  haveI := hfd
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ℚbar ({x₁} : Set (F1 M))) (F1 M) :=
    Algebra.IsAlgebraic.of_finite _ _
  exact qE_injective (F1 M) x₁ hx₁ htr

def qECoeff (n : ℤ) : Ω[F1 M⁄ℚbar] →ₗ[ℚbar] ℚbar :=
  (HahnSeries.coeff.linearMap (Γ := ℤ) (R := ℚbar) (V := ℚbar) n) ∘ₗ qE1

omit [NeZero M] in
theorem qECoeff_apply (n : ℤ) (ω : Ω[F1 M⁄ℚbar]) : qECoeff M n ω = (qE1 ω).coeff n := rfl

def regCoeff (n : ℤ) : ↥(Reg M) →ₗ[ℚbar] ℚbar := (qECoeff M n) ∘ₗ (Reg M).subtype

omit [NeZero M] in
theorem regCoeff_apply (n : ℤ) (ω : ↥(Reg M)) :
    regCoeff M n ω = (qE1 (ω : Ω[F1 M⁄ℚbar])).coeff n := rfl

omit [NeZero M] in
theorem coeff_qE1_sum_smul {ι : Type*} (s : Finset ι) (d : ι → ℚbar)
    (ω : ι → ↥(Reg M)) (n : ℤ) :
    (qE1 ((∑ i ∈ s, d i • ω i : ↥(Reg M)) : Ω[F1 M⁄ℚbar])).coeff n =
      ∑ i ∈ s, d i * (qE1 ((ω i : ↥(Reg M)) : Ω[F1 M⁄ℚbar])).coeff n := by
  rw [← regCoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, regCoeff_apply]

/-- **The level-one comparison.** A cusp form of level `Γ₁(M)` with integer `q`-coefficients is
the `q`-expansion of a regular differential of `X₁(M)` over `ℚ̄`. -/
theorem exists_reg_F1 (g : S2 M) (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, qCoeff (⇑g : ℍ → ℂ) n = (a n : ℂ)) :
    ∃ ω₁ ∈ Reg M, qE1 ω₁ = red a := by
  classical
  haveI : Algebra.IsAlgebraic ℚ ℚbar := AlgebraicClosure.isAlgebraic ℚ
  let ι₀ : ℚbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := ℚbar) (M := ℂ)).toRingHom
  letI : Algebra ℚbar ℂ := ι₀.toAlgebra
  have hrange : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion 1 (⇑g : ℍ → ℂ)).coeff n ∈ ι₀.range := by
    intro n
    refine ⟨(a n : ℚbar), ?_⟩
    rw [map_intCast, ← ha n]
    rfl
  have hP : ∃ ω : Ω[x1FunctionFieldBar M⁄ℚbar],
      ω ∈ AlgebraicCurve.regularDifferentials ℚbar (x1FunctionFieldBar M) ∧
      qExpansionDiffAlong (IntermediateField.val (x1FunctionFieldBar M)) ω = red a := by
    obtain ⟨ω, hω⟩ :=
      ModularCurve.exists_coeffMap_diffQExp_x1FunctionFieldBar_eq_qExpansion M ι₀ g hrange
    have hωreg : ω ∈ AlgebraicCurve.regularDifferentials ℚbar (x1FunctionFieldBar M) :=
      ModularCurve.mem_regularDifferentials_x1FunctionFieldBar_of_coeffMap_diffQExp_eq_qExpansion
        M ι₀ g ω hω
    refine ⟨ω, hωreg, ?_⟩
    have hqexp : HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g : ℍ → ℂ)) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.mk fun n => (a n : ℂ)) := by
      congr 1
      ext n
      simpa [ModularFormClass.qCoeff, PowerSeries.coeff_mk] using ha n
    have hred : ModularCurve.coeffMap ι₀ (red a) =
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n => (a n : ℂ)) := by
      rw [red, ModularCurve.QExpansionLift.coeffMap_ofPowerSeries_eq]
      congr 1
      ext n
      simp
    apply ModularCurve.coeffMap_injective (f := ι₀) ι₀.injective
    rw [ModularCurve.qExpansionDiffAlong_val_eq_diffQExp, hω, hred, hqexp]
  exact Eq.rec (motive := fun E (_ : x1FunctionFieldBar M = E) =>
      ∃ ω : Ω[E⁄ℚbar], ω ∈ AlgebraicCurve.regularDifferentials ℚbar E ∧
        qExpansionDiffAlong (IntermediateField.val E) ω = red a)
    hP (x1FunctionFieldBar_eq M)

end LevelOne

/-! ### Descent from `Γ₁(M)` to `Γ_H(M)`

Regularity of a differential of `F1 M` descends along the finite extension `FH Γ ≤ F1 M`: the
order formula for `ordDifferential` under a Kähler map bounds the order at a place of `FH Γ` by
the order at a place of `F1 M` above it, and every place of `FH Γ` has such a place above it. -/

section Descent

open ModularFormClass

/-- The order of a regular differential is non-negative at every place. -/
theorem ordDifferential_nonneg_of_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] (w : Place K F) [w.DCoordGenerates] {ω : Ω[F⁄K]}
    (hω : ω ∈ regularDifferentials K F) : 0 ≤ w.ordDifferential ω := by
  obtain ⟨h, hh, hωh⟩ := hω w
  rw [Place.ordDifferential, w.differentialCoeff_unique hωh]
  exact Place.ord_nonneg_of_mem w hh

variable {M : ℕ} [NeZero M] {Γ : Subgroup SL(2, ℤ)} (hΓ₁ : Gamma1 M ≤ Γ)
  (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2) (a : ℕ → ℤ)
  (ha : ∀ n : ℕ, qCoeff (⇑f : UpperHalfPlane → ℂ) n = (a n : ℂ))
  (x j : FH Γ) (hj : (j : LaurentSeries ℚbar) = jqModC ℚbar)
  (hx : (x : LaurentSeries ℚbar) * thetaL ℚbar (jqModC ℚbar) =
    HahnSeries.ofPowerSeries ℤ ℚbar (PowerSeries.mk fun n => (a n : ℚbar)))

include hΓ₁ ha hj hx in
/-- **The regularity step.** -/
theorem main : x • D ℚbar (FH Γ) j ∈ regularDifferentials ℚbar (FH Γ) := by
  haveI := finiteIndex hΓ₁
  have hT := T_mem hΓ₁
  have hle : FH Γ ≤ F1 M := FH_le_F1 hΓ₁
  letI := algIncl hle
  haveI := isScalarTower_incl hle
  haveI : PerfectField ℚbar := IsAlgClosed.perfectField _
  obtain ⟨⟨x₀, -, -, hfd₀⟩, hco₀, hess₀⟩ := curve_structure ℚbar Γ hT
  obtain ⟨⟨x₁, hx₁, -, hfd₁⟩, hco₁, hess₁⟩ := curve_structure ℚbar (Gamma1 M) (T_mem_Gamma1 M)
  haveI := hfd₀
  haveI := hfd₁
  haveI := hco₀
  haveI := hco₁
  haveI := hess₀
  haveI := hess₁
  haveI : Module.Finite (FH Γ) (F1 M) := finite_incl hle j x₁ (hj.trans hx₁.symm) hfd₁
  haveI : Algebra.IsIntegral (FH Γ) (F1 M) := Algebra.IsIntegral.of_finite _ _
  haveI : Algebra.IsAlgebraic (FH Γ) (F1 M) := Algebra.IsAlgebraic.of_finite _ _
  haveI : CharZero (FH Γ) := inferInstance
  haveI : CharZero (F1 M) := inferInstance
  haveI : Algebra.IsSeparable (FH Γ) (F1 M) := inferInstance
  haveI hgen₀ : ∀ v : Place ℚbar (FH Γ), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  haveI hgen₁ : ∀ w : Place ℚbar (F1 M), w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  haveI : SMulCommClass ℚbar (FH Γ) (F1 M) :=
    ⟨fun r y z => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩
  set ω₀ : Ω[FH Γ⁄ℚbar] := x • D ℚbar (FH Γ) j with hω₀def
  have hmapreg : KaehlerDifferential.map ℚbar ℚbar (FH Γ) (F1 M) ω₀ ∈ Reg M := by
    have ha' : ∀ n : ℕ,
        qCoeff (⇑(restrictCusp (Subgroup.map_mono hΓ₁) f) : UpperHalfPlane → ℂ) n = (a n : ℂ) := ha
    obtain ⟨ω₁, hω₁, hq₁⟩ := exists_reg_F1 M (restrictCusp (Subgroup.map_mono hΓ₁) f) a ha'
    have hmap : KaehlerDifferential.map ℚbar ℚbar (FH Γ) (F1 M) ω₀ =
        algebraMap (FH Γ) (F1 M) x • D ℚbar (F1 M) (algebraMap (FH Γ) (F1 M) j) := by
      rw [hω₀def, LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    have hq : qExpansionDiffAlong (IntermediateField.val (qExpFunctionFieldC ℚbar (Gamma1 M)))
        (KaehlerDifferential.map ℚbar ℚbar (FH Γ) (F1 M) ω₀) = red a := by
      rw [hmap, qE_smul_D, coe_algebraMap_incl, coe_algebraMap_incl, hj, hx]
      rfl
    rw [show KaehlerDifferential.map ℚbar ℚbar (FH Γ) (F1 M) ω₀ = ω₁ from
      qE1_injective M (hq.trans hq₁.symm)]
    exact hω₁
  intro v
  by_cases hω0 : ω₀ = 0
  · exact ⟨0, zero_mem _, by rw [hω0, zero_smul]⟩
  obtain ⟨w, hw⟩ := Place.exists_comap_eq_toValuationSubring (F' := F1 M) v
  have hwv : w.restrict (FH Γ) = v := Place.ext hw
  have hreg := localUnitDerivativeRegular_of_isCurveOver (K := ℚbar) (F' := F1 M)
  have htame : ∀ w' : Place ℚbar (F1 M), ((w'.ramificationIndex (FH Γ) : ℕ) : F1 M) ≠ 0 :=
    fun w' => Nat.cast_ne_zero.mpr (ne_of_gt (w'.ramificationIndex_pos (F := FH Γ)))
  have hformula := ordDifferential_map_eq (K := ℚbar) (F := FH Γ) (F' := F1 M) hreg htame hω0 w
  have hLHS : 0 ≤ w.ordDifferential (KaehlerDifferential.map ℚbar ℚbar (FH Γ) (F1 M) ω₀) :=
    ordDifferential_nonneg_of_mem w hmapreg
  rw [hformula, hwv] at hLHS
  have he : 1 ≤ (w.ramificationIndex (FH Γ) : ℤ) := by
    exact_mod_cast w.ramificationIndex_pos (F := FH Γ)
  have hv0 : 0 ≤ v.ordDifferential ω₀ := by
    by_contra hneg
    push Not at hneg
    have h1 : v.ordDifferential ω₀ ≤ -1 := by omega
    nlinarith
  refine ⟨v.differentialCoeff ω₀, ?_, (v.differentialCoeff_smul_dCoord ω₀).symm⟩
  by_cases hf : v.differentialCoeff ω₀ = 0
  · rw [hf]; exact zero_mem _
  · exact v.mem_of_ord_nonneg hf hv0

end Descent

end OmegaGammaHCharZeroProof

open OmegaGammaHCharZeroProof in
/-- The regularity step, in the pin's own namespace. -/
theorem smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq
    (M : ℕ) [NeZero M] (Γ : Subgroup SL(2, ℤ))
    (hΓ₁ : CongruenceSubgroup.Gamma1 M ≤ Γ)
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2) (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n = (a n : ℂ))
    (x j : ↥(qExpFunctionFieldC (AlgebraicClosure ℚ) Γ))
    (hj : (j : LaurentSeries (AlgebraicClosure ℚ)) = jqModC (AlgebraicClosure ℚ))
    (hx : (x : LaurentSeries (AlgebraicClosure ℚ)) *
        thetaL (AlgebraicClosure ℚ) (jqModC (AlgebraicClosure ℚ)) =
      HahnSeries.ofPowerSeries ℤ (AlgebraicClosure ℚ)
        (PowerSeries.mk fun n => (a n : AlgebraicClosure ℚ))) :
    x • KaehlerDifferential.D (AlgebraicClosure ℚ)
        ↥(qExpFunctionFieldC (AlgebraicClosure ℚ) Γ) j ∈
      regularDifferentials (AlgebraicClosure ℚ)
        ↥(qExpFunctionFieldC (AlgebraicClosure ℚ) Γ) :=
  OmegaGammaHCharZeroProof.main hΓ₁ f a ha x j hj hx

end ModularCurve

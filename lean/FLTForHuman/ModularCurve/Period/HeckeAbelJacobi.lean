/-
  The `ℓ`-Hecke row of the `Path`-free modular mouth:
  `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`.

  For a degree-zero exponent `c` supported on `ℍ`, the Hecke divisor
  `heckeDivHBar hα hβ (mapDomain D.pt c)` of the divisor `mapDomain D.pt c` is again a
  `mapDomain D.pt c'` — the single-point law `heckeDivHBar_single_pt` exhibits `c'` as
  `liftAHom A c` for the coset family `A` (`heckeUFamily ℓ` when `ℓ ∣ M`, else
  `heckeTFamilyH M hℓ hℓM`). The content of the row is then that the segment functional of
  `c'` differs from the `dualMap` of that of `c` by an element of the period lattice `ΛH`:

  `aj (A • τ) - T^∨ (aj τ) = aj (liftA A I)` is a *constant* in `τ` (the coset sum is a
  total derivative on `ℍ`), so the difference of the two period sums is
  `(Σ c) • aj (liftA A I)`, which vanishes as soon as `Σ c = 0` — and `Σ c = 0` is exactly
  `deg (mapDomain D.pt c) = 0`, by `degree_mapDomain_pt`.

  Only the pin's second block, `ModularCurve.HeckeAbelJacobiH`, is written here. The first
  block — the `IsPrimitive`/`Φ`/`dualMap_period`/`heckeTFamilyH` engine, 25 declarations —
  is already ported under `ModularCurve.HeckePeriod` in
  `ModularCurve/Period/HeckeStability.lean` and is imported, not restated:

  | imported from `HeckePeriod` |
  |---|
  | `IsPrimitive`, `IsPrimitive.add`, `IsPrimitive.sum`, `IsPrimitive.exists_const` |
  | `exists_isPrimitive`, `IsPrimitive.integral_segment_eq`, `IsPrimitive.slash_two` |
  | `slash_zero_apply_of_det_eq_one`, `slash_zero_apply_of_det_pos`, `GammaHGL` |
  | `Φ`, `Φ_apply_of_isPrimitive`, `period_eq_Φ`, `Φ_smul_sub_Φ`, `Φ_smul_sub_Φ_mem`, `mkQ_Φ_smul` |
  | `dualMap_period_eq`, `sum_mkQ_Φ_smul_eq`, `dualMap_period_mem` |
  | `heckeU_eq_sum`, `heckeTFamilyH`, `det_heckeTFamilyH` |
  | `heckeTLinH_dualMap_period_mem`, `heckeULinH_dualMap_period_mem`, `diamondLinH_dualMap_period_mem` |

  Two rows of the block need care. `sum_slash_heckeTFamilyH` is **not** declared here: it is a
  row of the pin's diamond-stability file as well
  (`S_ModularCurve_periodLatticeOf_gammaH_heckeDiamondStable:348`), so its one home is the
  `ModularCurve.HeckePeriod` block of `HeckeStability.lean`, imported here (and that also makes
  `aj_liftAHom_heckeT_sub_mem`'s `hT` a one-line `rw`). Its statement spells
  `gammaLift`/`unitOfPrimeNotDvd` with the port's `CohCarrier` prefix in place of the pin's
  `CuspForm` (the pin's `Def_CuspForm_HeckeOperatorFormsGammaH` block is homed under `CohCarrier`
  here), so its text differs from the pin's by that qualifier and that declaration is registered
  as port-owned. `degree_mapDomain_pt` also
  exists as `AbelJacobi.Mouth.degree_mapDomain_pt`, but `FLTForHuman` must never import
  `Reserve` (and the two statements differ in the dictionary's spelling), so it is
  transcribed. The pin's two `set_option`s on `isCurveOver_xH` are not transcribed: no
  module carries a heartbeats cap.

  FLT provenance, pinned `aa2d8b3`:
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean>,
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean>.

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean
-/
import FLTForHuman.ModularCurve.Period.HeckeStability
import FLTForHuman.ModularCurve.HeckeDivHBarSinglePt
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.ModularCurve.XH.PrincipalClosure
import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality

set_option autoImplicit false

-- The pin sets this on its block: several rows (`aj_apply`, `aj_single`, `dualMap_Φ_eq`, the
-- `aj_liftA*` family) carry `[NeZero M]` from the section although their statements do not
-- mention it. Kept so that the pin's declaration types — section variable lists included — are
-- reproduced exactly. It is a linter switch, not a resource bound.
set_option linter.unusedSectionVars false

-- The pin's `haveI : NeZero ℓ` walls are transcribed literally.
set_option linter.style.haveILetI false

noncomputable section

open UpperHalfPlane CongruenceSubgroup CohCarrier AlgebraicCurve

open scoped MatrixGroups ModularForm

namespace ModularCurve

namespace HeckeAbelJacobiH

open ModularCurve.HeckePeriod

/-! ### The Abel–Jacobi functional `aj` on `ℍ`-exponents -/

section AbelJacobi

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The Abel–Jacobi functional `aj` on the free abelian group on `ℍ`: the exponent of the
degree-zero divisor `Σ n [D.pt τ]` goes to the sum of the segment functionals
`Σ n ∫_I^τ`, i.e. to an element of `Dual ℂ (CuspForm Γ_H 2)`. -/
def aj : (ℍ →₀ ℤ) →+ Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) :=
  Finsupp.liftAddHom fun τ => zmultiplesHom _ (Φ M H τ)

theorem aj_apply (c : ℍ →₀ ℤ) :
    aj M H c = c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ := by
  simp only [aj, Finsupp.liftAddHom_apply]
  rfl

@[scoped simp] theorem aj_single (τ : ℍ) (n : ℤ) : aj M H (Finsupp.single τ n) = n • Φ M H τ := by
  simp [aj]

end AbelJacobi

/-! ### The exponent family `A • τ` of a coset system -/

section LiftA

variable {ι : Type*} [Fintype ι] (A : ι → GL (Fin 2) ℝ)

/-- The exponent of the `A`-orbit of `τ`: `Σ_i [A i • τ]`. -/
def liftA (τ : ℍ) : ℍ →₀ ℤ := ∑ i, Finsupp.single (A i • τ) 1

/-- `liftA` as an additive map on exponents. -/
def liftAHom : (ℍ →₀ ℤ) →+ (ℍ →₀ ℤ) :=
  Finsupp.liftAddHom fun τ => zmultiplesHom _ (liftA A τ)

@[scoped simp] theorem liftAHom_single (τ : ℍ) (n : ℤ) : liftAHom A (Finsupp.single τ n) = n • liftA A τ := by
  simp [liftAHom]

end LiftA

/-! ### Constant vanishing: `aj (A • τ) - T^∨ (aj τ)` does not depend on `τ` -/

section ConstantVanishing

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

variable {ι : Type*} [Fintype ι] (A : ι → GL (Fin 2) ℝ)

theorem aj_liftA (τ : ℍ) : aj M H (liftA A τ) = ∑ i, Φ M H (A i • τ) := by
  simp only [liftA, map_sum, aj_single, one_smul]

/-- **The constant vanishing.** For a coset family `A` with positive determinants and a
linear operator `T` whose value on `f` is the coset sum `Σ_i f ∣[2] A i`, the dual
functional of `Φ τ` under `T` is the coset sum of `Φ` at the points `A i • τ` minus its
value at `A i • I`. -/
theorem dualMap_Φ_eq (hA : ∀ i, 0 < ((A i).det : ℝ))
    (T : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2)
    (hT : ∀ f : CuspForm (CohCarrier.GammaH M H) 2, ⇑(T f) = ∑ i, (⇑f) ∣[(2 : ℤ)] A i) (τ : ℍ) :
    T.dualMap (Φ M H τ) = ∑ i, (Φ M H (A i • τ) - Φ M H (A i • UpperHalfPlane.I)) := by
  apply LinearMap.ext
  intro f
  obtain ⟨G, hG⟩ := exists_isPrimitive (CuspFormClass.holo f)
  have hprim : IsPrimitive ⇑(T f) (fun z => ∑ i, G ↑(A i • ofComplex z)) := by
    rw [hT]
    exact IsPrimitive.sum Finset.univ (fun i _ => hG.slash_two (hA i))
  rw [LinearMap.dualMap_apply, Φ_apply_of_isPrimitive _ _ hprim, LinearMap.sum_apply]
  simp only [LinearMap.sub_apply, Φ_apply_of_isPrimitive _ f hG, ofComplex_apply,
    Finset.sum_sub_distrib]
  ring

theorem aj_liftA_sub_dualMap (hA : ∀ i, 0 < ((A i).det : ℝ))
    (T : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2)
    (hT : ∀ f : CuspForm (CohCarrier.GammaH M H) 2, ⇑(T f) = ∑ i, (⇑f) ∣[(2 : ℤ)] A i) (τ : ℍ) :
    aj M H (liftA A τ) - T.dualMap (Φ M H τ) = aj M H (liftA A UpperHalfPlane.I) := by
  rw [aj_liftA, aj_liftA, dualMap_Φ_eq A hA T hT, Finset.sum_sub_distrib, sub_sub_cancel]

theorem aj_liftAHom_sub_dualMap (hA : ∀ i, 0 < ((A i).det : ℝ))
    (T : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2)
    (hT : ∀ f : CuspForm (CohCarrier.GammaH M H) 2, ⇑(T f) = ∑ i, (⇑f) ∣[(2 : ℤ)] A i) (c : ℍ →₀ ℤ) :
    aj M H (liftAHom A c) - T.dualMap (aj M H c) = (c.sum fun _ n => n) • aj M H (liftA A UpperHalfPlane.I) := by
  let Φ₁ : (ℍ →₀ ℤ) →+ Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) :=
    (aj M H).comp (liftAHom A) - T.dualMap.toAddMonoidHom.comp (aj M H)
  let Ψ : (ℍ →₀ ℤ) →+ Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) :=
    (zmultiplesHom _ (aj M H (liftA A UpperHalfPlane.I))).comp (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ)
  have hΦΨ : Φ₁ = Ψ := by
    refine Finsupp.addHom_ext fun τ n => ?_
    simp only [Φ₁, Ψ, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, liftAHom_single, map_zsmul,
      aj_single, LinearMap.toAddMonoidHom_coe, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.id_apply, zmultiplesHom_apply, ← smul_sub]
    rw [aj_liftA_sub_dualMap A hA T hT τ]
  have h := DFunLike.congr_fun hΦΨ c
  simp only [Φ₁, Ψ, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    zmultiplesHom_apply, Finsupp.liftAddHom_apply] at h
  rw [h]
  rfl

theorem aj_liftAHom_sub_dualMap_mem (hA : ∀ i, 0 < ((A i).det : ℝ))
    (T : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2)
    (hT : ∀ f : CuspForm (CohCarrier.GammaH M H) 2, ⇑(T f) = ∑ i, (⇑f) ∣[(2 : ℤ)] A i) (c : ℍ →₀ ℤ)
    (hsum : (c.sum fun _ n => n) = 0) :
    (((liftAHom A c).sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
        T.dualMap (c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ)) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  rw [← aj_apply, ← aj_apply, aj_liftAHom_sub_dualMap A hA T hT c, hsum, zero_smul]
  exact Submodule.zero_mem _

end ConstantVanishing

/-! ### The two operator instances: `T_ℓ` (`ℓ ∤ M`) and `U_ℓ` (`ℓ ∣ M`) -/

def heckeUFamily (ℓ : ℕ) : Fin ℓ → GL (Fin 2) ℝ := fun j => ModularForm.heckeMatrix ℓ j

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

theorem aj_liftAHom_heckeT_sub_mem {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (c : ℍ →₀ ℤ)
    (hsum : (c.sum fun _ n => n) = 0) :
    (((liftAHom (heckeTFamilyH M hℓ hℓM) c).sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
        (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap
          (c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ)) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine aj_liftAHom_sub_dualMap_mem (heckeTFamilyH M hℓ hℓM) (fun o => ?_) _ (fun f => ?_) c hsum
  · rw [det_heckeTFamilyH hℓ hℓM]; exact_mod_cast hℓ.pos
  · rw [CuspForm.coe_heckeTLinH_apply 2 hℓ hℓM (CuspForm.stableT M H 2 hℓ hℓM), sum_slash_heckeTFamilyH]

theorem aj_liftAHom_heckeU_sub_mem {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ℓ ∣ M) (c : ℍ →₀ ℤ)
    (hsum : (c.sum fun _ n => n) = 0) :
    (((liftAHom (heckeUFamily ℓ) c).sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
        (CuspForm.heckeULinH 2 ℓ).dualMap
          (c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ)) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  refine aj_liftAHom_sub_dualMap_mem (heckeUFamily ℓ) (fun j => ?_) _ (fun f => ?_) c hsum
  · show 0 < ((ModularForm.heckeMatrix ℓ j).det : ℝ)
    rw [ModularForm.det_heckeMatrix hℓ.ne_zero j]; exact_mod_cast hℓ.pos
  · rw [CuspForm.coe_heckeULinH_apply 2 (CuspForm.stableU M H 2 hℓ hℓM), heckeU_eq_sum]
    rfl

/-! ### The divisor clause: `mapDomain` commutes with `liftAHom` -/

section DivisorClause

variable {ι : Type*} [Fintype ι] (A : ι → GL (Fin 2) ℝ) {X : Type*} (pt : ℍ → X) (T : (X →₀ ℤ) →+ (X →₀ ℤ))

/-- `mapDomain` of `A • c` is `T` of `mapDomain` of `c`, from the single-point law
`T [pt τ] = Σ_i [pt (A i • τ)]`. -/
theorem mapDomain_liftAHom (hpt : ∀ τ : ℍ, T (Finsupp.single (pt τ) 1) = ∑ i, Finsupp.single (pt (A i • τ)) 1)
    (c : ℍ →₀ ℤ) : Finsupp.mapDomain pt (liftAHom A c) = T (Finsupp.mapDomain pt c) := by
  classical
  have key : (Finsupp.mapDomain.addMonoidHom pt).comp (liftAHom A) =
      T.comp (Finsupp.mapDomain.addMonoidHom pt) := by
    refine Finsupp.addHom_ext fun τ n => ?_
    simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, liftAHom_single,
      Finsupp.mapDomain_single]
    rw [Finsupp.mapDomain_smul, ← Finsupp.smul_single_one (pt τ) n, map_zsmul, hpt τ, liftA,
      Finsupp.mapDomain_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_single
  simpa using DFunLike.congr_fun key c

end DivisorClause

/-! ### The degree clause: every place of `X_H(M)` has degree one -/

section Degree

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem exists_transcendental_xH :
    ∃ x : laurentBaseChange ℂ (xHFunctionField M H), Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set (laurentBaseChange ℂ (xHFunctionField M H))))
        (laurentBaseChange ℂ (xHFunctionField M H)) :=
  ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ (CohCarrier.GammaH M H)
    (translation_mem_GammaH M H)

theorem isCurveOver_xH : IsCurveOver ℂ (laurentBaseChange ℂ (xHFunctionField M H)) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_xH M H
  haveI := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({x} : Set (laurentBaseChange ℂ (xHFunctionField M H))))
      (laurentBaseChange ℂ (xHFunctionField M H)) := Algebra.IsAlgebraic.of_finite _ _
  haveI := halg
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({x} : Set (laurentBaseChange ℂ (xHFunctionField M H))))
      (laurentBaseChange ℂ (xHFunctionField M H)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact AlgebraicCurve.isCurveOver_of_transcendental hx hfin hsep

theorem deg_pt_eq_one (v : Place ℂ (laurentBaseChange ℂ (xHFunctionField M H))) : v.deg = 1 :=
  haveI := isCurveOver_xH M H
  IsCurveOver.deg_eq_one_of_isAlgClosed v

variable {M H}

theorem degree_mapDomain_pt (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    (c : ℍ →₀ ℤ) : Divisor.degree (Finsupp.mapDomain D.pt c) = c.sum fun _ n => n := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single, ih,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Divisor.degree_single, deg_pt_eq_one]
    simp

end Degree

/-! ### The assembly -/

section Main

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The row, in the pin's `HeckeAbelJacobiH` namespace: the exponent `c'` of the Hecke
divisor of `mapDomain D.pt c` is `liftAHom A c`, and its period sum differs from the
`dualMap` of that of `c` by a period, in both the `ℓ ∤ M` (`T_ℓ`) and the `ℓ ∣ M` (`U_ℓ`)
case. -/
theorem main (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h0 : HeckeBetaHDefined M H ℓ)
    (hα : HeckeAlphaHBarIntegral ℂ M H ℓ) (hβ : HeckeBetaHBarIntegral ℂ M H ℓ)
    [HasPrincipalDivisors ℂ (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (c : ℍ →₀ ℤ) (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ c' : ℍ →₀ ℤ,
      Finsupp.mapDomain D.pt c' = heckeDivHBar hα hβ (Finsupp.mapDomain D.pt c) ∧
      (∀ hℓM : ¬ ℓ ∣ M,
        (c'.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
            (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap
              (c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
          periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (ℓ ∣ M →
        (c'.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
            (CuspForm.heckeULinH 2 ℓ).dualMap
              (c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
          periodLatticeOf (CohCarrier.GammaH M H)) := by
  have hsum : (c.sum fun _ n => n) = 0 := by rw [← degree_mapDomain_pt D c]; exact hdeg
  have hpt := ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt M H D ℓ hℓ h0 hα hβ
  by_cases hdvd : ℓ ∣ M
  · refine ⟨liftAHom (heckeUFamily ℓ) c, ?_, fun hℓM => absurd hdvd hℓM,
      fun _ => aj_liftAHom_heckeU_sub_mem hℓ hdvd c hsum⟩
    refine mapDomain_liftAHom (heckeUFamily ℓ) D.pt (heckeDivHBar hα hβ) (fun τ => ?_) c
    rw [(hpt τ).2 hdvd, Finset.sum_range]
    rfl
  · refine ⟨liftAHom (heckeTFamilyH M hℓ hdvd) c, ?_, fun hℓM => aj_liftAHom_heckeT_sub_mem hℓ hℓM c hsum,
      fun h => absurd h hdvd⟩
    refine mapDomain_liftAHom (heckeTFamilyH M hℓ hdvd) D.pt (heckeDivHBar hα hβ) (fun τ => ?_) c
    rw [(hpt τ).1 hdvd _ (gammaLift_apply_11 hℓ hdvd), Finset.sum_range, Fintype.sum_option,
      add_comm]
    rfl

end Main

end HeckeAbelJacobiH

/-- **The `ℓ`-Hecke row of the modular mouth.** Verbatim from the wrapper
`Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean`. -/
theorem ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h0 : ModularCurve.HeckeBetaHDefined M H ℓ)
    (hα : ModularCurve.HeckeAlphaHBarIntegral ℂ M H ℓ) (hβ : ModularCurve.HeckeBetaHBarIntegral ℂ M H ℓ)
    [AlgebraicCurve.HasPrincipalDivisors ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ c' : UpperHalfPlane →₀ ℤ,
      Finsupp.mapDomain D.pt c' = ModularCurve.heckeDivHBar hα hβ (Finsupp.mapDomain D.pt c) ∧
      (∀ hℓM : ¬ ℓ ∣ M,
        (c'.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
            (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap
              (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
          ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (ℓ ∣ M →
        (c'.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
            (CuspForm.heckeULinH 2 ℓ).dualMap
              (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
          ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) :=
  ModularCurve.HeckeAbelJacobiH.main M H D ℓ hℓ h0 hα hβ c hdeg

end ModularCurve

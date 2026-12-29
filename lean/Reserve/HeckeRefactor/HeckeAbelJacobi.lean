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
module

public import FLTForHuman.ModularCurve.Period.HeckeStability
public import FLTForHuman.ModularCurve.PeriodSum
public import FLTForHuman.ModularCurve.HeckeDivHBarSinglePt
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.ModularForms.Defs.GammaHHecke
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import FLTForHuman.ModularCurve.XH.Curve

@[expose] public section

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

open ModularCurve.PeriodSum
open ModularCurve.HeckePeriod

/-! ### The Abel–Jacobi functional `aj` on `ℍ`-exponents -/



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
  have hsum : (c.sum fun _ n => n) = 0 := by rw [← degree_mapDomain_pt M H D c]; exact hdeg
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

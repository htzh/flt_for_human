/-
  The `HeckePeriod` operator-instance rows for `T_ℓ`, `U_q`, and diamond.

  The upper-half-plane contour proof of `periodLatticeOf_gammaH_heckeDiamondStable`
  and its `HeckePeriod` engine rows have been **retired**: the stability triple is
  now proved algebraically in `FLTForHuman/Hecke/InstanceWiring.lean` from
  `Hecke/{AlgHeckeCorrespondence,QExpCorrespondence,PeriodLatticeStability}.lean`
  and `ModularCurveBridgeData.latticeEq`.  This module keeps only the coset-family
  `q`-expansion helpers used by `Period/HeckeAbelJacobi.lean`, and gives the three
  operator rows algebraic proofs through the new bridge instance.

  `StableD`, `StableU`, `StableT` live in `ModularForms/Defs/GammaHHecke.lean`.

  FLT provenance, pinned `aa2d8b3`:

  spec-pin: P2M/Sol/S_ModularCurve_periodLatticeOf_gammaH_heckeDiamondStable.lean
-/
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.Defs.GammaHHecke
import FLTForHuman.Hecke.InstanceWiring

set_option autoImplicit false

noncomputable section

open UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

open CohCarrier

namespace ModularCurve

namespace HeckePeriod

section Instances

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

theorem heckeU_eq_sum (k : ℤ) (p : ℕ) (f : ℍ → ℂ) :
    ModularForm.heckeU k p f = ∑ j : Fin p, f ∣[k] ModularForm.heckeMatrix p j := by
  rw [ModularForm.heckeU_def, Finset.sum_range]

def heckeTFamilyH (M : ℕ) [NeZero M] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    Option (Fin ℓ) → GL (Fin 2) ℝ :=
  fun o => o.elim
    ((Matrix.SpecialLinearGroup.mapGL ℝ
        ((gammaLift M (unitOfPrimeNotDvd hℓ hℓM) : CongruenceSubgroup.Gamma0 M) :
          SL(2, ℤ)) : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix ℓ)
    fun j => ModularForm.heckeMatrix ℓ j

/-- The `T_ℓ` coset sum is `U_ℓ f + f ∣ (ρ · diag ℓ)`, for the pin's `heckeTFamilyH` family; the
pin source has `CuspForm.` prefixes on `gammaLift`/`unitOfPrimeNotDvd`, which the port homes under
`CohCarrier`. -/
theorem sum_slash_heckeTFamilyH (k : ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (f : ℍ → ℂ) :
    ∑ o, f ∣[k] heckeTFamilyH M hℓ hℓM o =
      ModularForm.heckeU k ℓ f +
        f ∣[k] ((Matrix.SpecialLinearGroup.mapGL ℝ
          ((gammaLift M (unitOfPrimeNotDvd hℓ hℓM) : CongruenceSubgroup.Gamma0 M) :
            SL(2, ℤ)) : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix ℓ) := by
  rw [Fintype.sum_option, heckeU_eq_sum, add_comm]
  rfl

theorem det_heckeTFamilyH {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (o : Option (Fin ℓ)) :
    ((heckeTFamilyH M hℓ hℓM o).det : ℝ) = ℓ := by
  cases o with
  | none =>
    show (((Matrix.SpecialLinearGroup.mapGL ℝ _ : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix ℓ).det : ℝ) = ℓ
    rw [map_mul, Units.val_mul, ModularForm.det_heckeDiagMatrix hℓ.ne_zero]
    simp
  | some j => exact ModularForm.det_heckeMatrix hℓ.ne_zero j

/-- `T_ℓ` period row, now obtained algebraically from the rebuilt Layer 3 stability
theorem at `B := modularCurveBridgeData M H`. -/
theorem heckeTLinH_dualMap_period_mem {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (g : CohCarrier.GammaH M H) :
    (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap (periodOf (CohCarrier.GammaH M H) g) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  exact Hecke.hecke_dualMap_mem_lattice M H hℓ hℓM
    (modularCurveBridgeData (M := M) (H := H)) _
    (periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) g)

/-- `U_q` period row, from the rebuilt Layer 3 stability theorem. -/
theorem heckeULinH_dualMap_period_mem {q : ℕ} (hq : q.Prime) (hqM : q ∣ M)
    (g : CohCarrier.GammaH M H) :
    (CuspForm.heckeULinH 2 q).dualMap (periodOf (CohCarrier.GammaH M H) g) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  exact Hecke.heckeULinH_dualMap_mem_lattice M H hq hqM
    (modularCurveBridgeData (M := M) (H := H)) _
    (periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) g)

/-- Diamond period row, from the rebuilt Layer 3 stability theorem. -/
theorem diamondLinH_dualMap_period_mem (d : (ZMod M)ˣ) (g : CohCarrier.GammaH M H) :
    (CuspForm.diamondLinH 2 d).dualMap (periodOf (CohCarrier.GammaH M H) g) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  have h := Hecke.diamondOp_dualMap_mem_lattice M H
    (modularCurveBridgeData (M := M) (H := H)) d _
    (periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) g)
  have hdop : (modularCurveBridgeData (M := M) (H := H)).diamondOp d =
      CuspForm.diamondLinH 2 d := rfl
  simpa [hdop] using h

end Instances

end HeckePeriod

end ModularCurve

end

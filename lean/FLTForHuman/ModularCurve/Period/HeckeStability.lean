/-
  The three `CuspForm.Stable*` theorems: the hypotheses of the Hecke-equivariance
  layer, discharged.

  `StableD`, `StableU`, `StableT`
  (`ModularForms/Defs/GammaH.lean`, transcribed from the tail of
  `Definitions/Def_CuspForm_HeckeOperatorFormsGammaH.lean`) are the statements
  that the diamond action, `U_q`, and the `T_ℓ` combination
  `U_ℓ f + f ∣ (ρ · diag ℓ)` again land in `Γ_H(M)`-cusp forms. This module proves
  all three. Each is a three-component conjunction (invariance, holomorphic,
  cuspidal), and each component is one already-ported lemma:

  | component | lemma |
  |---|---|
  | `Γ_H`-invariance of `U_q` | `ModularForm.heckeU_slash_eq_self_of_mem_GammaH` (W3b, node 8) |
  | `Γ_H`-invariance of `U_ℓ + f ∣ (ρ · diag ℓ)` | `ModularForm.heckeU_add_slash_slash_eq_self_of_mem_GammaH` (W3b, node 9) |
  | holomorphy | `ModularForm.mdifferentiable_heckeU` |
  | vanishing at cusps under `U_p` | `CuspFormClass.isZeroAt_heckeU` |
  | vanishing at cusps under `∣[k] σ` | `CuspFormClass.isZeroAt_slash_of_mem_Gamma0` |
  | vanishing at cusps under `∣[k] σ ∣[k] diag ℓ` | `CuspFormClass.isZeroAt_slash_slash_heckeDiagMatrix_of_mem_Gamma0` |

  Keeping these out of `ModularForms/HeckeInvariance.lean` leaves that module's
  "statements about `U_p`/`T_p` themselves" scope intact.

  ## The period lattice is stable under the three Hecke-diamond operators (MC-4a)

  The second half of the module (§"Final") is the row
  `ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable`: with the three
  `Stable*` hypotheses now discharged, the `ℤ`-lattice
  `periodLatticeOf (GammaH M H)` is stable under the `dualMap` of
  `heckeTLinH 2 hℓ hℓM` (`ℓ` prime, `ℓ ∤ M`), of `heckeULinH 2 q` (`q ∣ M`),
  and of `diamondLinH 2 d`. Its proof is the pin's 464-line `S_` file, ported in
  full:

  * `HeckePeriod` is the pin's engine namespace — `IsPrimitive`
    with its `add`/`sum`/`exists_const` lemmas, the ball-cover construction
    `exists_isPrimitive`, the derivative/period dictionary
    (`integral_segment_eq`, `slash_two`, `Φ`, `Φ_smul_sub_Φ`, `mkQ_Φ_smul`), and
    the coset engine `dualMap_period_eq`/`sum_mkQ_Φ_smul_eq`/`dualMap_period_mem`
    plus the three operator instances. **The whole engine is `private` here**:
    the wire (`Thm_…` + its `S_` copy) has a statement for the headline only, and
    `IsPrimitive` in particular is local scaffolding that must not grow as port
    surface. `private` also keeps the statement checker diffing the headline
    alone.
  * `span_stable` (the pin's own `private` helper) inducts on `Submodule.span`
    membership, and the three `periodLatticeOf_stable_*` assemblies are the
    pin's `Final` section.

  Nothing else is public: the module's only new name is the headline. The pin's
  `p2m_export`/`p2m_open` lines are P2M scaffolding, not Lean, and are not
  transcribed.

  FLT provenance, pinned `aa2d8b3`:

  spec-pin: Theorems/Thm_ModularCurve_periodLatticeOf_gammaH_heckeDiamondStable.lean
  spec-pin: P2M/Sol/S_ModularCurve_periodLatticeOf_gammaH_heckeDiamondStable.lean   -- comparable copy
-/
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.Defs.GammaHHecke
import FLTForHuman.ModularCurve.PeriodSum
import FLTForHuman.ModularForms.HeckeInvariance
import FLTForHuman.ModularForms.CuspFormSlashHecke
import FLTForHuman.ModularForms.HeckeAnalytic
import FLTForHuman.ModularForms.HeckeCusps
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf

set_option autoImplicit false

-- The pin's `haveI : NeZero ℓ` before the conclusion is part of its proof text
-- (`stableT`); kept literal, as in `HeckeInvariance.lean` and `Corestriction.lean`.
set_option linter.style.haveILetI false

noncomputable section

open UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

open CohCarrier

namespace ModularCurve

open PeriodSum

open Filter Topology

open scoped Manifold

namespace HeckePeriod

/-! ### Hecke operator instances

The Hecke-free primitive engine (`IsPrimitive`, `Φ`, `dualMap_period_mem`, ...)
now lives in `ModularCurve/PeriodSum.lean`; this module imports it and keeps the
three Hecke rows below.
-/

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

theorem heckeTLinH_dualMap_period_mem {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (g : CohCarrier.GammaH M H) :
    (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap (periodOf (CohCarrier.GammaH M H) g) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine dualMap_period_mem (heckeTFamilyH M hℓ hℓM) (d := (ℓ : ℝ)) (by exact_mod_cast hℓ.pos)
    (det_heckeTFamilyH hℓ hℓM) _ (fun f => ?_) (fun g hg γ hγ => ?_) g
  · rw [CuspForm.coe_heckeTLinH_apply 2 hℓ hℓM (CuspForm.stableT M H 2 hℓ hℓM), sum_slash_heckeTFamilyH]
  · rw [sum_slash_heckeTFamilyH]
    exact ModularForm.heckeU_add_slash_slash_eq_self_of_mem_GammaH M H 0 hℓ hℓM _
      (gammaLift_apply_11 hℓ hℓM) hg γ hγ

theorem heckeULinH_dualMap_period_mem {q : ℕ} (hq : q.Prime) (hqM : q ∣ M)
    (g : CohCarrier.GammaH M H) :
    (CuspForm.heckeULinH 2 q).dualMap (periodOf (CohCarrier.GammaH M H) g) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  refine dualMap_period_mem (fun j : Fin q => ModularForm.heckeMatrix q j) (d := (q : ℝ))
    (by exact_mod_cast hq.pos) (fun j => ModularForm.det_heckeMatrix hq.ne_zero j) _
    (fun f => ?_) (fun g hg γ hγ => ?_) g
  · rw [CuspForm.coe_heckeULinH_apply 2 (CuspForm.stableU M H 2 hq hqM), heckeU_eq_sum]
  · rw [← heckeU_eq_sum]
    exact ModularForm.heckeU_slash_eq_self_of_mem_GammaH M H 0 hq hqM hg γ hγ

theorem diamondLinH_dualMap_period_mem (d : (ZMod M)ˣ) (g : CohCarrier.GammaH M H) :
    (CuspForm.diamondLinH 2 d).dualMap (periodOf (CohCarrier.GammaH M H) g) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  set σ : CongruenceSubgroup.Gamma0 M := gammaLift M d with hσ
  refine dualMap_period_mem (fun _ : Unit => (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ))
    (d := (1 : ℝ)) one_pos (fun _ => by simp) _ (fun f => ?_) (fun g hg γ hγ => ?_) g
  · rw [Fintype.sum_unique, CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2)]
  · rw [Fintype.sum_unique]
    obtain ⟨γ₀, hγ₀, rfl⟩ := Subgroup.mem_map.mp hγ
    have hconj : (σ : SL(2, ℤ)) * γ₀ * (σ : SL(2, ℤ))⁻¹ ∈ CohCarrier.GammaH M H :=
      CohCarrier.conj_mem_GammaH M H σ ⟨γ₀, hγ₀⟩
    have e : (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ γ₀ : GL (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.mapGL ℝ ((σ : SL(2, ℤ)) * γ₀ * (σ : SL(2, ℤ))⁻¹) : GL (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    show (g ∣[(0 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ)) ∣[(0 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ₀ : GL (Fin 2) ℝ) =
      g ∣[(0 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ)
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul, hg _ (Subgroup.mem_map_of_mem _ hconj)]

end Instances

end HeckePeriod

section Final

open HeckePeriod

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

omit [NeZero M] in
private theorem span_stable (T : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) →ₗ[ℂ]
      Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2))
    (hT : ∀ g : CohCarrier.GammaH M H, T (periodOf (CohCarrier.GammaH M H) g) ∈ periodLatticeOf (CohCarrier.GammaH M H)) :
    ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H), T v ∈ periodLatticeOf (CohCarrier.GammaH M H) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    exact hT g
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx

private theorem periodLatticeOf_stable_heckeTLinH {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H) :=
  span_stable M H _ (heckeTLinH_dualMap_period_mem hℓ hℓM)

private theorem periodLatticeOf_stable_heckeULinH {q : ℕ} (hq : q.Prime) (hqM : q ∣ M) :
    ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeULinH 2 q).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H) :=
  span_stable M H _ (heckeULinH_dualMap_period_mem hq hqM)

private theorem periodLatticeOf_stable_diamondLinH (d : (ZMod M)ˣ) :
    ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.diamondLinH 2 d).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H) :=
  span_stable M H _ (diamondLinH_dualMap_period_mem d)

end Final

/-- The period lattice of `Γ_H(M)` is stable under the Hecke operators `T_ℓ`
(`ℓ` prime, `ℓ ∤ M`) and `U_q` (`q ∣ M`) and under the diamond operators, all
acting on the dual through `LinearMap.dualMap`. Stated verbatim from
`Theorems/Thm_ModularCurve_periodLatticeOf_gammaH_heckeDiamondStable.lean`. -/
theorem periodLatticeOf_gammaH_heckeDiamondStable (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (∀ (q : ℕ), q.Prime → q ∣ M → ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.heckeULinH 2 q).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (∀ (d : (ZMod M)ˣ), ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.diamondLinH 2 d).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H)) :=
  ⟨fun _ hℓ hℓM => periodLatticeOf_stable_heckeTLinH M H hℓ hℓM,
    fun _ hq hqM => periodLatticeOf_stable_heckeULinH M H hq hqM,
    fun d => periodLatticeOf_stable_diamondLinH M H d⟩

end ModularCurve

end

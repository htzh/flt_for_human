/-
# Layer 4 wiring: the unconditional Hecke-diamond period-lattice stability triple

Instantiate the sealed bridge `B := modularCurveBridgeData M H` and combine the
Layer 3 algebraic stability theorems for `T_ℓ`, `U_q`, and diamond operators into
the legacy headline `ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable`.

This is the wiring module: it is the only Layer 4 module that may import the
heavy `ModularCurveBridgeInstance`.  The resulting proof contains no contour
integral; the old upper-half-plane contour proof in
`ModularCurve/Period/HeckeStability.lean` is retired.

spec-pin: Theorems/Thm_ModularCurve_periodLatticeOf_gammaH_heckeDiamondStable.lean
-/
import FLTForHuman.Hecke.PeriodLatticeStability
import FLTForHuman.ModularCurve.ModularCurveBridgeInstance

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace ModularCurve

/-- **The period lattice of `Γ_H(M)` is stable under the Hecke operators `T_ℓ`
(`ℓ` prime, `ℓ ∤ M`) and `U_q` (`q ∣ M`) and under the diamond operators**, proved
through algebraic correspondences, `q`-expansions, and `B.latticeEq` only. -/
theorem periodLatticeOf_gammaH_heckeDiamondStable (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (∀ (q : ℕ), q.Prime → q ∣ M → ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.heckeULinH 2 q).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (∀ (d : (ZMod M)ˣ), ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.diamondLinH 2 d).dualMap v ∈ periodLatticeOf (CohCarrier.GammaH M H)) := by
  let B : ModularCurveBridgeData M H := modularCurveBridgeData (M := M) (H := H)
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ hℓM v hv
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    exact Hecke.hecke_dualMap_mem_lattice M H hℓ hℓM B v hv
  · intro q hq hqM v hv
    haveI : NeZero q := ⟨hq.ne_zero⟩
    exact Hecke.heckeULinH_dualMap_mem_lattice M H hq hqM B v hv
  · intro d v hv
    have h := Hecke.diamondOp_dualMap_mem_lattice M H B d v hv
    have hdop : B.diamondOp d = CuspForm.diamondLinH 2 d := rfl
    simpa [hdop] using h

end ModularCurve

end

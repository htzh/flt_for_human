/-
  Consumer spec for SET HDH — the Hecke correspondence on a point divisor of `X_H(M)`.

  WHAT THIS FILE IS
  -----------------
  A written-down *use* of the set's modules. It is a deliverable measure, not a proof
  obligation, and it is deliberately **not part of any library**: nothing globs `spec/`, so it
  cannot break the verified port's green build. Run it by hand:

      cd lean
      lake env lean -DmaxHeartbeats=4000000 -DautoImplicit=false spec/SetHDHConsumer.lean 2>&1 | grep -c error

  The error count is the metric (target 0). No `#check`, no `sorry`.

  HOW TO READ IT
  --------------
  One zone per claim, every zone a real executed application, so deleting any one module makes
  this file fail to elaborate:

    [orbit]       `pt_eq_pt_iff_gammaH` read in both directions: a place equality *produces* the
                  orbit witness `γ • τ = τ'`, and an orbit witness reproduces the equality.
    [stabilizer]  the set's two stabiliser modules composed: the dictionary's orbit separation
                  (`pt_eq_pt_iff_gammaH`) *is* the `hsep` hypothesis of
                  `two_mul_ramification_eq_card_stabilizer`, so the theorem is instantiated at
                  `Γ = Γ_H(M)` with no extra hypothesis; the companion divisibility
                  `#stab ∣ 2 * ram` is then read off the same data.
    [division]    the division-values theorem at `N = 1`, `H = ⊤`, where the power-sum hypothesis
                  is vacuous and the conclusion is again an orbit witness — the two ways the
                  port proves orbit separation, side by side.
    [target]      the headline, both cases, and one `Finsupp`-level consequence: in the `ℓ ∣ M`
                  case the divisor's multiplicity at the `j = 0` Hecke translate is at least one.
-/
import FLTForHuman.ModularCurve.HeckeDivHBarSinglePt
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
import FLTForHuman.ModularCurve.RamificationEqCardStabilizer
import FLTForHuman.ModularCurve.CardStabilizerRamification
import FLTForHuman.ModularForms.CohCarrier.DivisionValues
import FLTForHuman.ModularForms.CohCarrier.GammaHAlgebra
import FLTForHuman.ModularCurve.XH.FunctionFieldComap
import FLTForHuman.ModularCurve.RestrictAlongPt
import FLTForHuman.ModularForms.GammaHSeparation
import FLTForHuman.ModularCurve.OrbitStabilizer

open UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace ModularCurve.ComplexPlaceDictionaryOf

/-! ## Zone `[orbit]` — a place equality is an orbit, and back

`pt_eq_pt_iff_gammaH` at `M = 1`, `H = ⊤`. The forward direction is what every consumer of the
dictionary wants: it converts "the dictionary does not see the difference" into "some element
of `Γ_H(M)` carries one point to the other". The reverse direction is the dictionary's
`Γ`-invariance, which the structure carries as a field. -/

example (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH 1 ⊤) (xHFunctionField 1 ⊤))
    {τ τ' : UpperHalfPlane} (h : D.pt τ = D.pt τ') :
    ∃ γ ∈ CohCarrier.GammaH 1 ⊤, γ • τ = τ' :=
  (pt_eq_pt_iff_gammaH 1 ⊤ D τ τ').mp h

example (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH 1 ⊤) (xHFunctionField 1 ⊤))
    {τ τ' : UpperHalfPlane} (γ : CohCarrier.GammaH 1 ⊤) (hγ : γ • τ = τ') :
    D.pt τ = D.pt τ' :=
  (pt_eq_pt_iff_gammaH 1 ⊤ D τ τ').mpr ⟨γ, γ.2, hγ⟩

/-! ## Zone `[stabilizer]` — `2 * ram(τ) = #stab(Γ ⊔ ⟨-1⟩)(τ)`, with the separation hypothesis
supplied by the dictionary

`two_mul_ramification_eq_card_stabilizer` takes `hsep` as a hypothesis. At `Γ = Γ_H(M)` that
hypothesis is *not* an extra assumption: it is the forward direction of
`pt_eq_pt_iff_gammaH`. This zone is the composition that shows it, and it is the reason the
target can quote the ramification number. -/

section Stabilizer

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))

example (τ : UpperHalfPlane) :
    2 * D.ramification τ =
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) :=
  two_mul_ramification_eq_card_stabilizer (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) (xHFunctionField M H) rfl D
    (fun _ _ h => (pt_eq_pt_iff_gammaH M H D _ _).mp h) τ

/-- The companion divisibility, at the same data: the stabiliser order divides twice the
ramification number. -/
example (τ : UpperHalfPlane) :
    Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) ∣
      2 * D.ramification τ :=
  card_stabilizer_dvd_two_mul_ramification (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) (xHFunctionField M H) D τ

end Stabilizer

/-! ## Zone `[division]` — division values determine the orbit

`exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` at `N = 1`, `H = ⊤`: the group
`(ZMod 1)ˣ` is trivial, so the power-sum hypothesis is vacuous, and the conclusion is the same
orbit witness as `[orbit]`. The two are the port's two independent routes to separating
`Γ_H`-orbits, and the target's dictionary uses both. -/

example [Fintype ↥(⊤ : Subgroup (ZMod 1)ˣ)] (τ : UpperHalfPlane) (γ₀ : SL(2, ℤ))
    (hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 1)
    (hsum : ∀ j : ℕ, 0 < j →
      ∑ h : (⊤ : Subgroup (ZMod 1)ˣ),
          (PeriodPair.ofTau τ).weierstrassP ((((h : (ZMod 1)ˣ) : ZMod 1).val : ℂ) / ((1 : ℕ) : ℂ)) ^ (1 * j) =
        ∑ h : (⊤ : Subgroup (ZMod 1)ˣ),
          (PeriodPair.ofTau τ).weierstrassP
            ((((CohCarrier.gamma0Units 1 ⟨γ₀, hγ₀⟩ * (h : (ZMod 1)ˣ) : (ZMod 1)ˣ) : ZMod 1).val : ℂ) /
              ((1 : ℕ) : ℂ)) ^ (1 * j)) :
    ∃ γ ∈ CohCarrier.GammaH 1 ⊤, γ • τ = γ₀ • τ :=
  CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq 1 ⊤ τ γ₀ hγ₀ 1
    (Or.inl rfl) hsum

/-! ## Zone `[target]` — the headline, both cases, and the multiplicity it produces

All data are arguments: a dictionary, a prime `ℓ`, the three Hecke hypotheses and the
principal-divisors instance. The two conjuncts are the `ℓ ∤ M` and `ℓ ∣ M` cases. The last
example is the divisor-level consequence a consumer actually reads: in the `ℓ ∣ M` case the
output has multiplicity at least one at `D.pt (heckeMatrix ℓ 0 • τ)`. -/

section Target

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
variable (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
variable (h0 : HeckeBetaHDefined M H ℓ)
variable (hα : HeckeAlphaHBarIntegral ℂ M H ℓ) (hβ : HeckeBetaHBarIntegral ℂ M H ℓ)
variable [AlgebraicCurve.HasPrincipalDivisors ℂ
  (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))]
variable (τ : UpperHalfPlane)

example (hℓM : ¬ ℓ ∣ M) (ρ : CongruenceSubgroup.Gamma0 M)
    (hρ : (((ρ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = ℓ) :
    heckeDivHBar hα hβ (Finsupp.single (D.pt τ) 1) =
      ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1 +
        Finsupp.single (D.pt (((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ) *
          ModularForm.heckeDiagMatrix ℓ) • τ)) 1 :=
  (heckeDivHBar_single_pt M H D ℓ hℓ h0 hα hβ τ).1 hℓM ρ hρ

example (hℓM : ℓ ∣ M) :
    heckeDivHBar hα hβ (Finsupp.single (D.pt τ) 1) =
      ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1 :=
  (heckeDivHBar_single_pt M H D ℓ hℓ h0 hα hβ τ).2 hℓM

/-- The multiplicity the divisor formula produces: at the `j = 0` translate, the Hecke
operator's output is at least one. Reading it needs the `Finsupp` carrier of `Divisor` and the
`ℓ ≥ 1` term of the sum, i.e. it is the statement that the formula is a divisor identity and
not merely a coincidence of notation. -/
example (hℓM : ℓ ∣ M) :
    1 ≤ (heckeDivHBar hα hβ (Finsupp.single (D.pt τ) 1))
      (D.pt (ModularForm.heckeMatrix ℓ 0 • τ)) := by
  rw [(heckeDivHBar_single_pt M H D ℓ hℓ h0 hα hβ τ).2 hℓM]
  rw [Finsupp.finsetSum_apply]
  have hzero : Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ 0 • τ)) (1 : ℤ)
      (D.pt (ModularForm.heckeMatrix ℓ 0 • τ)) = 1 := Finsupp.single_eq_same
  exact le_trans (le_of_eq hzero.symm)
    (Finset.single_le_sum (fun j _ => by
      show (0 : ℤ) ≤ Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) (1 : ℤ)
        (D.pt (ModularForm.heckeMatrix ℓ 0 • τ))
      rw [Finsupp.single_apply]; split <;> simp)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ))))

end Target

end ModularCurve.ComplexPlaceDictionaryOf

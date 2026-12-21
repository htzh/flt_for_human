/-
# `ModularCurveBridgeData`: the sealed analytic–period bridge for the Hecke rebuild

This is the lightweight interface through which the to-be-rebuilt Hecke layer consumes the
period comparison without importing the heavy `PeriodLatticeComparison` cone.  It has
**zero Hecke-named modules** in its transitive import cone.

The only imports are the Hecke-free modular curve geometry (`XH.Curve`, the base `Γ_H`
vocabulary, `PeriodOf`) and the cell/Riemann-surface layers (`PlaceLineBundles`,
`CellHermitianPairing`).  The facts are supplied in
`ModularCurveBridgeInstance.lean`, which instantiates the structure from
`PeriodLatticeComparison` and `CellHermitianPairing`.

The sealed fields are:

* `diffEquiv` — `Φ : S₂(Γ_H) ≃ H⁰(X_H, Ω¹)` (`periodNormalizedEquiv`);
* `hermitianPair` — the positive-definite Hermitian cell pairing on `FirstKind (XH M H)`;
* `ajEquiv` — the Abel–Jacobi additive equivalence
  `Pic⁰(X_H) ≃ Dual(S₂(Γ_H)) / Λ_H`;
* `latticeEq` — `Φ^*(periodLattice X_H) = Λ_H`;
* `sturmVanishing`, `riemannRoch` — the line-bundle Sturm vanishing and Riemann–Roch facts.

The tracking note is `lean/topics/hecke/TOPIC-period-comparison-decoupling.md`.
-/
import FLTForHuman.ModularCurve.XH.Curve
import FLTForHuman.ModularCurve.QExpCalculus
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.RiemannSurface.PlaceLineBundles
import FLTForHuman.RiemannSurface.CellHermitianPairing
import FLTForHuman.ModularCurve.Defs.QAdicPlace
import FLTForHuman.ModularCurve.Analytic.CuspBookkeeping
import FLTForHuman.ModularCurve.Degree.LaurentGlue

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open RiemannSurface.LineBundle
open Complex
open scoped Manifold ContDiff Topology ComplexConjugate MatrixGroups ModularForm

namespace ModularCurve

private theorem jq_mem_xHFunctionField (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    jq ∈ xHFunctionField M H := by
  have hmem : jqModC ℚ ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) :=
    jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)
  have hmem' : jq ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) := by
    rwa [jqModC_rat] at hmem
  have h := intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) hmem'
  simpa [xHFunctionField, xHFunctionFieldC] using h

/-- `j(q)` base-changed to `X_H(M)` over `ℂ`. -/
private noncomputable def cuspJq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : XH M H :=
  ⟨coeffEmb ℂ jq, coeffEmb_mem_laurentBaseChange ℂ (jq_mem_xHFunctionField M H)⟩

private theorem cuspJq_qSeries_order (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (qSeriesBar ℂ (laurentBaseChange ℂ (xHFunctionField M H))
      (cuspJq M H)).order = -1 := by
  change (coeffEmb ℂ jq).order = -1
  rw [order_coeffEmb ℂ jq, order_jq]

/-- **The cusp at infinity** on `X_H(M)`: the `q`-adic place of the `q`-expansion
function field. -/
noncomputable def cuspInftyXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Place ℂ (XH M H) :=
  qInftyPlaceBar ℂ (laurentBaseChange ℂ (xHFunctionField M H))
    ⟨cuspJq M H, cuspJq_qSeries_order M H⟩

@[simp] theorem cuspInftyXH_toValuationSubring (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (cuspInftyXH M H).toValuationSubring =
      qIntegersBar ℂ (laurentBaseChange ℂ (xHFunctionField M H)) := rfl

/-- The sealed analytic and period-lattice facts the rebuilt Hecke layer may use. -/
structure ModularCurveBridgeData (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) where
  /-- The period-normalized differential dictionary `S₂(Γ_H) ≃ H⁰(X_H, Ω¹)`. -/
  diffEquiv : SH M H ≃ₗ[ℂ] FirstKind (XH M H)
  /-- `diffEquiv` reads through the `q`-expansion differential at infinity, with the
  period normalization `(2πi)⁻¹`. -/
  diffQExp_diffEquiv :
    ∀ f : SH M H,
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (diffEquiv f : Ω[XH M H⁄ℂ]) =
        (2 * ↑Real.pi * Complex.I)⁻¹ •
          HahnSeries.ofPowerSeries ℤ ℂ
            (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ))
  /-- The cusp-order/`diffQExp` bridge: a nonzero differential whose `q`-expansion
  vanishes at the cusp has order exceeding `2g - 2` at the cusp place. -/
  ordDifferential_cuspInfty_of_diffQExp_eq_zero :
    ∀ {ξ : Ω[XH M H⁄ℂ]}, ξ ≠ 0 →
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ = 0 →
        2 * (AlgebraicCurve.genus ℂ (XH M H) : ℤ) - 2 <
          (cuspInftyXH M H).ordDifferential ξ
  /-- The diamond operator on cusp forms, abstracted so the Interface does not name
  the Hecke-named `CuspForm.diamondLinH`. -/
  diamondOp : (ZMod M)ˣ → (SH M H →ₗ[ℂ] SH M H)
  /-- The q-expansion law of `diamondOp`: it is slash by the `Γ₀(M)` lift of `d`. -/
  diamondOp_qExpansion :
    ∀ (d : (ZMod M)ˣ) (f : SH M H),
      UpperHalfPlane.qExpansion 1 (⇑(diamondOp d f) : UpperHalfPlane → ℂ) =
        UpperHalfPlane.qExpansion 1
          ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
            ((Matrix.SpecialLinearGroup.mapGL ℝ
              (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)))
  /-- The Hermitian cell pairing on first-kind differentials. -/
  hermitianPair : FirstKind (XH M H) → FirstKind (XH M H) → ℂ
  /-- Additivity in the first argument. -/
  hermitianPair_add_left :
    ∀ (θ₁ θ₁' θ₂ : FirstKind (XH M H)),
      hermitianPair (θ₁ + θ₁') θ₂ = hermitianPair θ₁ θ₂ + hermitianPair θ₁' θ₂
  /-- `ℂ`-linearity in the first argument. -/
  hermitianPair_smul_left :
    ∀ (c : ℂ) (θ₁ θ₂ : FirstKind (XH M H)),
      hermitianPair (c • θ₁) θ₂ = c * hermitianPair θ₁ θ₂
  /-- Conjugate symmetry. -/
  hermitianPair_conj_symm :
    ∀ (θ₁ θ₂ : FirstKind (XH M H)),
      hermitianPair θ₂ θ₁ = conj (hermitianPair θ₁ θ₂)
  /-- Nonnegativity of the self-pairing. -/
  hermitianPair_self_nonneg :
    ∀ θ : FirstKind (XH M H),
      0 ≤ (hermitianPair θ θ).re ∧ (hermitianPair θ θ).im = 0
  /-- Strict positivity (definiteness) of the self-pairing. -/
  hermitianPair_eq_zero_of_self_eq_zero :
    ∀ θ : FirstKind (XH M H), hermitianPair θ θ = 0 → θ = 0
  /-- The modular Abel–Jacobi uniformization. -/
  ajEquiv : Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)
  /-- The curve period lattice and the modular period lattice agree under `Φ`. -/
  latticeEq :
    Submodule.map
      (diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) = ΛH M H
  /-- Line-bundle Riemann–Roch on `Place ℂ F`. -/
  riemannRoch :
    ∀ {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
      [HasCanonicalDivisor (K := ℂ) (F := F)]
      (D : Divisor ℂ F) {eta : Ω[F⁄ℂ]} (heta : eta ≠ 0),
      (Module.finrank ℂ (H0 (ofDivisor D)) : ℤ) -
        (Module.finrank ℂ (H0 (ofDivisor (canonicalDivisorOf heta - D))) : ℤ) =
      Divisor.degree D + 1 - (AlgebraicCurve.genus ℂ F : ℤ)

namespace ModularCurveBridgeData

/-- **`diffQExp` injectivity via Layer 1.**  For a nonzero regular differential with
vanishing `q`-expansion, the cusp bridge puts its order above `2g - 2`, and
`PlaceLineBundles.eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two` forces it to
be zero. -/
theorem diffQExp_injective {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (B : ModularCurveBridgeData M H) :
    Function.Injective
      (fun θ : FirstKind (XH M H) =>
        diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (θ : Ω[XH M H⁄ℂ])) := by
  intro x y hxy
  have hxy' : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (x : Ω[XH M H⁄ℂ]) = diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (y : Ω[XH M H⁄ℂ]) := hxy
  have hzero : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ])) = 0 := by
    rw [map_sub, hxy', sub_self]
  have hreg : (x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ]) ∈
      regularDifferentials ℂ (XH M H) := sub_mem x.2 y.2
  by_cases h0 : (x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ]) = 0
  · exact Subtype.ext (sub_eq_zero.mp h0)
  · have hgt := B.ordDifferential_cuspInfty_of_diffQExp_eq_zero h0 hzero
    have hz := eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two hreg (cuspInftyXH M H) hgt
    exact absurd hz h0

end ModularCurveBridgeData

end ModularCurve

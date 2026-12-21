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

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open RiemannSurface.LineBundle
open Complex
open scoped Manifold ContDiff Topology ComplexConjugate

namespace ModularCurve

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
  /-- The `q`-expansion differential is injective on `Ω[XH M H⁄ℂ]`. -/
  diffQExp_injective :
    Function.Injective
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)))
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
  /-- Sturm vanishing (universal geometric form). -/
  sturmVanishing :
    ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
      (D : AnalyticDivisor X) (P : X)
      (f : riemannRochSpace (mapDivisor D)), (f : MeroField X) ≠ 0 →
      ((analyticDegree D - D P : ℤ) : WithTop ℤ) < orderAt P (f : MeroField X) → False
  /-- Line-bundle Riemann–Roch on `Place ℂ F`. -/
  riemannRoch :
    ∀ {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
      [HasCanonicalDivisor (K := ℂ) (F := F)]
      (D : Divisor ℂ F) {eta : Ω[F⁄ℂ]} (heta : eta ≠ 0),
      (Module.finrank ℂ (H0 (ofDivisor D)) : ℤ) -
        (Module.finrank ℂ (H0 (ofDivisor (canonicalDivisorOf heta - D))) : ℤ) =
      Divisor.degree D + 1 - (AlgebraicCurve.genus ℂ F : ℤ)

end ModularCurve

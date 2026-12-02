/-
The normalised reciprocity: the raw existential put into the standard symplectic form, which is the
statement the Riemann-frame conversion reads.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_loops_pathIntegral_reciprocity.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_loops_pathIntegral_reciprocity.lean
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.ReciprocityRaw
import FLTForHuman.LinearAlgebra.Symplectic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff

universe u v

theorem AlgebraicCurve.exists_loops_pathIntegral_reciprocity
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (S : Finset (Place ℂ F)) :
    ∃ (Pα Pβ : Fin n → Place ℂ F) (α : ∀ j, Path (Pα j) (Pα j)) (β : ∀ j, Path (Pβ j) (Pβ j)),
      (∀ j t, α j t ∉ S ∧ α j t ≠ P₀ ∧ β j t ∉ S ∧ β j t ≠ P₀) ∧
      (∀ (Q : Place ℂ F) (δ : Path Q Q), ∃ κ μ : Fin n → ℤ,
        ∀ ξ ∈ regularDifferentials ℂ F,
          pathIntegral ξ δ =
            ∑ j, ((κ j : ℂ) * pathIntegral ξ (α j) + (μ j : ℂ) * pathIntegral ξ (β j))) ∧
      (∀ (Q : Place ℂ F) (δ : Path Q Q), (∀ t, δ t ∉ S) →
        ∃ (κ μ : Fin n → ℤ) (w : Place ℂ F → ℤ), ∀ θ : Ω[F⁄ℂ],
          (∀ v : Place ℂ F, -1 ≤ v.ordDifferential θ) →
          (∀ v : Place ℂ F, v ∉ S → 0 ≤ v.ordDifferential θ) →
          pathIntegral θ δ =
            ∑ j, ((κ j : ℂ) * pathIntegral θ (α j) + (μ j : ℂ) * pathIntegral θ (β j)) +
              2 * Real.pi * Complex.I *
                ∑ v ∈ S, (w v : ℂ) * Place.evalAt v (v.dCoordFn * v.differentialCoeff θ)) ∧
      (∀ ξ ∈ regularDifferentials ℂ F, ∀ ξ' ∈ regularDifferentials ℂ F,
        ∑ j, (pathIntegral ξ (α j) * pathIntegral ξ' (β j) -
          pathIntegral ξ (β j) * pathIntegral ξ' (α j)) = 0) ∧
      (∀ (E : Divisor ℂ F) (θ : Ω[F⁄ℂ]),
        (∀ v : Place ℂ F, -1 ≤ v.ordDifferential θ) →
        (∀ v : Place ℂ F, Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) = (E v : ℂ)) →
        (∀ v : Place ℂ F, E v ≠ 0 → v ∈ S) →
        ∃ κ μ : Fin n → ℤ, ∀ i : Fin n,
          ∑ j, (pathIntegral (b i : Ω[F⁄ℂ]) (α j) * pathIntegral θ (β j) -
              pathIntegral (b i : Ω[F⁄ℂ]) (β j) * pathIntegral θ (α j)) =
            2 * Real.pi * Complex.I *
              (abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ E i +
                ∑ j, ((κ j : ℂ) * pathIntegral (b i : Ω[F⁄ℂ]) (α j) +
                  (μ j : ℂ) * pathIntegral (b i : Ω[F⁄ℂ]) (β j)))) := by
  sorry

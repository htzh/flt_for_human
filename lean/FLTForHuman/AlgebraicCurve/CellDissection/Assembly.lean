/-
The cell dissection: the paired cell family read as one `CellDissection` structure, with its
vertex set injective, every vertex on an edge, the Euler count, and the branch condition at `S`.

The statement is transcribed verbatim from the pinned FLT proof (`anthropics/fermats-last-theorem`,
`aa2d8b3`); only the proof body is the port's.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_cellDissection.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_cellDissection.lean
-/

import FLTForHuman.AlgebraicCurve.CellDissection.CellFamily
import FLTForHuman.AlgebraicCurve.CellDissection.Combinatorics
import FLTForHuman.AlgebraicCurve.CellDissection.ScaleData
import FLTForHuman.AlgebraicCurve.Defs.CellDissection

set_option autoImplicit false

noncomputable section

open Set AlgebraicCurve Complex
open scoped Manifold ContDiff Topology Real

universe u

theorem AlgebraicCurve.exists_cellDissection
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
    (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) :
    ∃ 𝒟 : CellDissection F,
      (∀ v ∈ insert P₀ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC, v ∈ (𝒟.cell C).interior') ∧
      (∀ C : 𝒟.ιC, ((𝒟.cell C).carrier ∩ (S : Set (Place ℂ F))).Subsingleton) ∧
      (Fintype.card 𝒟.ιV : ℤ) - (Fintype.card 𝒟.ιE : ℤ) + (Fintype.card 𝒟.ιC : ℤ)
        = 2 - 2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) ∧
      (∀ v ∈ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC,
        v ∈ (𝒟.cell C).interior' ∧ (𝒟.cell C).ζ v = (𝒟.cell C).R.q) ∧
      Function.Injective 𝒟.vert ∧
      (∀ v : 𝒟.ιV, ∃ e : 𝒟.ιE, (𝒟.ends e).1 = v ∨ (𝒟.ends e).2 = v) := by
  sorry

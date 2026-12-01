/-
# The B-side analytic input for the normalization step

The reserve interface states the basis-free normalization theorem
(`AbelJacobi.exists_regular_sub_period_mem_two_pi_I_mul`, `Uniformization.lean` §4) and hides the
symplectic presentation behind it. This module is the other side of that boundary: the fixed-basepoint
analytic package that a general Riemann-surface implementation is expected to supply, together with the
two consequences that the interface deliberately does not assume.

The package is the content of the pin's
`exists_loops_pathIntegral_reciprocity` (`Theorems/Thm_AlgebraicCurve_exists_loops_pathIntegral_reciprocity.lean`,
raw form `P2M/Sol/S_AlgebraicCurve_exists_loops_pathIntegral_reciprocity_raw.lean`): loops avoiding a
finite set, generation of first-kind periods, generation of third-kind periods with the `2πi` residue
correction, isotropy of the period vectors, and the bilinear relation at the base point up to a period.
The committed supplier is the pin's cell dissection followed by symplectic normalization; the raw proof
goes through polygon words, a tree–cotree decomposition, primitive jumps and Stokes, so this construction
is B-specific and is not exported into the route-neutral normalization API.

This is a declaration of missing mathematics, not a ported node: every proof is `sorry`, no `spec-pin`
wire is attached, and the `sorry`s must not be read as marking a pin row ported. The two facts the frame
does not carry as fields are theorems here instead: lattice membership as an integral combination
(`mem_periodLattice`, by span induction from first-kind generation) and spanning of the dual
(`span_dual`, from generation and real nondegeneracy of the lattice). The real nondegeneracy itself is
the separate statement `periodLattice_realSpan` of `Uniformization.lean`.
-/
import Reserve.AbelJacobi.Uniformization

set_option autoImplicit false

noncomputable section

open AlgebraicCurve KaehlerDifferential
open Filter
open scoped Manifold ContDiff MatrixGroups Topology

namespace AbelJacobi

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [CurveData F]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
  [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F]

/-- A loop: a closed path on the surface. -/
abbrev Loop (F : Type*) [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)] :=
  Σ P : Place ℂ F, Path P P

/-- The period of a meromorphic form along a loop. -/
def loopPeriod (η : Ω[F⁄ℂ]) (γ : Loop F) : ℂ := pathIntegral η γ.2

/-- The residue coefficient at a place, in the chart normalization of `IsThirdKind`. -/
def residue (v : Place ℂ F) (η : Ω[F⁄ℂ]) : ℂ :=
  Place.evalAt v (v.dCoordFn * v.differentialCoeff η)

/-- At worst simple poles everywhere, and regular off `S`. -/
def IsThirdKindOff (S : Finset (Place ℂ F)) (η : Ω[F⁄ℂ]) : Prop :=
  (∀ v : Place ℂ F, -1 ≤ v.ordDifferential η) ∧
    ∀ v : Place ℂ F, v ∉ S → 0 ≤ v.ordDifferential η

/-- The symplectic pairing of two forms through the periods of a frame: `A·B' − B·A'`. -/
def symplecticPair {g : ℕ} (A B : Fin g → Loop F) (η η' : Ω[F⁄ℂ]) : ℂ :=
  ∑ j, (loopPeriod η (A j) * loopPeriod η' (B j) -
    loopPeriod η (B j) * loopPeriod η' (A j))

/-- **The B-side analytic package for the normalization**: fixed-basepoint Riemann frame data.
`2g` loops avoiding `S` and `P₀`, whose periods generate every first-kind loop period and, with the
`2πi` residue correction, every loop period of a form with at worst simple poles off `S`, together with
Riemann's first relation (isotropy) and second relation (the bilinear relation at `P₀`, up to a period).

The two facts one is tempted to add are not fields: lattice membership as an integral combination and
spanning of the dual are consequences (`mem_periodLattice`, `span_dual`), and real nondegeneracy of the
lattice is the separate input `periodLattice_realSpan`. -/
structure RiemannFrameData (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) where
  g : ℕ
  hg : g = Module.finrank ℂ (FirstKind ℂ F)
  A : Fin g → Loop F
  B : Fin g → Loop F
  /-- the loops avoid the residue set and the base point -/
  avoids : ∀ j (t : unitInterval),
    (A j).2 t ∉ S ∧ (A j).2 t ≠ P₀ ∧ (B j).2 t ∉ S ∧ (B j).2 t ≠ P₀
  /-- first-kind generation: every loop period is an integral combination of the frame periods -/
  generationFirst : ∀ γ : Loop F, ∃ κ μ : Fin g → ℤ, ∀ z : FirstKind ℂ F,
    loopPeriod (z : Ω[F⁄ℂ]) γ =
      ∑ j, (κ j : ℂ) * periodAlong (A j).2 z + ∑ j, (μ j : ℂ) * periodAlong (B j).2 z
  /-- third-kind generation: every loop avoiding `S` has its period given by the frame combination
  plus `2πi` times the residues, with coefficients independent of the form -/
  generationThird : ∀ (γ : Loop F), (∀ t : unitInterval, γ.2 t ∉ S) →
    ∃ κ μ : Fin g → ℤ, ∃ w : Place ℂ F → ℤ, ∀ η : Ω[F⁄ℂ], IsThirdKindOff S η →
      pathIntegral η γ.2 =
        ∑ j, (κ j : ℂ) * loopPeriod η (A j) +
          ∑ j, (μ j : ℂ) * loopPeriod η (B j) +
            2 * Real.pi * Complex.I * ∑ v ∈ S, (w v : ℂ) * residue v η
  /-- Riemann's first relation: the period vectors of first-kind forms are isotropic -/
  isotropic : ∀ z z' : FirstKind ℂ F,
    symplecticPair A B (z : Ω[F⁄ℂ]) (z' : Ω[F⁄ℂ]) = 0
  /-- Riemann's second relation at `P₀`, up to a period -/
  bilinear : ∀ (D : Divisor ℂ F), Divisor.degree D = 0 → ∀ η : Ω[F⁄ℂ], IsThirdKind η D →
    (∀ v, D v ≠ 0 → v ∈ S) →
      ∃ l ∈ periodLattice F, ∀ z : FirstKind ℂ F,
        symplecticPair A B (z : Ω[F⁄ℂ]) η =
          2 * Real.pi * Complex.I * (abelJacobi P₀ D z + l z)

/-- **The missing analysis**: a fixed-basepoint Riemann frame exists for every base point and finite
avoidance set. The committed supplier is the pin's reciprocity through the cell dissection, followed by
symplectic normalization; this is where the implementation is genuinely B-dependent. -/
theorem exists_riemannFrameData (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) :
    Nonempty (RiemannFrameData P₀ S) := sorry

/-- The frame's periods present the period lattice. By span induction on the lattice's definition,
using first-kind generation; it does not use finite generation, so it is not circular with converse
Abel. -/
theorem RiemannFrameData.mem_periodLattice {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) (x : Module.Dual ℂ (FirstKind ℂ F)) :
    x ∈ periodLattice F ↔ ∃ a b : Fin frame.g → ℤ,
      x = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2 := sorry

/-- Lattice elements read off as integral frame coordinates. -/
theorem RiemannFrameData.int_coordinates {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) {x : Module.Dual ℂ (FirstKind ℂ F)}
    (hx : x ∈ periodLattice F) :
    ∃ a b : Fin frame.g → ℤ,
      x = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2 :=
  (frame.mem_periodLattice x).mp hx

/-- The frame's periods span the dual of the first-kind differentials, from first-kind generation and
real nondegeneracy of the lattice (`periodLattice_realSpan`); the proof of real nondegeneracy is the
maximum-modulus argument and does not use converse Abel. -/
theorem RiemannFrameData.span_dual {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) :
    Submodule.span ℂ (Set.range (fun j : Fin frame.g => periodAlong (frame.A j).2) ∪
      Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2)) = ⊤ := sorry

/-- The period map of the frame is injective, from `span_dual`: a first-kind form whose frame periods
all vanish vanishes. -/
theorem RiemannFrameData.periodMap_injective {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) {z : FirstKind ℂ F}
    (hA : ∀ j, periodAlong (frame.A j).2 z = 0)
    (hB : ∀ j, periodAlong (frame.B j).2 z = 0) : z = 0 := sorry

end AbelJacobi

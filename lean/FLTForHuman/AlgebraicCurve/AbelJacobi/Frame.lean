/-
The Riemann frame of the Abel–Jacobi normalization, and the two facts that make it usable.

A frame is `2g` loops avoiding a base point `P₀` and a finite set `S`, whose periods generate every
first-kind loop period and — with the `2πi` residue correction — every loop period of a form with at
worst simple poles off `S`, and which satisfy Riemann's two relations: isotropy of the period vectors
of holomorphic forms, and the bilinear relation at `P₀` up to a period.

The frame is the interface between the deep surface analysis and the algebraic normalization step: a
supplier produces it (from the pin's reciprocity, through the cell dissection), and everything after
it is linear algebra and bookkeeping. Its derived facts are separate theorems, not fields:

* `mem_periodLattice` — lattice membership is an integral combination of the frame's periods, by span
  induction on the definition of the lattice. It uses first-kind generation only, never finite
  generation, so it is not circular with converse Abel.
* `int_coordinates` — the coordinate form of that, for a point known to be in the lattice.

Real nondegeneracy of the period lattice is deliberately not here: it is an input of the supplier
(the maximum-modulus argument), not a consequence of the frame's fields.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Periods

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- Fixed-basepoint Riemann frame data for the normalization: `2g` loops avoiding `S` and `P₀`,
generation of first-kind and third-kind periods, isotropy, and the bilinear relation at `P₀` up to a
period. -/
structure RiemannFrameData (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) where
  g : ℕ
  hg : g = Module.finrank ℂ (FirstKind F)
  A : Fin g → Loop F
  B : Fin g → Loop F
  /-- the loops avoid the residue set and the base point -/
  avoids : ∀ j (t : unitInterval),
    (A j).2 t ∉ S ∧ (A j).2 t ≠ P₀ ∧ (B j).2 t ∉ S ∧ (B j).2 t ≠ P₀
  /-- first-kind generation: every loop period is an integral combination of the frame periods -/
  generationFirst : ∀ γ : Loop F, ∃ κ μ : Fin g → ℤ, ∀ z : FirstKind F,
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
  isotropic : ∀ z z' : FirstKind F,
    symplecticPair A B (z : Ω[F⁄ℂ]) (z' : Ω[F⁄ℂ]) = 0
  /-- Riemann's second relation at `P₀`, up to a period -/
  bilinear : ∀ (D : Divisor ℂ F), Divisor.degree D = 0 → ∀ η : Ω[F⁄ℂ], IsThirdKind η D →
    (∀ v, D v ≠ 0 → v ∈ S) →
      ∃ l ∈ periodLattice F, ∀ z : FirstKind F,
        symplecticPair A B (z : Ω[F⁄ℂ]) η =
          2 * Real.pi * Complex.I * (abelJacobi P₀ D z + l z)

/-- **Lattice coordinates from first-kind generation.** By span induction on the definition of the
period lattice; no finite generation, so it is not circular with converse Abel. -/
theorem RiemannFrameData.mem_periodLattice {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) (x : Module.Dual ℂ (FirstKind F)) :
    x ∈ periodLattice F ↔ ∃ a b : Fin frame.g → ℤ,
      x = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2 := by
  classical
  have hgen : ∀ γ : Loop F, ∃ a b : Fin frame.g → ℤ,
      periodAlong γ.2 = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2 := by
    intro γ
    obtain ⟨κ, μ, hκμ⟩ := frame.generationFirst γ
    exact ⟨κ, μ, by ext z; simpa [loopPeriod, periodAlong] using hκμ z⟩
  constructor
  · intro hx
    revert hx
    refine Submodule.span_induction (p := fun y _ => ∃ a b : Fin frame.g → ℤ,
      y = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2) ?_ ?_ ?_ ?_
    · rintro y ⟨γ, rfl⟩
      exact hgen γ
    · exact ⟨fun _ => 0, fun _ => 0, by simp⟩
    · rintro y y' _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
      have h1 : ∑ j, (a j + a' j) • periodAlong (frame.A j).2 =
          ∑ j, a j • periodAlong (frame.A j).2 +
            ∑ j, a' j • periodAlong (frame.A j).2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_smul _ _ _
      have h2 : ∑ j, (b j + b' j) • periodAlong (frame.B j).2 =
          ∑ j, b j • periodAlong (frame.B j).2 +
            ∑ j, b' j • periodAlong (frame.B j).2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_smul _ _ _
      exact ⟨fun j => a j + a' j, fun j => b j + b' j, by rw [h1, h2]; abel⟩
    · rintro n y _ ⟨a, b, rfl⟩
      have h1 : ∑ j, (n * a j) • periodAlong (frame.A j).2 =
          n • ∑ j, a j • periodAlong (frame.A j).2 := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
      have h2 : ∑ j, (n * b j) • periodAlong (frame.B j).2 =
          n • ∑ j, b j • periodAlong (frame.B j).2 := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
      exact ⟨fun j => n * a j, fun j => n * b j, by rw [h1, h2, smul_add]⟩
  · rintro ⟨a, b, rfl⟩
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨frame.A j, rfl⟩))
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨frame.B j, rfl⟩))

/-- Lattice elements read off as integral frame coordinates. -/
theorem RiemannFrameData.int_coordinates {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) {x : Module.Dual ℂ (FirstKind F)}
    (hx : x ∈ periodLattice F) :
    ∃ a b : Fin frame.g → ℤ,
      x = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2 :=
  (frame.mem_periodLattice x).mp hx

end AlgebraicCurve

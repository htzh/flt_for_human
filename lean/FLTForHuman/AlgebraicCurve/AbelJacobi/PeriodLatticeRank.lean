/-
# The rank of the period lattice

The period lattice of a one-variable function field over `ℂ` is a full lattice in the dual of the
first-kind differentials: it spans that space over `ℝ` and it is finitely generated and free over
`ℤ`.  Its `ℤ`-rank is therefore `2g`, twice the genus.

Both inequalities are elementary once the two ingredients are in hand.  From above, the lattice is
spanned over `ℤ` by the `2g` loop periods of a Riemann frame, so a `ℤ`-basis of the lattice sits
inside the image of a free `ℤ`-module of rank `2g`, and its rank is at most `2g`.  From below, a
`ℤ`-basis of the lattice spans it over `ℝ` as well, so those basis vectors span the whole dual
space; the rank of a real vector space spanned by `r` vectors is at most `r`, and it is exactly the
rank of the dual, which is twice the complex dimension.  The complex dimension is the genus
(`finite_and_finrank_regularDifferentials_eq_genus`).

No discreteness of the lattice is used, and none is available at this bundle: the two bounds are
enough because the lower one is a surjection onto the dual and the upper one counts the frame.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeFinite
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeReal
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- **The period lattice has rank `2g`.** -/
-- own: the reserve's rank row `(C₂)`; it has no pin node
theorem periodLattice_finrank :
    Module.finrank ℤ (periodLattice F) = 2 * genus ℂ F := by
  classical
  have hfinite : Module.Finite ℤ (periodLattice F) := periodLattice_finite
  have hfree : Module.Free ℤ (periodLattice F) := periodLattice_free
  obtain ⟨P₀⟩ : Nonempty (Place ℂ F) := inferInstance
  obtain ⟨frame⟩ := exists_riemannFrameData (F := F) P₀ (∅ : Finset (Place ℂ F))
  have hupper : Module.finrank ℤ (periodLattice F) ≤ 2 * Module.finrank ℂ (FirstKind F) := by
    set s : Finset (Module.Dual ℂ (FirstKind F)) :=
      Finset.univ.image (fun j => periodAlong (frame.A j).2) ∪
        Finset.univ.image (fun j => periodAlong (frame.B j).2) with hs
    have hspan : periodLattice F = Submodule.span ℤ (s : Set (Module.Dual ℂ (FirstKind F))) := by
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨a, b, rfl⟩ := (frame.mem_periodLattice x).mp hx
        refine Submodule.add_mem _ (Submodule.sum_mem _ (fun j _ => ?_))
          (Submodule.sum_mem _ (fun j _ => ?_))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hs]))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hs]))
      · rw [Submodule.span_le]
        intro x hx
        simp only [hs, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx
        obtain ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ := hx
        · exact Submodule.subset_span ⟨frame.A j, rfl⟩
        · exact Submodule.subset_span ⟨frame.B j, rfl⟩
    have hcard : Module.finrank ℤ (periodLattice F) ≤ s.card := by
      have hcomb : Submodule.span ℤ (s : Set (Module.Dual ℂ (FirstKind F))) =
          LinearMap.range (Finsupp.linearCombination ℤ
            (Subtype.val : ↥(s : Set (Module.Dual ℂ (FirstKind F))) →
              Module.Dual ℂ (FirstKind F))) :=
        Finsupp.span_eq_range_linearCombination _ _
      rw [hspan, hcomb]
      refine (LinearMap.finrank_range_le (R := ℤ)
        (Finsupp.linearCombination ℤ
          (Subtype.val : ↥(s : Set (Module.Dual ℂ (FirstKind F))) →
            Module.Dual ℂ (FirstKind F)))).trans ?_
      rw [Module.finrank_finsupp_self]
      simp
    have hframeCard : s.card ≤ 2 * frame.g := by
      have hA : (Finset.univ.image (fun j => periodAlong (frame.A j).2)).card ≤ frame.g :=
        Finset.card_image_le.trans (by simp)
      have hB : (Finset.univ.image (fun j => periodAlong (frame.B j).2)).card ≤ frame.g :=
        Finset.card_image_le.trans (by simp)
      rw [hs]
      calc (Finset.univ.image (fun j => periodAlong (frame.A j).2) ∪
              Finset.univ.image (fun j => periodAlong (frame.B j).2)).card
          ≤ (Finset.univ.image (fun j => periodAlong (frame.A j).2)).card +
            (Finset.univ.image (fun j => periodAlong (frame.B j).2)).card :=
            Finset.card_union_le _ _
        _ ≤ frame.g + frame.g := add_le_add hA hB
        _ = 2 * frame.g := by ring
    rw [show (2 : ℕ) * Module.finrank ℂ (FirstKind F) = 2 * frame.g from by rw [frame.hg]]
    exact hcard.trans hframeCard
  have hlower : 2 * Module.finrank ℂ (FirstKind F) ≤ Module.finrank ℤ (periodLattice F) := by
    let b := Module.finBasis ℤ (periodLattice F)
    let g : Fin (Module.finrank ℤ (periodLattice F)) → Module.Dual ℂ (FirstKind F) :=
      fun i => (b i : Module.Dual ℂ (FirstKind F))
    have hspans : periodLattice F = Submodule.span ℤ (Set.range g) := by
      have hmap : Submodule.map (periodLattice F).subtype (Submodule.span ℤ (Set.range b)) =
          Submodule.span ℤ (Set.range g) := by
        rw [Submodule.map_span]
        congr 1
        ext x
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨b i, ⟨i, rfl⟩, rfl⟩
      rw [b.span_eq, Submodule.map_top, Submodule.range_subtype] at hmap
      exact hmap
    have hreal : Submodule.span ℝ (Set.range g) = ⊤ := by
      rw [← Submodule.span_span_of_tower (R := ℤ) (S := ℝ), ← hspans, periodLattice_realSpan]
    have hrank := finrank_range_le_card (R := ℝ) g
    rw [Set.finrank, hreal, finrank_top, Fintype.card_fin, finrank_real_of_complex,
      Subspace.dual_finrank_eq] at hrank
    exact hrank
  rw [le_antisymm hupper hlower,
    (finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := F)).2]

end AlgebraicCurve

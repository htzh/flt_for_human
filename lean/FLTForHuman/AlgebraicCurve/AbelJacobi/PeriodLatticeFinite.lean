/-
The period lattice is finitely generated, hence free.

The lattice is the `ℤ`-span of the periods of loops.  A Riemann frame presents it: its `2g` loop
periods already span every loop period integrally (`RiemannFrameData.mem_periodLattice`), so the
lattice is the span of a finite set of functionals and is finitely generated as a `ℤ`-module.

Both rows are premise-free beyond the curve datum `IsFunctionField ℂ F`: the frame is supplied by
`exists_riemannFrameData` at any base point and empty avoidance set, and its index is the genus, so
no finite generation of the lattice is assumed.  Finiteness is what the torsion count needs; freeness
follows because a finitely generated torsion-free module over a principal ideal domain is free, the
lattice being a submodule of the `ℂ`-vector space of first-kind functionals.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.FrameExistence

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- **The period lattice is finitely generated.**  At a Riemann frame the lattice is the `ℤ`-span of
the `2g` frame periods, a finite set of functionals; no rank equation is used. -/
theorem periodLattice_finite : Module.Finite ℤ (periodLattice F) := by
  classical
  obtain ⟨P₀⟩ : Nonempty (Place ℂ F) := inferInstance
  obtain ⟨frame⟩ := exists_riemannFrameData (F := F) P₀ (∅ : Finset (Place ℂ F))
  refine Module.Finite.iff_fg.mpr
    ⟨Finset.univ.image (fun j => periodAlong (frame.A j).2) ∪
      Finset.univ.image (fun j => periodAlong (frame.B j).2), ?_⟩
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact Submodule.subset_span ⟨frame.A j, rfl⟩
    · exact Submodule.subset_span ⟨frame.B j, rfl⟩
  · intro x hx
    obtain ⟨a, b, rfl⟩ := (frame.mem_periodLattice x).mp hx
    refine Submodule.add_mem _ (Submodule.sum_mem _ (fun j _ => ?_))
      (Submodule.sum_mem _ (fun j _ => ?_))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **The period lattice is free.**  A finitely generated module over the principal ideal domain
`ℤ` is free as soon as it is torsion-free, and the lattice is a submodule of a `ℂ`-vector space. -/
theorem periodLattice_free : Module.Free ℤ (periodLattice F) := by
  have : Module.Finite ℤ (periodLattice F) := periodLattice_finite
  exact Module.free_iff_isTorsionFree.mpr inferInstance

end AlgebraicCurve

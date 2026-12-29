/-
The period lattice is a real lattice.

The period lattice is the `ℤ`-span of the periods of loops in the dual of the first-kind
differentials.  Presented in the coordinates of a basis of those differentials it is the ported
coordinate period lattice, and the ported maximum-modulus theorem says that coordinate lattice spans
the coordinate space over `ℝ`.  Both facts transfer here: the coordinate map is `ℂ`-linear, hence
`ℝ`-linear, and injective, so real spanning on the coordinate side gives real spanning on the
basis-free side.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeSpan
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Periods

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- The first-kind differentials are finite dimensional. -/
instance instModuleFiniteFirstKind : Module.Finite ℂ (FirstKind F) :=
  (finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := F)).1

/-- A basis of the first-kind differentials; its index is the frame's `g`.  `Module.Free` holds over
a field, so `Module.finBasis` applies. -/
noncomputable def firstKindBasis :
    Module.Basis (Fin (Module.finrank ℂ (FirstKind F))) ℂ (FirstKind F) :=
  Module.finBasis ℂ (FirstKind F)

/-- The coordinates of a dual element in a basis. -/
def coordinatesOfBasis {n : ℕ} (b : Module.Basis (Fin n) ℂ (FirstKind F)) :
    Module.Dual ℂ (FirstKind F) →ₗ[ℤ] (Fin n → ℂ) where
  toFun u := fun i => u (b i)
  map_add' u w := by funext i; simp
  map_smul' m u := by funext i; simp

/-- The period lattice in the coordinates of a basis is the ported coordinate period lattice: both
are the `ℤ`-span of the loop periods, and the coordinate map sends `periodAlong γ` to
`fun i => pathIntegral (b i) γ`.  (`Submodule.map_span` plus the set equality.) -/
theorem map_coordinates_periodLattice {n : ℕ} (b : Module.Basis (Fin n) ℂ (FirstKind F)) :
    Submodule.map (coordinatesOfBasis b) (periodLattice F)
      = pathPeriodLattice (fun j => (b j : Ω[F⁄ℂ])) := by
  classical
  have hset : (coordinatesOfBasis b) '' (Set.range fun γ : Loop F => periodAlong γ.2)
      = {u : Fin n → ℂ | ∃ (P : Place ℂ F) (γ : Path P P),
          u = fun i => pathIntegral ((fun j => (b j : Ω[F⁄ℂ])) i) γ} := by
    ext u
    constructor
    · rintro ⟨v, ⟨γ, rfl⟩, rfl⟩
      exact ⟨γ.1, γ.2, rfl⟩
    · rintro ⟨P, γ, rfl⟩
      exact ⟨periodAlong γ, ⟨⟨P, γ⟩, rfl⟩, rfl⟩
  rw [periodLattice, pathPeriodLattice, Submodule.map_span, hset]

/-- **Real nondegeneracy of the period lattice**, basis-free, from the ported coordinate theorem.
Route: (1) `map_coordinates_periodLattice`; (2) the coordinate map extends to a `ℂ`-linear
*equivalence* `Dual ℂ (FirstKind F) ≃ₗ[ℂ] (Fin n → ℂ)` (`fun u i => u (b i)`), hence is `ℝ`-linear
after restriction of scalars, so `span ℝ` commutes with its image (`Submodule.map_span`); (3)
`span_real_pathPeriodLattice_eq_top` gives `⊤` on the coordinate side, and the equivalence reflects it.
-/
theorem periodLattice_realSpan :
    Submodule.span ℝ ((periodLattice F : Set (Module.Dual ℂ (FirstKind F)))) = ⊤ := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℂ (FirstKind F))) ℂ (FirstKind F) :=
    firstKindBasis (F := F)
  let e : Module.Dual ℂ (FirstKind F) →ₗ[ℂ]
      (Fin (Module.finrank ℂ (FirstKind F)) → ℂ) :=
    { toFun := fun u => fun i => u (b i)
      map_add' := fun u v => by funext i; simp
      map_smul' := fun c u => by funext i; simp }
  have hinj : Function.Injective e := by
    intro u v huv
    have h0 : u - v = 0 := by
      refine Module.Basis.ext b (f₁ := u - v) (f₂ := 0) fun i => ?_
      have hi : u (b i) = v (b i) := congrFun huv i
      simpa using sub_eq_zero.mpr hi
    exact sub_eq_zero.mp h0
  have hcoord : ⇑(e.restrictScalars ℝ) = ⇑(coordinatesOfBasis b) := rfl
  have hset : (coordinatesOfBasis b) '' (periodLattice F : Set (Module.Dual ℂ (FirstKind F)))
      = (pathPeriodLattice (fun j => (b j : Ω[F⁄ℂ])) :
          Set (Fin (Module.finrank ℂ (FirstKind F)) → ℂ)) := by
    rw [← map_coordinates_periodLattice b]
    rfl
  have hspan := AlgebraicCurve.span_real_pathPeriodLattice_eq_top F
    (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) (chartsRead F) b
  have hmap : Submodule.map (e.restrictScalars ℝ)
      (Submodule.span ℝ ((periodLattice F : Set (Module.Dual ℂ (FirstKind F))))) = ⊤ := by
    rw [Submodule.map_span, hcoord, hset]
    exact hspan
  refine top_le_iff.mp ?_
  intro x _
  have hx : e x ∈ Submodule.map (e.restrictScalars ℝ)
      (Submodule.span ℝ ((periodLattice F : Set (Module.Dual ℂ (FirstKind F))))) := by
    rw [hmap]
    exact Submodule.mem_top
  obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp hx
  have hyx : y = x := hinj hye
  rw [hyx] at hy
  exact hy

end AlgebraicCurve

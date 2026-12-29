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

The frame's vocabulary — loops, loop periods, the residue coefficient, the third-kind-off
predicate, and the symplectic pairing of loop periods — is homed with the port, in
`FLTForHuman/AlgebraicCurve/AbelJacobi/Periods.lean`, together with the path integral's reversal
identity. So is the frame itself, `RiemannFrameData P₀ S`, with its two derived facts: lattice
membership as an integral combination (`RiemannFrameData.mem_periodLattice`, by span induction from
first-kind generation, with no use of the circular finite-generation row) and the coordinate form of
that (`RiemannFrameData.int_coordinates`).

The frame's existence, the spanning of the dual, the injectivity of the period map and the real
nondegeneracy of the lattice are proved with the port, on the constructed surface. What this module
keeps is the base-point-change adapter: moving the base point moves the Abel-Jacobi functional by a
period, which is what a supplier whose frame sits at a different base point needs.
-/
module

public import Reserve.AbelJacobi.Uniformization
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Frame
public import FLTForHuman.AlgebraicCurve.AbelJacobi.FrameExistence
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Periods
public import FLTForHuman.AlgebraicCurve.Place.PathConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve KaehlerDifferential
open Filter
open scoped Manifold ContDiff MatrixGroups Topology

namespace AbelJacobi

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- **Basepoint change.** For a divisor of degree zero, moving the base point changes the
Abel–Jacobi functional by a period: the difference of the two chosen paths to a place is a path from
one base point to the other, and the coefficients sum to the degree. This is the adapter the
fixed-basepoint bilinear relation needs when a supplier produces its frame at a different base
point. -/
theorem abelJacobi_sub_basepoint (P₀ P₀' : Place ℂ F)
    (D : Divisor ℂ F) (hD : Divisor.degree D = 0) :
    abelJacobi P₀' D - abelJacobi P₀ D ∈ periodLattice F := by
  classical
  -- the chosen paths: a path between the base points, and one from each base point to each place
  let σ : Path P₀' P₀ := Classical.choice (PathConnectedSpace.joined P₀' P₀)
  let p' : (v : Place ℂ F) → Path P₀' v :=
    fun v => Classical.choice (PathConnectedSpace.joined P₀' v)
  let p : (v : Place ℂ F) → Path P₀ v :=
    fun v => Classical.choice (PathConnectedSpace.joined P₀ v)
  -- the loop at `P₀'` left over at `v`
  let lp : (v : Place ℂ F) → Path P₀' P₀' :=
    fun v => ((p' v).trans (p v).symm).trans σ.symm
  have hP' : ∀ v : Place ℂ F, abelJacobiPoint P₀' v = periodAlong (p' v) := by
    intro v
    congr 1
  have hP : ∀ v : Place ℂ F, abelJacobiPoint P₀ v = periodAlong (p v) := by
    intro v
    congr 1
  -- the pointwise identity: the two choices of path differ by the path `σ` plus a loop at `P₀'`
  have hkey : ∀ v : Place ℂ F,
      abelJacobiPoint P₀' v - abelJacobiPoint P₀ v = periodAlong σ + periodAlong (lp v) := by
    intro v
    rw [hP' v, hP v]
    ext z
    change pathIntegral (z : Ω[F⁄ℂ]) (p' v) - pathIntegral (z : Ω[F⁄ℂ]) (p v) =
      pathIntegral (z : Ω[F⁄ℂ]) σ + pathIntegral (z : Ω[F⁄ℂ]) (lp v)
    have hr : ∀ (A B : Place ℂ F) (γ : Path A B) (t : unitInterval),
        0 ≤ (γ t).ordDifferential (z : Ω[F⁄ℂ]) :=
      fun A B γ t => ordDifferential_nonneg_of_mem_regularDifferentials z.2 (γ t)
    have h1 : pathIntegral (z : Ω[F⁄ℂ]) ((p' v).trans (p v).symm)
        = pathIntegral (z : Ω[F⁄ℂ]) (p' v) + pathIntegral (z : Ω[F⁄ℂ]) (p v).symm :=
      pathIntegral_trans (z : Ω[F⁄ℂ]) (p' v) (p v).symm (hr _ _ _) (hr _ _ _)
    have h2 : pathIntegral (z : Ω[F⁄ℂ]) (p v).symm = -pathIntegral (z : Ω[F⁄ℂ]) (p v) :=
      CellPeriods.pathIntegral_symm (z : Ω[F⁄ℂ]) (p v)
    have h3 : pathIntegral (z : Ω[F⁄ℂ]) (lp v)
        = pathIntegral (z : Ω[F⁄ℂ]) ((p' v).trans (p v).symm)
          + pathIntegral (z : Ω[F⁄ℂ]) σ.symm :=
      pathIntegral_trans (z : Ω[F⁄ℂ]) ((p' v).trans (p v).symm) σ.symm (hr _ _ _) (hr _ _ _)
    have h4 : pathIntegral (z : Ω[F⁄ℂ]) σ.symm = -pathIntegral (z : Ω[F⁄ℂ]) σ :=
      CellPeriods.pathIntegral_symm (z : Ω[F⁄ℂ]) σ
    rw [h2] at h1
    rw [h4] at h3
    rw [h1] at h3
    rw [h3]
    abel
  -- the degree, as the sum of the coefficients
  let degHom : Divisor ℂ F →+ ℤ :=
    Finsupp.liftAddHom fun _ : Place ℂ F => AddMonoidHom.id ℤ
  have hdeg_single : ∀ (v : Place ℂ F) (n : ℤ), degHom (Finsupp.single v n) = n := by
    intro v n
    simp [degHom]
  have hdeg : ∀ E : Divisor ℂ F, degHom E = Divisor.degree E := by
    intro E
    refine Finsupp.induction E ?_ ?_
    · simp [degHom]
    · intro a b f _ _ ih
      rw [map_add, map_add, hdeg_single, ih, Divisor.degree_single]
      have hd : (a.deg : ℤ) = 1 := by
        simp [IsCurveOver.deg_eq_one_of_isAlgClosed a]
      rw [hd, mul_one]
  -- the part carried by the path between the base points, and the part carried by the loops
  let Φ : Divisor ℂ F →+ Module.Dual ℂ (FirstKind F) :=
    (zmultiplesHom (Module.Dual ℂ (FirstKind F)) (periodAlong σ)).comp degHom
  let Ψ : Divisor ℂ F →+ Module.Dual ℂ (FirstKind F) :=
    Finsupp.liftAddHom fun v : Place ℂ F => zmultiplesHom _ (periodAlong (lp v))
  have hΦsingle : ∀ (v : Place ℂ F) (n : ℤ), Φ (Finsupp.single v n) = n • periodAlong σ := by
    intro v n
    show zmultiplesHom (Module.Dual ℂ (FirstKind F)) (periodAlong σ) (degHom _) =
      n • periodAlong σ
    rw [hdeg_single]
    simp
  have hΨsingle : ∀ (v : Place ℂ F) (n : ℤ),
      Ψ (Finsupp.single v n) = n • periodAlong (lp v) := by
    intro v n
    simp [Ψ]
  have hEq : ∀ E : Divisor ℂ F, abelJacobi P₀' E - abelJacobi P₀ E = Φ E + Ψ E := by
    intro E
    refine Finsupp.induction E ?_ ?_
    · simp [Φ, Ψ]
    · intro a b f _ _ ih
      have hA' : abelJacobi P₀' (Finsupp.single a b) = b • abelJacobiPoint P₀' a := by
        simp [abelJacobi]
      have hB' : abelJacobi P₀ (Finsupp.single a b) = b • abelJacobiPoint P₀ a := by
        simp [abelJacobi]
      have hL : abelJacobi P₀' (Finsupp.single a b + f) -
            abelJacobi P₀ (Finsupp.single a b + f)
          = b • (abelJacobiPoint P₀' a - abelJacobiPoint P₀ a)
            + (abelJacobi P₀' f - abelJacobi P₀ f) := by
        rw [map_add, map_add, hA', hB', smul_sub]
        abel
      have hR : Φ (Finsupp.single a b + f) + Ψ (Finsupp.single a b + f)
          = b • (periodAlong σ + periodAlong (lp a)) + (Φ f + Ψ f) := by
        rw [map_add, map_add, hΦsingle, hΨsingle, smul_add]
        abel
      rw [hL, hR, hkey a, ih]
  have hΦzero : Φ D = 0 := by
    show zmultiplesHom (Module.Dual ℂ (FirstKind F)) (periodAlong σ) (degHom D) = 0
    rw [hdeg, hD]
    simp
  have hΨmem : ∀ E : Divisor ℂ F, Ψ E ∈ periodLattice F := by
    intro E
    refine Finsupp.induction E ?_ ?_
    · simp [Ψ]
    · intro a b f _ _ ih
      rw [map_add, hΨsingle]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨P₀', lp a⟩, rfl⟩)) ih
  rw [hEq D, hΦzero, zero_add]
  exact hΨmem D

end AbelJacobi

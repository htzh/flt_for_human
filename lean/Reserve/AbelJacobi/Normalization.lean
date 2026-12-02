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
identity.

This is a declaration of missing mathematics, not a ported node: the frame's existence is the single
`sorry`, no `spec-pin` wire is attached, and it must not be read as marking a pin row ported. The
consequences of that existence are proved here, not assumed: lattice membership as an integral
combination (`RiemannFrameData.mem_periodLattice`, by span induction from first-kind generation, with no
use of the circular finite-generation row), spanning of the dual (`RiemannFrameData.span_dual`, from generation and real
nondegeneracy of the lattice), injectivity of the period map, and the base-point-change adapter. The
real nondegeneracy itself is the separate statement `periodLattice_realSpan` of `Uniformization.lean`.
-/
import Reserve.AbelJacobi.Uniformization
import FLTForHuman.AlgebraicCurve.AbelJacobi.Periods
import FLTForHuman.AlgebraicCurve.Place.PathConnected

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
        ∑ j, b j • periodAlong (frame.B j).2 := by
  classical
  -- first-kind generation, read as a decomposition of each loop period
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
      Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2)) = ⊤ := by
  classical
  set G : Set (Module.Dual ℂ (FirstKind ℂ F)) :=
    Set.range (fun j : Fin frame.g => periodAlong (frame.A j).2) ∪
      Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2) with hG
  have hAmem : ∀ j : Fin frame.g, periodAlong (frame.A j).2 ∈ G := fun j => Or.inl ⟨j, rfl⟩
  have hBmem : ∀ j : Fin frame.g, periodAlong (frame.B j).2 ∈ G := fun j => Or.inr ⟨j, rfl⟩
  have hle : (periodLattice F : Set (Module.Dual ℂ (FirstKind ℂ F))) ⊆
      (Submodule.span ℂ G : Set (Module.Dual ℂ (FirstKind ℂ F))) := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := (frame.mem_periodLattice x).mp hx
    have hA' : (∑ j, a j • periodAlong (frame.A j).2)
        = ∑ j, (a j : ℂ) • periodAlong (frame.A j).2 :=
      Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul (R := ℂ) (a j) _).symm
    have hB' : (∑ j, b j • periodAlong (frame.B j).2)
        = ∑ j, (b j : ℂ) • periodAlong (frame.B j).2 :=
      Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul (R := ℂ) (b j) _).symm
    rw [hA', hB']
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hAmem j)))
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hBmem j)))
  have htop : (⊤ : Submodule ℝ (Module.Dual ℂ (FirstKind ℂ F))) ≤
      Submodule.restrictScalars ℝ (Submodule.span ℂ G) := by
    rw [← periodLattice_realSpan]
    exact Submodule.span_le.mpr hle
  refine top_le_iff.mp ?_
  intro x _
  exact htop Submodule.mem_top

/-- The period map of the frame is injective, from `span_dual`: a first-kind form whose frame periods
all vanish vanishes. -/
theorem RiemannFrameData.periodMap_injective {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) {z : FirstKind ℂ F}
    (hA : ∀ j, periodAlong (frame.A j).2 z = 0)
    (hB : ∀ j, periodAlong (frame.B j).2 z = 0) : z = 0 := by
  have hz : z ∈ (⊤ : Submodule ℂ (Module.Dual ℂ (FirstKind ℂ F))).dualCoannihilator := by
    rw [← frame.span_dual, Submodule.mem_dualCoannihilator]
    intro φ hφ
    refine Submodule.span_induction (R := ℂ) (s := Set.range (fun j : Fin frame.g =>
      periodAlong (frame.A j).2) ∪ Set.range (fun j : Fin frame.g =>
        periodAlong (frame.B j).2)) (p := fun ψ _ => ψ z = 0) ?_ ?_ ?_ ?_ hφ
    · rintro ψ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact hA j
      · exact hB j
    · simp
    · intro ψ ψ' _ _ hψ hψ'
      simp [hψ, hψ']
    · intro c ψ _ hψ
      simp [hψ]
  rw [Submodule.dualCoannihilator_top] at hz
  simpa using hz

/-- **Basepoint change.** For a divisor of degree zero, moving the base point changes the
Abel–Jacobi functional by a period: the difference of the two chosen paths to a place is a path from
one base point to the other, and the coefficients sum to the degree. This is the adapter the
fixed-basepoint bilinear relation needs when a supplier produces its frame at a different base
point. -/
theorem abelJacobi_sub_basepoint [PathConnectedSpace (Place ℂ F)] (P₀ P₀' : Place ℂ F)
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
    have hj : Nonempty (Path P₀' v) := PathConnectedSpace.joined P₀' v
    show (if h : Nonempty (Path P₀' v) then periodAlong (Classical.choice h) else 0) =
      periodAlong (p' v)
    rw [dite_eq_left hj]
  have hP : ∀ v : Place ℂ F, abelJacobiPoint P₀ v = periodAlong (p v) := by
    intro v
    have hj : Nonempty (Path P₀ v) := PathConnectedSpace.joined P₀ v
    show (if h : Nonempty (Path P₀ v) then periodAlong (Classical.choice h) else 0) =
      periodAlong (p v)
    rw [dite_eq_left hj]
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
  let Φ : Divisor ℂ F →+ Module.Dual ℂ (FirstKind ℂ F) :=
    (zmultiplesHom (Module.Dual ℂ (FirstKind ℂ F)) (periodAlong σ)).comp degHom
  let Ψ : Divisor ℂ F →+ Module.Dual ℂ (FirstKind ℂ F) :=
    Finsupp.liftAddHom fun v : Place ℂ F => zmultiplesHom _ (periodAlong (lp v))
  have hΦsingle : ∀ (v : Place ℂ F) (n : ℤ), Φ (Finsupp.single v n) = n • periodAlong σ := by
    intro v n
    show zmultiplesHom (Module.Dual ℂ (FirstKind ℂ F)) (periodAlong σ) (degHom _) =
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
    show zmultiplesHom (Module.Dual ℂ (FirstKind ℂ F)) (periodAlong σ) (degHom D) = 0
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

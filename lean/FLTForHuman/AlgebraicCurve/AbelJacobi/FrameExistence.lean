/-
The Riemann frame exists.

A frame is the interface between the surface analysis and the algebraic normalization step; this
module produces one, and derives the two facts that make it usable.  The supplier is the pin's
reciprocity, ported as `exists_loops_pathIntegral_reciprocity`: its five clauses are the frame's five
fields, the index being a basis of the first-kind differentials.

* the loops and their avoidance are the reciprocity's first clause;
* first-kind and third-kind generation are its second and third clauses — `periodAlong`, `loopPeriod`
  and `residue` unfold to the integrals and residue readings those clauses state;
* isotropy is its fourth clause;
* the bilinear relation is its fifth, stated in the coordinates of the basis.  The conversion to the
  functional statement puts the reciprocity's integral correction into the period lattice by
  `Submodule.subset_span` — no finite generation, hence no circularity with converse Abel — and
  extends off the basis by linearity.

The derived package: `span_dual` and `periodMap_injective` from first-kind generation and real
nondegeneracy of the lattice, the latter transferred from the ported coordinate theorem through the
coordinate map of a basis (`periodLattice_realSpan`); and `exists_frame_coordinates`, the end-to-end
use of the frame.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Frame
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeReal
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Reciprocity
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-! ## Part A — the existence theorem -/

/-- The coordinate Abel–Jacobi vector and the functional agree on a basis element.  `abelJacobiVec`
branches on `Nonempty (Path P₀ P)` and takes `Classical.choice`; `abelJacobiPoint` takes the path from
`Place.nonempty_path`.  The `if` is discharged by `dite_eq_left` (the `Nonempty` is inhabited) and the
two choices agree because `Nonempty` is a proposition, so its proofs are equal. -/
theorem abelJacobiDiv_apply_basis {n : ℕ} (b : Module.Basis (Fin n) ℂ (FirstKind F))
    (P₀ : Place ℂ F) (D : Divisor ℂ F) (i : Fin n) :
    abelJacobiDiv (fun j => (b j : Ω[F⁄ℂ])) P₀ D i = abelJacobi P₀ D (b i) := by
  classical
  set bvec : Fin n → Ω[F⁄ℂ] := fun j => (b j : Ω[F⁄ℂ]) with hbvec
  have hvec : ∀ v : Place ℂ F,
      abelJacobiVec bvec P₀ v = fun j => abelJacobiPoint P₀ v (b j) := by
    intro v
    funext j
    rw [abelJacobiVec_def, dite_eq_left (Place.nonempty_path P₀ v)]
    rfl
  rw [abelJacobiDiv_apply, abelJacobi, Finsupp.liftAddHom_apply]
  simp only [Finsupp.sum, Finset.sum_apply, hvec, Pi.smul_apply, zmultiplesHom_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]

/-- **Step E.** Every base point and finite avoidance set carries a Riemann frame. -/
theorem exists_riemannFrameData (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) :
    Nonempty (RiemannFrameData P₀ S) := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℂ (FirstKind F))) ℂ (FirstKind F) :=
    firstKindBasis (F := F)
  obtain ⟨Pα, Pβ, α, β, hav, hgen1, hgen3, hiso, hbil⟩ :=
    exists_loops_pathIntegral_reciprocity F
      (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) (chartsRead F)
      b P₀ S
  refine ⟨{ g := Module.finrank ℂ (FirstKind F)
            hg := rfl
            A := fun j => ⟨Pα j, α j⟩
            B := fun j => ⟨Pβ j, β j⟩
            avoids := hav
            generationFirst := by
              intro γ
              obtain ⟨κ, μ, hκμ⟩ := hgen1 γ.1 γ.2
              exact ⟨κ, μ, fun z => by
                simpa [loopPeriod, periodAlong, Finset.sum_add_distrib]
                  using hκμ (z : Ω[F⁄ℂ]) z.2⟩
            generationThird := by
              intro γ hγ
              obtain ⟨κ, μ, w, hκμw⟩ := hgen3 γ.1 γ.2 hγ
              exact ⟨κ, μ, w, fun η hη => by
                simpa [IsThirdKindOff, residue, loopPeriod, periodAlong, Finset.sum_add_distrib]
                  using hκμw η hη.1 hη.2⟩
            isotropic := by
              intro z z'
              simpa [symplecticPair, loopPeriod, periodAlong]
                using hiso (z : Ω[F⁄ℂ]) z.2 (z' : Ω[F⁄ℂ]) z'.2
            bilinear := by
              intro D _hD η hu hsupp
              obtain ⟨κ, μ, hκμ⟩ := hbil D η (fun v => (hu v).1) (fun v => (hu v).2) hsupp
              -- the residue-correcting period
              set l : Module.Dual ℂ (FirstKind F) :=
                (∑ j, (κ j : ℂ) • periodAlong (α j)) +
                  (∑ j, (μ j : ℂ) • periodAlong (β j)) with hl
              -- `l` is a lattice element: an integral combination of frame periods
              have hlmem : l ∈ periodLattice F := by
                rw [hl]
                refine Submodule.add_mem _ ?_ ?_
                · rw [show (∑ j, (κ j : ℂ) • periodAlong (α j))
                      = ∑ j, κ j • periodAlong (α j) from
                    Finset.sum_congr rfl fun j _ =>
                      Int.cast_smul_eq_zsmul ℂ (κ j) (periodAlong (α j))]
                  exact Submodule.sum_mem _ fun j _ =>
                    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨Pα j, α j⟩, rfl⟩)
                · rw [show (∑ j, (μ j : ℂ) • periodAlong (β j))
                      = ∑ j, μ j • periodAlong (β j) from
                    Finset.sum_congr rfl fun j _ =>
                      Int.cast_smul_eq_zsmul ℂ (μ j) (periodAlong (β j))]
                  exact Submodule.sum_mem _ fun j _ =>
                    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨Pβ j, β j⟩, rfl⟩)
              -- the two `ℂ`-linear functionals in `z`
              set ψ : Module.Dual ℂ (FirstKind F) :=
                (∑ j, pathIntegral η (β j) • periodAlong (α j)) -
                  (∑ j, pathIntegral η (α j) • periodAlong (β j)) with hψ
              set φ : Module.Dual ℂ (FirstKind F) :=
                (2 * Real.pi * Complex.I : ℂ) • (abelJacobi P₀ D + l) with hφ
              -- `periodAlong` is `pathIntegral` by definition
              have hpa : ∀ {P Q : Place ℂ F} (γ : Path P Q) (u : FirstKind F),
                  periodAlong γ u = pathIntegral (u : Ω[F⁄ℂ]) γ := fun γ u => rfl
              have hψ_apply : ∀ z : FirstKind F, ψ z =
                  symplecticPair (fun j => ⟨Pα j, α j⟩) (fun j => ⟨Pβ j, β j⟩)
                    (z : Ω[F⁄ℂ]) η := by
                intro z
                simp only [hψ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
                  symplecticPair, loopPeriod, hpa, smul_eq_mul]
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              -- `l` evaluated on a basis element is exactly the reciprocity correction
              have hl_apply : ∀ i, l (b i) =
                  ∑ j, ((κ j : ℂ) * pathIntegral ((b i : Ω[F⁄ℂ])) (α j) +
                    (μ j : ℂ) * pathIntegral ((b i : Ω[F⁄ℂ])) (β j)) := by
                intro i
                simp only [hl, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
                  hpa, smul_eq_mul]
                rw [← Finset.sum_add_distrib]
              have hkey : ∀ i, φ (b i) = ψ (b i) := by
                intro i
                simp only [hφ, LinearMap.smul_apply, LinearMap.add_apply, hψ_apply (b i),
                  symplecticPair, loopPeriod, hκμ i, abelJacobiDiv_apply_basis b P₀ D i,
                  hl_apply i, smul_eq_mul]
              have hφψ : φ = ψ := Module.Basis.ext b hkey
              refine ⟨l, hlmem, fun z => ?_⟩
              rw [← hψ_apply z, ← hφψ,
                show ((2 * Real.pi * Complex.I : ℂ) • (abelJacobi P₀ D + l)) z
                  = 2 * Real.pi * Complex.I * (abelJacobi P₀ D z + l z) from by
                    rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]] }⟩

/-! ## Part B — the derived package -/

/-- The frame's periods span the dual of the first-kind differentials, from first-kind generation and
real nondegeneracy. -/
theorem RiemannFrameData.span_dual {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) :
    Submodule.span ℂ (Set.range (fun j : Fin frame.g => periodAlong (frame.A j).2) ∪
      Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2)) = ⊤ := by
  classical
  set G : Set (Module.Dual ℂ (FirstKind F)) :=
    Set.range (fun j : Fin frame.g => periodAlong (frame.A j).2) ∪
      Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2) with hG
  have hAmem : ∀ j : Fin frame.g, periodAlong (frame.A j).2 ∈ G := fun j => Or.inl ⟨j, rfl⟩
  have hBmem : ∀ j : Fin frame.g, periodAlong (frame.B j).2 ∈ G := fun j => Or.inr ⟨j, rfl⟩
  have hle : (periodLattice F : Set (Module.Dual ℂ (FirstKind F))) ⊆
      (Submodule.span ℂ G : Set (Module.Dual ℂ (FirstKind F))) := by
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
  have htop : (⊤ : Submodule ℝ (Module.Dual ℂ (FirstKind F))) ≤
      Submodule.restrictScalars ℝ (Submodule.span ℂ G) := by
    rw [← periodLattice_realSpan]
    exact Submodule.span_le.mpr hle
  refine top_le_iff.mp ?_
  intro x _
  exact htop Submodule.mem_top

/-- The period map of the frame is injective: a first-kind form whose frame periods all vanish
vanishes. -/
theorem RiemannFrameData.periodMap_injective {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) {z : FirstKind F}
    (hA : ∀ j, periodAlong (frame.A j).2 z = 0)
    (hB : ∀ j, periodAlong (frame.B j).2 z = 0) : z = 0 := by
  have hz : z ∈ (⊤ : Submodule ℂ (Module.Dual ℂ (FirstKind F))).dualCoannihilator := by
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

/-! ## Part C — the smoke test -/

/-- The interface is usable from `hfg`: the frame exists and its lattice coordinates are read off. -/
theorem exists_frame_coordinates (P₀ : Place ℂ F) (S : Finset (Place ℂ F))
    {x : Module.Dual ℂ (FirstKind F)} (hx : x ∈ periodLattice F) :
    ∃ frame : RiemannFrameData P₀ S, ∃ a b : Fin frame.g → ℤ,
      x = ∑ j, a j • periodAlong (frame.A j).2 +
        ∑ j, b j • periodAlong (frame.B j).2 := by
  obtain ⟨frame⟩ := exists_riemannFrameData P₀ S
  exact ⟨frame, frame.int_coordinates hx⟩

/-- The period functional, evaluated: `periodAlong γ u` is the integral of `u` along `γ`.  Stated
because `periodAlong` must never be unfolded by `simp`: doing so exposes its structure literal. -/
theorem periodAlong_apply {P Q : Place ℂ F} (γ : Path P Q) (u : FirstKind F) :
    periodAlong γ u = pathIntegral (u : Ω[F⁄ℂ]) γ := rfl

end AlgebraicCurve

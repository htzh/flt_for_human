/-
Converse Abel: a degree-zero divisor whose Abel–Jacobi value is a period is principal.

The statements are transcribed from the pinned FLT proof (`anthropics/fermats-last-theorem`,
`aa2d8b3`); only the proof bodies are the port's.  Pin sources are wired below.

The engine is the exponentiation: for a divisor `D`, a form of order at worst `-1` whose residues
are the coefficients of `D`, and whose loop periods over loops that avoid the support of `D` are
integral multiples of `2πi`, there is a meromorphic function with divisor `D`.  It is ported as
`AlgebraicCurve.exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul`, and the chart
reading it exponentiates into a rational function is
`AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt`; the first row below is the pin's
assembly of the two.

The second row is the pin's coordinate criterion: a third-kind form for a degree-zero divisor `D`
exists (`exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero`), the normalization
`exists_regular_sub_period_mem_two_pi_I_mul` corrects it by a first-kind form until its periods
become integral multiples of `2πi`, and the engine applies to the corrected form.  The pin's
677-line correction row is not carried: that normalization is its uniform spelling, and the only
bookkeeping left is `isThirdKind_sub`, which says that subtracting a first-kind differential from a
third-kind form keeps the predicate.  The pin states this row at its own instance bundle — an
abstract topology, chart and manifold structure on the place space — because its proof is written in
that bundle; the port's normalization is stated on the surface the datum `IsFunctionField ℂ F`
fixes, so the row is stated there, the port's input bundle.

The third row is the coordinate criterion in the curve's own vocabulary, with the basis removed: a
degree-zero divisor whose Abel–Jacobi value is a period of the first-kind differentials is
principal.  The membership is the membership of the coordinate vector along a basis
(`abelJacobiDiv_apply_basis`), and the coordinate map of a basis is injective and sends the period
lattice onto the coordinate period lattice (`map_coordinates_periodLattice`).

spec-pin: Theorems/Thm_AlgebraicCurve_Divisor_isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Divisor_isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Divisor_isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Divisor_isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Exponentiation
public import FLTForHuman.AlgebraicCurve.AbelJacobi.FrameExistence
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Normalization
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeReal
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ThirdKindExistence
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlaceCalculus
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
public import FLTForHuman.AlgebraicCurve.Place.MeroAlgebraic
public import FLTForHuman.AlgebraicCurve.Place.OrdCalculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter
open scoped Manifold ContDiff Topology

/-- **Converse Abel, exponentiation form.** A divisor with a form of order at worst `-1` whose
residues are the coefficients of the divisor, and whose loop periods over loops that avoid the
support of the divisor are integral multiples of `2πi`, is principal: the exponential of the path
integral of the form is a meromorphic function with that divisor, and being meromorphic on the
projective line of places it is the chart reading of a rational function. -/
theorem AlgebraicCurve.Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (D : Divisor ℂ F) (θ : Ω[F⁄ℂ]) (hθ : ∀ v : Place ℂ F, -1 ≤ v.ordDifferential θ)
    (hres : ∀ v : Place ℂ F, Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) = (D v : ℂ))
    (hper : ∀ (P : Place ℂ F) (γ : Path P P), (∀ t, D (γ t) = 0) →
      ∃ m : ℤ, pathIntegral θ γ = 2 * Real.pi * Complex.I * m) :
    Divisor.IsPrincipal D := by
  obtain ⟨g, hg⟩ :=
    AlgebraicCurve.exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul F hfg hF D
      θ hθ hres hper
  obtain ⟨f, hf⟩ :=
    AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt F hfg hF g fun v => (hg v).1
  have hf0 : f ≠ 0 := by
    intro hf0
    obtain ⟨v⟩ := (inferInstance : Nonempty (Place ℂ F))
    have hzero : (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
        =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v)] 0 := by
      filter_upwards [hf v] with z hz
      rw [hz, hf0, Pi.zero_apply]
      exact Place.evalAt_zero _
    have htop : meromorphicOrderAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
        (extChartAt 𝓘(ℂ, ℂ) v v) = ⊤ :=
      (meromorphicOrderAt_eq_top_iff).2 hzero
    rw [(hg v).2] at htop
    exact WithTop.coe_ne_top htop
  refine ⟨f, hf0, fun v => ?_⟩
  have h1 := (hg v).2
  rw [meromorphicOrderAt_congr (hf v), (hF f hf0 v).2] at h1
  exact_mod_cast h1.symm

namespace AlgebraicCurve

namespace ConverseAbelProof

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- Subtracting a first-kind differential from a third-kind form for `D` keeps the third-kind
predicate: both clauses are carried over from the residue function, which is additive on forms of
order at least `-1` and vanishes on first-kind differentials. -/
private theorem isThirdKind_sub {D : Divisor ℂ F} {u z : Ω[F⁄ℂ]} (hu : IsThirdKind u D)
    (hz : z ∈ regularDifferentials ℂ F) : IsThirdKind (u - z) D := by
  have hgen : ∀ w : Place ℂ F, w.DCoordGenerates :=
    dCoordGenerates_of_isCurveOver (K := ℂ) (F := F)
  have hz0 : ∀ w : Place ℂ F, 0 ≤ w.ordDifferential z := fun w =>
    ordDifferential_nonneg_of_mem_regularDifferentials hz w
  have hz1 : ∀ w : Place ℂ F, -1 ≤ w.ordDifferential ((-1 : ℂ) • z) := fun w =>
    ThirdKindResidueDivisor.Place.neg_one_le_ordDifferential_smul w (-1)
      (le_trans (by norm_num) (hz0 w))
  intro v
  have hv : v.IsRational := Place.isRational_of_isCurveOver v
  rw [show u - z = u + (-1 : ℂ) • z by rw [neg_one_smul, sub_eq_add_neg]]
  have hu1 : -1 ≤ v.ordDifferential u := (hu v).1
  refine ⟨ThirdKindResidueDivisor.Place.neg_one_le_ordDifferential_add v hu1 (hz1 v), ?_⟩
  change ThirdKindResidueDivisor.Place.resAt v (u + (-1 : ℂ) • z) = (D v : ℂ)
  rw [ThirdKindResidueDivisor.Place.resAt_add v hv hu1 (hz1 v),
    ThirdKindResidueDivisor.Place.resAt_smul v hv (-1) (le_trans (by norm_num) (hz0 v)),
    ThirdKindResidueDivisor.Place.resAt_eq_zero_of_ordDifferential_nonneg v (hz0 v)]
  have hun : ThirdKindResidueDivisor.Place.resAt v u
      = v.evalAt (v.dCoordFn * v.differentialCoeff u) := rfl
  rw [hun, (hu v).2, mul_zero, add_zero]

end ConverseAbelProof

open ConverseAbelProof in
/-- **Converse Abel in the coordinates of a basis.** A degree-zero divisor whose Abel–Jacobi vector
is a period of the coordinate path lattice is principal: the third-kind form for the divisor is
corrected by a first-kind form until its periods become integral multiples of `2πi`, and the
exponential of the path integral of the correction is a rational function with that divisor. -/
-- own: the pin's coordinate row at the port's input bundle; its normalization is stated on the surface of `IsFunctionField ℂ F`
theorem Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice
    {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (D : Divisor ℂ F) (hD0 : Divisor.degree D = 0)
    (hD : abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D ∈
      pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ]))) :
    Divisor.IsPrincipal D := by
  classical
  obtain ⟨x, hx, hfd⟩ := IsFunctionField.exists_transcendental (K := ℂ) (F := F)
  obtain ⟨η, hη, hres⟩ :=
    exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero (K := ℂ) ⟨x, hx, hfd⟩ D hD0
  have hTK : IsThirdKind η D := fun v => ⟨hη v, hres v⟩
  have hinj : Function.Injective (coordinatesOfBasis b) := by
    intro p q hpq
    have h0 : p - q = 0 := by
      refine Module.Basis.ext b (f₁ := p - q) (f₂ := 0) fun i => ?_
      have hi : p (b i) = q (b i) := congrFun hpq i
      simpa using sub_eq_zero.mpr hi
    exact sub_eq_zero.mp h0
  have hcoord : coordinatesOfBasis b (abelJacobi P₀ D) =
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D := by
    funext i
    exact (abelJacobiDiv_apply_basis b P₀ D i).symm
  have hmem : abelJacobi P₀ D ∈ periodLattice F := by
    have hmap : coordinatesOfBasis b (abelJacobi P₀ D) ∈
        Submodule.map (coordinatesOfBasis b) (periodLattice F) := by
      rw [map_coordinates_periodLattice b, hcoord]
      exact hD
    obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp hmap
    exact (hinj hye).symm ▸ hy
  obtain ⟨z, hz, hper⟩ :=
    exists_regular_sub_period_mem_two_pi_I_mul P₀ D hD0 η hTK hmem
  have hsub : IsThirdKind (η - z) D := isThirdKind_sub hTK hz
  exact Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul F ⟨x, hx, hfd⟩ (chartsRead F) D
    (η - z) (fun v => (hsub v).1) (fun v => (hsub v).2) hper

/-- **(C₁) Converse Abel**, in the curve's own vocabulary: a degree-zero divisor whose Abel–Jacobi
value is a period of the first-kind differentials is principal. The membership is carried to the
coordinates of a basis, where the criterion is proved, and the coordinate map of that basis is
injective. -/
-- own: the basis-free spelling of the pin's coordinate row; it has no pin node
theorem isPrincipal_of_mem_periodLattice {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
    (P₀ : Place ℂ F) (D : Divisor ℂ F) (hD : Divisor.degree D = 0)
    (h : abelJacobi P₀ D ∈ periodLattice F) : Divisor.IsPrincipal D := by
  classical
  set b : Module.Basis (Fin (Module.finrank ℂ (FirstKind F))) ℂ (FirstKind F) := firstKindBasis
  have hcoord : coordinatesOfBasis b (abelJacobi P₀ D) =
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D := by
    funext i
    exact (abelJacobiDiv_apply_basis b P₀ D i).symm
  have hmap : abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D ∈
      pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
    rw [← hcoord, ← map_coordinates_periodLattice b]
    exact Submodule.mem_map_of_mem h
  exact Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice b P₀ D hD hmap

end AlgebraicCurve

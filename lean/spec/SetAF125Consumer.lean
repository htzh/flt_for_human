/-
SET-AF125's consumer zone: the set's rows composed with each other and with the ported layer they
were homed above.  Not wired (no `spec-pin:`); it is elaborated by hand:

  cd lean && lake env lean spec/SetAF125Consumer.lean     -- exit 0, no output

Zone 1 — `TateCurve.defectCoeff_eq_zero` (order N, the pin's consumer of SET-AF124's defect-line
layer) unconditionally puts the Tate point on the curve, through the q-series layer's
`TateCurve.equation_of_defectCoeff_eq_zero`.

Zone 2 — order M's decomposition of a cut vector into `rightConv` eigenvectors, fed one eigenvector at
a time into AF123's `mem_iSup_isCuspConstituent_of_mem_…_of_rightConv_eq_smul` and closed under the
finite sum: every cut vector lies in the `iSup` of the cusp constituents.  This is the composition the
`CuspidalConstituent` story exists for, and it spans three modules of three different sets.
-/
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutRightConvDecomposition
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutDerivBounds
import FLTForHuman.TateCurve.QShift
import FLTForHuman.TateCurve.SeriesIdentities
import FLTForHuman.ModularCurve.ModularPolynomialCyclicQuotient

set_option autoImplicit false

open scoped NNReal
open IsUltrametricDist

namespace SetAF125Consumer

open TateCurve

/-- Zone 1: the defect coefficients vanish identically (order N), so the point lies on the Tate
curve — the `q`-series dictionary of `TateCurve/SeriesIdentities.lean`, with no vanishing hypothesis
left to discharge. -/
example {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    pointY q u ^ 2 + pointX q u * pointY q u
      = pointX q u ^ 3 + a₄ q * pointX q u + a₆ q := by
  have hu1 : u ≠ 1 := by simpa using hu 0
  exact TateCurve.equation_of_defectCoeff_eq_zero hq0 hq hu0 hu hqu hqu'
    fun N hN => TateCurve.defectCoeff_eq_zero hu0 hu1 hN

open NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent

/-- Zone 2: order M's decomposition + AF123's membership criterion, summed over the finite family:
every vector of the cut is in the `iSup` of the cusp constituents. -/
example (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂) (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : φ ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys) :
    φ ∈ ⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
        (_ : IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V ∧
              V ⊓ archCutSubmodule F tys ≠ ⊥), V := by
  classical
  obtain ⟨f, hf, n, lam, hlam, ψ, hψ, hsum⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule
      F c u d₁ d₂ T hd hcov ξ N hN S tys Ψ φ hφ
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ =>
    AutomorphicForm.CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul
      F c u d₁ d₂ T hd hcov ξ N hN S tys Ψ f hf (lam i) (hlam i) (ψ i) (hψ i).1 (hψ i).2

end SetAF125Consumer

/-- Zone 3: order P's Galois-equivariant bijection, stripped of the equivariance — the cardinality
form of the cyclic-quotient root dictionary: as many cyclic subgroups of order `N` as roots of the
fibre at a transcendental `j`. -/
example (K : Type) [Field K] (N : ℕ) [NeZero N] (data : ModularCurve.ModularPolynomialData N)
    (k Ω : Type) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra k Ω]
    (hN : (N : k) ≠ 0) (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j)
    (hfull : Nat.card {P : (E.baseChange Ω).toAffine.Point // N • P = 0} = N ^ 2) :
    Nat.card {H : AddSubgroup (E.baseChange Ω).toAffine.Point // IsAddCyclic H ∧ Nat.card H = N}
      = Nat.card {y : Ω // (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom Ω)
          (algebraMap k Ω E.j))).IsRoot y} := by
  obtain ⟨Θ, -⟩ :=
    WeierstrassCurve.exists_equiv_addSubgroup_isAddCyclic_isRoot_modularPolynomial_of_transcendental_j
      K N data k Ω hN E hE hfull
  exact Nat.card_congr Θ

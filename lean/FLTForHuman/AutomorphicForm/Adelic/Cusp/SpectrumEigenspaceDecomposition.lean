/-
The eigenspace slice of the isotypic cut: eigenvectors, eigen-decomposition, and irreducibility.

Five rows that turn the compact operator of the cusp subcarrier into the spectral statements the
Deligne–Serre route reads:

* `CuspidalSpectrum.exists_slice_sub_mem_eigenspace_orthogonal` — for a continuous endomorphism `Tc`
  of the cusp subcarrier commuting with right convolution by `f` and an eigenvalue `μ`, the cut
  contains a genuine `rightConv`-eigenvector with eigenvalue `μ` whose subcarrier class is the
  orthogonal projection of a given cut vector onto the `μ`-eigenspace of `Tc`. The spectral theorem
  applied at the level of functions, not of classes.
* `CuspidalSpectrum.exists_le_iSup_rightConv_eq_smul_of_finiteDimensional` — a finite-dimensional
  subspace of the cut carried into itself by right convolution splits into finitely many
  eigen-submodules with nonzero eigenvalues.
* `CuspidalSpectrum.finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep`
  — a subspace of the `K`-finite cusp module whose subcarrier classes lie in an irreducible cusp
  subrepresentation, and which is invariant under a compact-open subgroup and archimedean-cut, is
  finite-dimensional. The input to the irreducibility argument.
* `CuspidalSpectrum.exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero` — at
  every nonzero subcarrier vector there is a flat archimedean-bi-finite factorizable test function
  whose right convolution is a compact symmetric operator not killing that vector.
* `CuspidalSpectrum.exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot`
  — a nonzero closed cuspidal subrepresentation contains the subcarrier class of a nonzero
  `K`-finite cusp vector.

## The rows

* `AutomorphicForm.CuspidalSpectrum.exists_slice_sub_mem_eigenspace_orthogonal` — 364 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.exists_le_iSup_rightConv_eq_smul_of_finiteDimensional` — 188 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep` — 172 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero` — 69 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot` — 115 pin `S_` lines.

The last two are a pair: the compact operator is produced at a vector, and a nonzero closed
subrepresentation then owns a `K`-finite vector, so the finite-dimensionality row applies to it.
The decomposition row carries the order's one engine, `exists_eigen_family`: the spectral theorem
for a symmetric endomorphism of a finite-dimensional inner product space on an invariant subspace,
with real eigenvalues. The other rows are single proof bodies: the eigen-slice row projects onto
the `μ`-eigenspace and splits off its orthogonal complement through the high part of the spectrum,
and the finite-dimensionality row runs the kernel/high-part dichotomy on an injective compact image.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_slice_sub_mem_eigenspace_orthogonal.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_le_iSup_rightConv_eq_smul_of_finiteDimensional.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot.lean>

spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_slice_sub_mem_eigenspace_orthogonal.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_slice_sub_mem_eigenspace_orthogonal.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_le_iSup_rightConv_eq_smul_of_finiteDimensional.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_le_iSup_rightConv_eq_smul_of_finiteDimensional.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot.lean
-/
module

public import FLTForHuman.Analysis.InnerProductSpace.HighPart
public import FLTForHuman.AutomorphicForm.Adelic.ArchApproximation
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ArchTypeSpan
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentIntersection
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentSpine
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.IrreducibleSpine
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.LevelSphericalTestFn
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.RightConvSubmoduleStability
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumApproximation
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumConvAction
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumDensity
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvSupBound
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSiegelSetAmple
public import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant
public import FLTForHuman.RepTheory.LocalLanglands.HeckeCosetSystem

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.SiegelVolume
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

-- the frozen statement keeps `hd` and `hcov`, which this proof does not use
set_option linter.unusedVariables false in
-- AutomorphicForm_CuspidalSpectrum_exists_slice_sub_mem_eigenspace_orthogonal
theorem AutomorphicForm.CuspidalSpectrum.exists_slice_sub_mem_eigenspace_orthogonal
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ)
    (x : AdelicGL2 (𝓞 F) F → ℂ)
    (hxi : x ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (σ : ℝ) (hσ : HasModulus F ξ σ) (hxm : x ∈ cuspMemberSubmodule F Φ₀ ξ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f)
    (hsph : IsLevelSphericalOfType F tys ((productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N) f)
    (hflat : flat F σ f = f)
    (Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →L[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ))
    (hcomm : ∀ (φ : ↥(cuspMemberSubmodule F Φ₀ ξ)) (hφ' : rightConv F φ f ∈ cuspMemberSubmodule F Φ₀ ξ),
        Tc (toCuspSubcarrier F hΦ₀ σ ξ φ) = toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F φ f, hφ'⟩)
    (μ : ℂ) (hμ : μ ≠ 0) :
    ∃ (ψ : AdelicGL2 (𝓞 F) F → ℂ) (hψm : ψ ∈ cuspMemberSubmodule F Φ₀ ξ),
      ψ ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ∧
      rightConv F ψ f = μ • ψ ∧
      ∀ y ∈ Module.End.eigenspace (Tc : Module.End ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) μ,
        ⟪toCuspSubcarrier F hΦ₀ σ ξ ⟨x, hxm⟩ - toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψm⟩, y⟫_ℂ = 0 := by
  classical
  haveI hBorel : BorelSpace (AdelicGL2 (𝓞 F) F) := borelSpace_glBorel (Fin 2) (𝓞 F) F
  haveI hHaar := isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 F) F
  haveI hHc : CompleteSpace ↥(cuspSubcarrier F hΦ₀ σ ξ) := by
    unfold cuspSubcarrier; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

  obtain ⟨Ts, hTs_cpt, hTs_sym, hTs_comm⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv F hΦ₀ σ ξ hσ f hf hflat
  have hmc : ∀ φ : ↥(cuspMemberSubmodule F Φ₀ ξ), rightConv F φ f ∈ cuspMemberSubmodule F Φ₀ ξ := fun φ =>
    AutomorphicForm.CuspidalSpectrum.rightConv_mem_cuspMemberSubmodule F hΦ₀ ξ f hf φ φ.2
  have hdense : Dense (Set.range (toCuspSubcarrier F hΦ₀ σ ξ) : Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) := by
    rw [Subtype.dense_iff]
    intro z hz
    have hz' : z ∈ closure ((Submodule.map (toCarrier F hΦ₀ σ ξ)
        (Submodule.comap (memberSubmodule F Φ₀ ξ).subtype (cuspMemberSubmodule F Φ₀ ξ)) : Set (Carrier F Φ₀ σ))) := by
      rw [← Submodule.topologicalClosure_coe]; exact hz
    refine closure_mono ?_ hz'
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩, ⟨⟨ψ, hψ⟩, rfl⟩, rfl⟩
  have hTc_eq : Tc = Ts := by
    have hspan : Dense ((Submodule.span ℂ (Set.range (toCuspSubcarrier F hΦ₀ σ ξ)) : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) : Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) :=
      hdense.mono Submodule.subset_span
    refine ContinuousLinearMap.ext_on hspan ?_
    rintro _ ⟨φ, rfl⟩
    rw [hcomm φ (hmc φ), hTs_comm φ (hmc φ)]
  have hTc_cpt : IsCompactOperator Tc := hTc_eq ▸ hTs_cpt
  have hTc_sym : (Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ)).IsSymmetric := hTc_eq ▸ hTs_sym

  set Eμ : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ) := Module.End.eigenspace (Tc : Module.End ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) μ with hEμ
  have hEμ_mem : ∀ w, w ∈ Eμ ↔ Tc w = μ • w := fun w => by rw [hEμ, Module.End.mem_eigenspace_iff]; rfl
  have hEμ_closed : IsClosed (Eμ : Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) := by
    have : (Eμ : Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) = (fun w => Tc w - μ • w) ⁻¹' {0} := by
      ext w; simp only [SetLike.mem_coe, hEμ_mem, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    rw [this]
    exact isClosed_singleton.preimage (Tc.continuous.fun_sub (continuous_const.fun_smul continuous_id))
  haveI : CompleteSpace ↥Eμ := hEμ_closed.completeSpace_coe
  let P := Eμ.orthogonalProjectionOnto
  set xH : ↥(cuspSubcarrier F hΦ₀ σ ξ) := toCuspSubcarrier F hΦ₀ σ ξ ⟨x, hxm⟩ with hxH
  set vE : ↥(cuspSubcarrier F hΦ₀ σ ξ) := ((P xH : ↥Eμ) : ↥(cuspSubcarrier F hΦ₀ σ ξ)) with hvE
  have hvE_mem : vE ∈ Eμ := (P xH).2
  have hvE_eig : Tc vE = μ • vE := (hEμ_mem vE).mp hvE_mem
  have hres_perp : xH - vE ∈ Eμᗮ := Submodule.sub_starProjection_mem_orthogonal xH

  obtain ⟨ψ, hψm, hψv, hψf⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_mem_cuspMemberSubmodule_toCuspSubcarrier_eq_rightConv_eq_smul
      F hΦ₀ σ ξ hσ f hf Tc hcomm μ hμ vE hvE_eig
  refine ⟨ψ, hψm, ?_, hψf, ?_⟩
  swap
  ·
    intro y hy
    rw [hψv]
    exact Submodule.inner_left_of_mem_orthogonal hy hres_perp

  have hsph' := hsph
  obtain ⟨fa, hfaT, hfabf, hfak, hfac⟩ := hsph'
  have hbf : IsArchBiFinite F tys f := IsArchBiFinite.of_factorization F hfac hfabf
  have hfU : ∀ x : AdelicGL2 (𝓞 F) F, ∀ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, f (u' * x) = f x := by
    intro x u' hu'
    have harch : glArch (𝓞 F) F u' = 1 := (Subgroup.mem_inf.mp hu').2
    have himg : (glFin (𝓞 F) F u' * glFin (𝓞 F) F x ∈
        (glFin (𝓞 F) F) '' (((productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N : Subgroup (AdelicGL2 (𝓞 F) F)) : Set (AdelicGL2 (𝓞 F) F))) ↔
        (glFin (𝓞 F) F x ∈ (glFin (𝓞 F) F) '' (((productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N : Subgroup (AdelicGL2 (𝓞 F) F)) : Set (AdelicGL2 (𝓞 F) F))) := by
      constructor
      · rintro ⟨k, hk, hkz⟩
        refine ⟨u'⁻¹ * k, Subgroup.mul_mem _ (Subgroup.inv_mem _ hu') hk, ?_⟩
        rw [map_mul, map_inv, hkz, inv_mul_cancel_left]
      · rintro ⟨k, hk, hkx⟩
        exact ⟨u' * k, Subgroup.mul_mem _ hu' hk, by rw [map_mul, hkx]⟩
    rw [hfac, hfac x, map_mul, harch, one_mul, map_mul]
    simp only [Set.indicator_apply, himg]

  have hconvU : ∀ (θ : AdelicGL2 (𝓞 F) F → ℂ) (x : AdelicGL2 (𝓞 F) F), ∀ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, rightConv F θ f (x * u') = rightConv F θ f x := by
    intro θ x u' hu'
    simp only [rightConv_apply]
    have h1 := integral_mul_left_eq_self (μ := adelicGLHaar (Fin 2) (𝓞 F) F) (fun y => θ (x * y) * f (u'⁻¹ * y)) u'
    simp only [inv_mul_cancel_left] at h1

    rw [show (fun y => θ (x * u' * y) * f y) = fun y => θ (x * (u' * y)) * f y from funext fun y => by rw [mul_assoc], h1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show θ (x * y) * f (u'⁻¹ * y) = θ (x * y) * f y
    rw [hfU y u'⁻¹ (inv_mem hu')]
  have hψ_eq : ψ = μ⁻¹ • rightConv F ψ f := by rw [hψf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hψU : ∀ g : AdelicGL2 (𝓞 F) F, ∀ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, ψ (g * u') = ψ g := by
    intro g u' hu'
    rw [hψ_eq]
    simp only [Pi.smul_apply, smul_eq_mul, hconvU ψ g u' hu']
  have hψc : Continuous ψ := hψm.2

  have hcut : ψ ∈ archCutSubmodule F tys := by
    rw [hψ_eq]
    exact Submodule.smul_mem _ _ (AutomorphicForm.rightConv_mem_archCutSubmodule_of_isArchBiFinite F tys ψ hψc f hf hbf)
  refine Submodule.mem_inf.mpr ⟨?_, hcut⟩
  by_cases hψ0 : ψ = 0
  · rw [hψ0]; exact Submodule.zero_mem _

  have hx0 : x ≠ 0 := by
    intro hx
    apply hψ0
    have hxH0 : xH = 0 := by
      rw [hxH]
      have : (⟨x, hxm⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) = 0 := Subtype.ext hx
      rw [this, map_zero]
    have hvE0 : vE = 0 := by rw [hvE, hxH0, ContinuousLinearMap.map_zero, Submodule.coe_zero]
    have h0 : toCarrier F hΦ₀ σ ξ ⟨ψ, hψm.1.1.1⟩ = 0 := by
      have hc := congrArg Subtype.val hψv
      rw [toCuspSubcarrier_apply_coe, hvE0, Submodule.coe_zero] at hc
      exact hc
    exact AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ ψ ⟨hψm.1.1.1, hψm.2⟩ h0
  have hxiso := (Submodule.mem_inf.mp hxi).1
  obtain ⟨φ₀, hφ₀, hφ₀ne⟩ : ∃ φ₀ : AdelicGL2 (𝓞 F) F → ℂ, IsIsotypicCuspFormAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ φ₀ ∧ φ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx0
    have hle : isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ≤ ⊥ := by
      unfold isotypicCuspSubmodule
      exact Submodule.span_le.mpr fun φ hφ => by simp [hall φ hφ]
    exact (Submodule.mem_bot ℂ).mp (hle hxiso)

  have hU_eq : ∀ M : Ideal (𝓞 F), (fdPins F Φ₀).U M = (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U M := fun _ => rfl
  have hgen_eq : ∀ w : HeightOneSpectrum (𝓞 F), (fdPins F Φ₀).gen w = (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).gen w := fun _ => rfl

  have hψlx0 := ((mem_memberSubmodule_iff' F Φ₀ ξ ψ).mp hψm.1.1.1)
  have hMemD : MemLp ψ 2 ((adelicGLHaar (Fin 2) (𝓞 F) F).restrict (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) := by
    haveI hRinv : (adelicGLHaar (Fin 2) (𝓞 F) F).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar F

    have hDclosed : IsClosed (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) := by
      refine Set.Finite.isClosed_biUnion (Finset.finite_toSet T) fun x _ => ?_
      exact (Homeomorph.mulRight x).isClosed_image.mpr (isClosed_centreCutSiegelSet c u d₁ d₂)
    have hDfin : adelicGLHaar (Fin 2) (𝓞 F) F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) < ⊤ := by
      refine (measure_biUnion_finset_le T _).trans_lt (ENNReal.sum_lt_top.mpr fun x _ => ?_)
      have himg : (· * x) '' centreCutSiegelSet F c u d₁ d₂ = (· * x⁻¹) ⁻¹' centreCutSiegelSet F c u d₁ d₂ := by
        ext g; constructor
        · rintro ⟨h, hh, rfl⟩; simpa [mul_inv_cancel_right] using hh
        · intro hg; exact ⟨g * x⁻¹, hg, by simp only [inv_mul_cancel_right]⟩
      rw [himg, ← Measure.map_apply (measurable_mul_const x⁻¹) (isClosed_centreCutSiegelSet c u d₁ d₂).measurableSet,
        map_mul_right_eq_self]
      exact NumberField.SiegelVolume.measure_centreCutSiegelSet_lt_top (F := F) (adelicGLHaar (Fin 2) (𝓞 F) F) hc u hd₁ d₂
    haveI : IsFiniteMeasure ((adelicGLHaar (Fin 2) (𝓞 F) F).restrict (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) := isFiniteMeasure_restrict.mpr hDfin.ne

    obtain ⟨C, hC⟩ := AutomorphicForm.exists_forall_norm_rightConv_le_mul_eLpNorm_of_isLsXiFunction_of_isCuspidalFn_of_isFundamentalDomain
      F ξ f hf c u d₁ d₂ T hc hd₁ α β hΦ₀.pos_right hΦ₀.lt Φ₀ hΦ₀.isFundamentalDomain
    have hb := hC ψ hψlx0.1 hψm.1.1.2 hψc hψlx0.2
    refine MemLp.of_bound hψc.aestronglyMeasurable (‖μ⁻¹‖ * (C * (eLpNorm ψ 2 ((adelicGLHaar (Fin 2) (𝓞 F) F).restrict Φ₀)).toReal))
      ((ae_restrict_mem hDclosed.measurableSet).mono fun g hg => ?_)
    calc ‖ψ g‖ = ‖μ⁻¹ * rightConv F ψ f g‖ := by
          conv_lhs => rw [hψ_eq]
          rfl
      _ = ‖μ⁻¹‖ * ‖rightConv F ψ f g‖ := norm_mul _ _
      _ ≤ ‖μ⁻¹‖ * (C * (eLpNorm ψ 2 ((adelicGLHaar (Fin 2) (𝓞 F) F).restrict Φ₀)).toReal) :=
          mul_le_mul_of_nonneg_left (hb g hg) (norm_nonneg _)
  have hsmoothD : IsSmoothCuspAutomorphicFnAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ ψ := by
    refine ⟨⟨?_, hψm.1.1.2⟩, hψm.1.2⟩
    exact (lsXiMemberAt_iff (𝓞 F) F (adelicGLHaar (Fin 2) (𝓞 F) F) ⊤ ξ (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ψ).mpr ⟨hψlx0.1, hMemD⟩
  refine IsIsotypicCuspFormAt.mem_isotypicCuspSubmodule ⟨hsmoothD, hψc, hψU, ?_, ?_⟩
  ·
    intro v hv

    obtain ⟨reps, hsys, heig₀⟩ := hφ₀.hecke_eigen v hv
    have hgen_eig : ∀ φ : AdelicGL2 (𝓞 F) F → ℂ, IsIsotypicCuspFormAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ φ →
        (∀ g, ∀ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, φ (g * u') = φ g) ∧ ∀ g, SmoothCusp.heckeCosetSum F reps φ g = Ψ.a v * φ g := by
      intro φ hφ
      refine ⟨hφ.level_invariant, fun g => ?_⟩
      obtain ⟨reps', hsys', heig'⟩ := hφ.hecke_eigen v hv
      rw [← heig' g]
      unfold SmoothCusp.heckeCosetSum
      exact HeckeIntegralSeam.heckeCosetSum_eq_of_isHeckeCosetSystem hsys' hsys hφ.level_invariant g
    have hx_eig : (∀ g, ∀ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, x (g * u') = x g) ∧ ∀ g, SmoothCusp.heckeCosetSum F reps x g = Ψ.a v * x g := by
      unfold isotypicCuspSubmodule at hxiso
      refine Submodule.span_induction
        (p := fun (θ : AdelicGL2 (𝓞 F) F → ℂ) _ => (∀ g, ∀ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, θ (g * u') = θ g) ∧
          ∀ g, SmoothCusp.heckeCosetSum F reps θ g = Ψ.a v * θ g) ?_ ?_ ?_ ?_ hxiso
      · exact fun θ hθ => hgen_eig θ hθ
      · exact ⟨fun _ _ _ => rfl, fun g => by
          show ∑ i, (0 : AdelicGL2 (𝓞 F) F → ℂ) (g * reps i) = Ψ.a v * (0 : AdelicGL2 (𝓞 F) F → ℂ) g
          simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero]⟩
      · intro θ₁ θ₂ _ _ ih₁ ih₂
        refine ⟨fun g u' hu' => by rw [Pi.add_apply, Pi.add_apply, ih₁.1 g u' hu', ih₂.1 g u' hu'], fun g => ?_⟩
        have e1 := ih₁.2 g
        have e2 := ih₂.2 g
        simp only [SmoothCusp.heckeCosetSum, Pi.add_apply] at e1 e2 ⊢
        rw [Finset.sum_add_distrib, e1, e2, mul_add]
      · intro a θ _ ih
        refine ⟨fun g u' hu' => by rw [Pi.smul_apply, Pi.smul_apply, ih.1 g u' hu'], fun g => ?_⟩
        have e1 := ih.2 g
        simp only [SmoothCusp.heckeCosetSum, Pi.smul_apply, smul_eq_mul] at e1 ⊢
        rw [← Finset.mul_sum, e1]
        ring

    have hgKf : heckeGen (𝓞 F) F v ∈ finiteAdelicGL2Subgroup F := by
      rw [mem_finiteAdelicGL2Subgroup_iff]
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      rw [glArch_apply, Units.val_one]
      exact heckeGenAt_fst _ i j
    have h1 : ∀ i, ∃ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, ∃ u'' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, reps i = u' * heckeGen (𝓞 F) F v * u'' := by
      intro i
      obtain ⟨u', hu', u'', hu'', h⟩ := HeckePair.mem_doubleCoset_iff.mp (hsys.mem_doubleCoset i)
      exact ⟨u', hu', u'', hu'', h.symm⟩
    have h2 : ∀ y : AdelicGL2 (𝓞 F) F, (∃ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, ∃ u'' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, y = u' * heckeGen (𝓞 F) F v * u'') →
        ∃ i, ∃ u' ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N, y = reps i * u' := by
      rintro y ⟨u', hu', u'', hu'', rfl⟩
      obtain ⟨i, hi⟩ := hsys.covers (u' * heckeGen (𝓞 F) F v * u'') (HeckePair.mem_doubleCoset_iff.mpr ⟨u', hu', u'', hu'', rfl⟩)
      refine ⟨i, (reps i)⁻¹ * (u' * heckeGen (𝓞 F) F v * u''), ?_, by rw [mul_inv_cancel_left]⟩
      have := QuotientGroup.eq.mp hi.symm
      exact this
    have h3 : ∀ i j, (reps i)⁻¹ * reps j ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).U N → i = j := by
      intro i j hij
      exact hsys.mk_injective (QuotientGroup.eq.mpr hij)
    obtain ⟨Sv, hSv_comm, hSv_act⟩ :=
      AutomorphicForm.CuspidalSpectrum.exists_commute_lift_heckeCosetSum_of_isLevelSphericalOfType F c u d₁ d₂ T hΦ₀ σ ξ hσ N hN
        tys f hf hsph Tc hcomm (heckeGen (𝓞 F) F v) hgKf _ reps h1 h2 h3

    obtain ⟨hxs, hSx⟩ := hSv_act ⟨x, hxm⟩ hx_eig.1
    have hSx' : Sv xH = Ψ.a v • xH := by
      rw [hxH, hSx]
      have : (⟨fun y => ∑ i, (x : AdelicGL2 (𝓞 F) F → ℂ) (y * reps i), hxs⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) = Ψ.a v • ⟨x, hxm⟩ := by
        apply Subtype.ext
        funext y
        show ∑ i, x (y * reps i) = (Ψ.a v • x) y
        rw [Pi.smul_apply, smul_eq_mul]
        exact hx_eig.2 y
      rw [this, map_smul]

    obtain ⟨hCP1, hCP2⟩ := ContinuousLinearMap.map_eigenspace_orthogonal_le_of_commute hTc_cpt hTc_sym Sv hSv_comm μ hμ
    have hSvE : Sv vE = Ψ.a v • vE := by
      have hin : Sv vE - Ψ.a v • vE ∈ Eμ := Eμ.sub_mem (hCP1 ⟨vE, hvE_mem, rfl⟩) (Eμ.smul_mem _ hvE_mem)
      have hr : Sv (xH - vE) - Ψ.a v • (xH - vE) ∈ Eμᗮ := (Eμᗮ).sub_mem (hCP2 ⟨xH - vE, hres_perp, rfl⟩) ((Eμᗮ).smul_mem _ hres_perp)
      have hsum : (Sv vE - Ψ.a v • vE) + (Sv (xH - vE) - Ψ.a v • (xH - vE)) = 0 := by
        rw [map_sub, smul_sub, hSx']; abel
      have heq : Sv vE - Ψ.a v • vE = -(Sv (xH - vE) - Ψ.a v • (xH - vE)) := eq_neg_of_add_eq_zero_left hsum
      have hin' : Sv vE - Ψ.a v • vE ∈ Eμᗮ := by rw [heq]; exact (Eμᗮ).neg_mem hr
      have hboth : Sv vE - Ψ.a v • vE ∈ Eμ ⊓ Eμᗮ := Submodule.mem_inf.mpr ⟨hin, hin'⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hboth
      exact sub_eq_zero.mp hboth

    obtain ⟨hψs, hSψ⟩ := hSv_act ⟨ψ, hψm⟩ hψU
    obtain ⟨dψ, hdψ⟩ : ∃ dψ : ↥(cuspMemberSubmodule F Φ₀ ξ), dψ = ⟨_, hψs⟩ - Ψ.a v • ⟨ψ, hψm⟩ := ⟨_, rfl⟩
    have hcl : toCuspSubcarrier F hΦ₀ σ ξ dψ = 0 := by
      rw [hdψ, map_sub, map_smul, ← hSψ, hψv, hSvE, sub_self]
    have h0 : toCarrier F hΦ₀ σ ξ ⟨(dψ : AdelicGL2 (𝓞 F) F → ℂ), dψ.2.1.1.1⟩ = 0 := by
      have hc := congrArg Subtype.val hcl
      rw [toCuspSubcarrier_apply_coe, Submodule.coe_zero] at hc
      exact hc
    have hzero := AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ _ ⟨dψ.2.1.1.1, dψ.2.2⟩ h0
    refine ⟨reps, hsys, fun g => ?_⟩
    have hg := congrFun hzero g
    rw [hdψ, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Pi.smul_apply, smul_eq_mul] at hg
    exact hg
  ·
    have hψlx := ((mem_memberSubmodule_iff' F Φ₀ ξ ψ).mp hψm.1.1.1).1
    have hφ₀lx : IsLsXiFunction (𝓞 F) F ⊤ ξ φ₀ :=
      ((lsXiMemberAt_iff (𝓞 F) F (adelicGLHaar (Fin 2) (𝓞 F) F) ⊤ ξ (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) φ₀).mp hφ₀.smoothCusp.1.1).1
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hφ₀ne
    have key_c : ∀ (d : (AdeleRing (𝓞 F) F)ˣ) (b : ℂ),
        (∀ g, φ₀ (centralScalar (𝓞 F) F d * g) = b * φ₀ g) → ∀ g, ψ (centralScalar (𝓞 F) F d * g) = b * ψ g := by
      intro d b hb g
      have h1 := hφ₀lx.central_transform ⟨d, Subgroup.mem_top d⟩ g₀
      have hξ : ((ξ ⟨d, Subgroup.mem_top d⟩ : ℂˣ) : ℂ) = b := mul_right_cancel₀ hg₀ (h1.symm.trans (hb g₀))
      have h3 := hψlx.central_transform ⟨d, Subgroup.mem_top d⟩ g
      rw [hξ] at h3
      exact h3
    intro v hv g
    exact key_c _ _ (hφ₀.central_eigen v hv) g

namespace AutomorphicForm.CuspidalSpectrum.EigenFamily

/-- A symmetric endomorphism of a finite-dimensional inner product space cuts an invariant
subspace into an orthogonal family of eigenvectors with real eigenvalues, which spans it. -/
theorem exists_eigen_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (K : Submodule ℂ E) [FiniteDimensional ℂ K]
    (hK : ∀ v ∈ K, T v ∈ K) :
    ∃ (d : ℕ) (lam : Fin d → ℝ) (w : Fin d → E),
      (∀ i, w i ∈ K) ∧ (∀ i, w i ≠ 0) ∧ (∀ i, T (w i) = ((lam i : ℝ) : ℂ) • w i) ∧
      ∀ v ∈ K, ∃ coef : Fin d → ℂ, v = ∑ i, coef i • w i := by
  classical
  have hTK := hT.restrict_invariant hK
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Module.finrank ℂ ↥K = d := ⟨_, rfl⟩
  let b := hTK.eigenvectorBasis hd
  refine ⟨d, fun i => hTK.eigenvalues hd i, fun i => (b i : E), fun i => (b i).2, fun i => ?_, fun i => ?_, fun v hv => ?_⟩
  · intro h0
    exact b.orthonormal.ne_zero i (Subtype.ext h0)
  · show T (b i : E) = ((hTK.eigenvalues hd i : ℝ) : ℂ) • (b i : E)
    have h := congrArg Subtype.val (hTK.apply_eigenvectorBasis hd i)
    simp only [LinearMap.coe_restrict_apply, Submodule.coe_smul] at h
    exact h
  · refine ⟨fun i => b.repr ⟨v, hv⟩ i, ?_⟩
    have := congrArg (fun z : ↥K => (z : E)) (b.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm

end AutomorphicForm.CuspidalSpectrum.EigenFamily

-- AutomorphicForm_CuspidalSpectrum_exists_le_iSup_rightConv_eq_smul_of_finiteDimensional
theorem AutomorphicForm.CuspidalSpectrum.exists_le_iSup_rightConv_eq_smul_of_finiteDimensional
    (F : Type) [Field F] [NumberField F]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (σ : ℝ) (hσ : HasModulus F ξ σ)
    (N : Ideal (𝓞 F)) (tys : AutomorphicForm.ArchTypeFamily F)
    (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (hXc : V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys ≤ cuspMemberSubmodule F Φ₀ ξ)
    (hfin : FiniteDimensional ℂ ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys))
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) (hflat : flat F σ f = f)
    (hpres : ∀ φ ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys, rightConv F φ f ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)
    (hinj : ∀ φ ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys, rightConv F φ f = 0 → φ = 0) :
    ∃ (n : ℕ) (lam : Fin n → ℂ) (_ : ∀ i, lam i ≠ 0) (E : Fin n → Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)),
      (∀ i, E i ≤ V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys ∧ ∀ φ ∈ E i, rightConv F φ f = lam i • φ) ∧
      V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys ≤ ⨆ i, E i := by
  classical
  haveI := hfin
  haveI : CompleteSpace ↥(cuspSubcarrier F hΦ₀ σ ξ) := by
    unfold cuspSubcarrier
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

  obtain ⟨Tc, -, hsymm, hcomm⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv F hΦ₀ σ ξ hσ f hf hflat

  let ι : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) →ₗ[ℂ] ↥(cuspMemberSubmodule F Φ₀ ξ) := Submodule.inclusion hXc
  let L : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ) := (toCuspSubcarrier F hΦ₀ σ ξ).comp ι
  have hL_coe : ∀ x : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys), ((L x : ↥(cuspSubcarrier F hΦ₀ σ ξ)) : Carrier F Φ₀ σ) = toCarrier F hΦ₀ σ ξ ⟨(x : AdelicGL2 (𝓞 F) F → ℂ), (hXc x.2).1.1.1⟩ :=
    fun x => rfl
  have hLinj : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    have hmem : (a : AdelicGL2 (𝓞 F) F → ℂ) - b ∈ cuspMemberSubmodule F Φ₀ ξ := (cuspMemberSubmodule F Φ₀ ξ).sub_mem (hXc a.2) (hXc b.2)
    have h1 : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h2 : toCarrier F hΦ₀ σ ξ ⟨(a : AdelicGL2 (𝓞 F) F → ℂ) - b, hmem.1.1.1⟩ = 0 := by
      have := congrArg (fun z : ↥(cuspSubcarrier F hΦ₀ σ ξ) => (z : Carrier F Φ₀ σ)) h1
      simp [hL_coe] at this
      exact this
    exact sub_eq_zero.mp (AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ _ ⟨hmem.1.1.1, hmem.2⟩ h2)

  let Rf : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) → ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) := fun x => ⟨rightConv F x f, hpres x x.2⟩
  have hLT : ∀ x : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys), Tc (L x) = L (Rf x) := fun x => hcomm (ι x) (hXc (hpres x x.2))
  have hRf_smul : ∀ (r : ℂ) (x : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)), Rf (r • x) = r • Rf x := by
    intro r x
    apply hLinj
    rw [← hLT, L.map_smul, L.map_smul, Tc.map_smul, hLT]

  obtain ⟨K, hKdef⟩ : ∃ K : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ), LinearMap.range L = K := ⟨_, rfl⟩
  haveI : FiniteDimensional ℂ ↥K := by rw [← hKdef]; infer_instance
  have hKstab : ∀ v ∈ K, (Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ)) v ∈ K := by
    intro v hv
    rw [← hKdef] at hv ⊢
    obtain ⟨x, rfl⟩ := hv
    exact ⟨Rf x, (hLT x).symm⟩
  obtain ⟨d, lamR, w, hwK, hw0, hweig, hwspan⟩ :=
    EigenFamily.exists_eigen_family (Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ)) hsymm K hKstab
  let lam : Fin d → ℂ := fun i => ((lamR i : ℝ) : ℂ)

  have hwL : ∀ i, ∃ x : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys), L x = w i := by
    intro i
    have h := hwK i
    rw [← hKdef] at h
    exact h
  choose xv hxv using hwL
  have heig : ∀ i, Rf (xv i) = lam i • xv i := by
    intro i
    apply hLinj
    rw [← hLT, L.map_smul, hxv]
    exact hweig i
  have hlam : ∀ i, lam i ≠ 0 := by
    intro i h0
    have h1 : Rf (xv i) = 0 := by rw [heig i, h0, zero_smul]
    have h2 : ((xv i : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)) : AdelicGL2 (𝓞 F) F → ℂ) = 0 :=
      hinj _ (xv i).2 (congrArg (fun z : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) => (z : AdelicGL2 (𝓞 F) F → ℂ)) h1)
    have h3 : xv i = 0 := Subtype.ext h2
    apply hw0 i
    rw [← hxv i, h3, map_zero]
  refine ⟨d, lam, hlam, fun i => ℂ ∙ ((xv i : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)) : AdelicGL2 (𝓞 F) F → ℂ), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (xv i).2
  · intro φ hφ
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    have h1 := congrArg (fun z : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) => (z : AdelicGL2 (𝓞 F) F → ℂ)) (hRf_smul r (xv i))
    have h2 := congrArg (fun z : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) => (z : AdelicGL2 (𝓞 F) F → ℂ)) (heig i)
    simp only [Rf, Submodule.coe_smul] at h1 h2
    rw [h1, h2, smul_comm]
  · intro x hx
    have hLx : L ⟨x, hx⟩ ∈ K := by rw [← hKdef]; exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨coef, hcoef⟩ := hwspan _ hLx
    have hsum : (⟨x, hx⟩ : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)) = ∑ i, coef i • xv i := by
      apply hLinj
      rw [hcoef, map_sum]
      simp only [L.map_smul, hxv]
    have hx' : x = ∑ i, coef i • ((xv i : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)) : AdelicGL2 (𝓞 F) F → ℂ) := by
      have := congrArg (fun z : ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) => (z : AdelicGL2 (𝓞 F) F → ℂ)) hsum
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    rw [hx']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

namespace AutomorphicForm.CuspidalSpectrum.IrredAdmProof

variable {F : Type} [Field F] [NumberField F]

/-- A subspace of the `K`-finite cusp module whose subcarrier classes lie in an irreducible cuspidal
subrepresentation, and which is invariant under a compact-open subgroup and the archimedean cut, is
finite-dimensional: an injective compact-operator image of it is caught by the high-part dichotomy,
and the kernel alternative is excluded by the injectivity of right convolution on it. -/
private theorem finiteDimensional_single {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)}
    (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) (σ : ℝ)
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (hσ : HasModulus F ξ σ)
    (M : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hM : IsIrreducibleCuspSubrep F hΦ₀ σ ξ M)
    (U : Subgroup (AdelicGL2 (𝓞 F) F)) (hU : IsCompact (U : Set (AdelicGL2 (𝓞 F) F)))
    (O : Subgroup (AdelicGL2 (𝓞 F) F)) (hO : IsOpen (O : Set (AdelicGL2 (𝓞 F) F)))
    (hUO : U = O ⊓ finiteAdelicGL2Subgroup F)
    (τ : ∀ w : InfinitePlace F, ArchRepAt F w) (hirr : ∀ w, (τ w).ρ.IsIrreducible)
    (X : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    (hXc : X ≤ cuspMemberSubmodule F Φ₀ ξ)
    (hXM : ∀ (ψ : AdelicGL2 (𝓞 F) F → ℂ) (hψ : ψ ∈ X), toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hXc hψ⟩ ∈ M)
    (hXU : ∀ ψ ∈ X, ∀ g : AdelicGL2 (𝓞 F) F, ∀ k ∈ U, ψ (g * k) = ψ g)
    (hXt : X ≤ archCutSubmodule F (⟨fun _ => 1, fun w _ => τ w⟩ : AutomorphicForm.ArchTypeFamily F)) :
    FiniteDimensional ℂ ↥X := by
  classical
  by_cases hX0 : X = ⊥
  · rw [hX0]; infer_instance
  obtain ⟨x, hxX, hx0⟩ := (Submodule.ne_bot_iff X).mp hX0
  have hxc : x ∈ cuspMemberSubmodule F Φ₀ ξ := hXc hxX

  set L : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) := Submodule.span ℂ {x} with hL
  haveI hLfd : FiniteDimensional ℂ ↥L := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
  have hLc : ∀ y ∈ L, Continuous y := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact hxc.2.const_smul a
  have hLU : ∀ y ∈ L, ∀ g : AdelicGL2 (𝓞 F) F, ∀ k ∈ U, y (g * k) = y g := by
    intro y hy g k hk
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [Pi.smul_apply, hXU x hxX g k hk]
  have hLt : L ≤ archCutSubmodule F (⟨fun _ => 1, fun w _ => τ w⟩ : AutomorphicForm.ArchTypeFamily F) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hXt hxX))
  obtain ⟨f, hf, hsph, hflat, hinj⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_rightConv_injOn_of_finiteDimensional_of_forall_apply_mul_eq
      F U hU O hO hUO (⟨fun _ => 1, fun w _ => τ w⟩ : AutomorphicForm.ArchTypeFamily F) σ L hLfd hLc hLU hLt
  have hxf : rightConv F x f ≠ 0 := fun h => hx0 (hinj x (Submodule.subset_span rfl) h)
  have hxfm : rightConv F x f ∈ cuspMemberSubmodule F Φ₀ ξ :=
    AutomorphicForm.CuspidalSpectrum.rightConv_mem_cuspMemberSubmodule F hΦ₀ ξ f hf x hxc

  obtain ⟨Tc, hTc, hsymm, hcomm⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv F hΦ₀ σ ξ hσ f hf hflat

  have hdich := AutomorphicForm.CuspidalSpectrum.map_inf_orthogonal_eq_bot_or_le_of_isIrreducibleCuspSubrep
    F hΦ₀ σ ξ hσ M hM U hU O hO hUO τ hirr f hf hsph hflat Tc hsymm hcomm X hXc hXM hXU hXt

  haveI : CompleteSpace ↥(cuspSubcarrier F hΦ₀ σ ξ) := by
    have hcl : IsClosed ((cuspSubcarrier F hΦ₀ σ ξ : Submodule ℂ (Carrier F Φ₀ σ)) : Set (Carrier F Φ₀ σ)) := by
      unfold cuspSubcarrier; exact Submodule.isClosed_topologicalClosure _
    exact hcl.completeSpace_coe
  set φ : ↥X →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ) := (toCuspSubcarrier F hΦ₀ σ ξ).comp (Submodule.inclusion hXc) with hφ
  rcases ContinuousLinearMap.le_ker_or_finiteDimensional_of_forall_inf_highPart_orthogonal (𝕜 := ℂ) hTc hsymm
      (Submodule.map φ ⊤) hdich with hker | hfd
  ·
    exfalso
    have hxim : φ ⟨x, hxX⟩ ∈ Submodule.map φ ⊤ := Submodule.mem_map_of_mem trivial
    have h1 : Tc (φ ⟨x, hxX⟩) = 0 := LinearMap.mem_ker.mp (hker hxim)
    have h2 : φ ⟨x, hxX⟩ = toCuspSubcarrier F hΦ₀ σ ξ ⟨x, hxc⟩ := rfl
    rw [h2, hcomm ⟨x, hxc⟩ hxfm] at h1
    have h3 : toCarrier F hΦ₀ σ ξ ⟨rightConv F x f, hxfm.1.1.1⟩ = 0 := by
      have := congrArg (fun v : ↥(cuspSubcarrier F hΦ₀ σ ξ) => (v : Carrier F Φ₀ σ)) h1
      simpa [toCuspSubcarrier_apply_coe] using this
    exact hxf (AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ (rightConv F x f)
      ⟨hxfm.1.1.1, hxfm.2⟩ h3)
  ·
    have hφinj : Function.Injective φ := by
      intro a b hab
      have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hmem : ((a - b : ↥X) : AdelicGL2 (𝓞 F) F → ℂ) ∈ cuspMemberSubmodule F Φ₀ ξ := hXc (a - b).2
      have h3 : toCarrier F hΦ₀ σ ξ ⟨((a - b : ↥X) : AdelicGL2 (𝓞 F) F → ℂ), hmem.1.1.1⟩ = 0 := by
        have := congrArg (fun v : ↥(cuspSubcarrier F hΦ₀ σ ξ) => (v : Carrier F Φ₀ σ)) h0
        simp at this
        exact this
      have := AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ _ ⟨hmem.1.1.1, hmem.2⟩ h3
      exact sub_eq_zero.mp (Subtype.ext this)
    haveI hrange : FiniteDimensional ℂ ↥(LinearMap.range φ) := by
      rw [LinearMap.range_eq_map]; exact hfd
    let g : ↥X →ₗ[ℂ] ↥(LinearMap.range φ) := LinearMap.rangeRestrict φ
    have hg : Function.Injective g := fun a b h =>
      hφinj (congrArg (fun z : ↥(LinearMap.range φ) => (z : ↥(cuspSubcarrier F hΦ₀ σ ξ))) h)
    exact FiniteDimensional.of_injective (K := ℂ) (V₂ := ↥(LinearMap.range φ)) g hg

end AutomorphicForm.CuspidalSpectrum.IrredAdmProof

open AutomorphicForm.CuspidalSpectrum.IrredAdmProof in
-- AutomorphicForm_CuspidalSpectrum_finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
theorem AutomorphicForm.CuspidalSpectrum.finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (σ : ℝ) (hσ : HasModulus F ξ σ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (M : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hM : IsIrreducibleCuspSubrep F hΦ₀ σ ξ M)
    (U : Subgroup (AdelicGL2 (𝓞 F) F)) (hU : IsCompact (U : Set (AdelicGL2 (𝓞 F) F)))
    (O : Subgroup (AdelicGL2 (𝓞 F) F)) (hO : IsOpen (O : Set (AdelicGL2 (𝓞 F) F)))
    (hUO : U = O ⊓ finiteAdelicGL2Subgroup F)
    (tys : ArchTypeFamily F)
    (Y : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    (hYK : Y ≤ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ)
    (hYM : ∀ ψ ∈ Y, ∃ h : ψ ∈ cuspMemberSubmodule F Φ₀ ξ, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, h⟩ ∈ M)
    (hYU : ∀ ψ ∈ Y, ∀ g : AdelicGL2 (𝓞 F) F, ∀ k ∈ U, ψ (g * k) = ψ g)
    (hYt : Y ≤ archCutSubmodule F tys) :
    FiniteDimensional ℂ ↥Y := by
  classical

  have hV := AutomorphicForm.CuspidalSpectrum.isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep
    F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ M hM.1
  set VM : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) :=
    cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ ⊓
      Submodule.map (cuspMemberSubmodule F Φ₀ ξ).subtype (Submodule.comap (toCuspSubcarrier F hΦ₀ σ ξ) M) with hVM
  have hmem := AutomorphicForm.CuspidalSpectrum.cuspKFiniteSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hc hd₁ hd hcov ξ hΦ₀

  obtain ⟨n, τs, hirr, hsplit⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_inf_invariants_le_iSup_isIrreducible_of_isCuspSubrep
      F c u d₁ d₂ T ξ U hU O hO hUO tys VM hV

  have hYle : Y ≤ VM ⊓ Representation.invariants ((rightRegular F).comp U.subtype) ⊓ archCutSubmodule F tys := by
    intro ψ hψ
    obtain ⟨h, hMψ⟩ := hYM ψ hψ
    refine ⟨⟨⟨hYK hψ, ⟨⟨ψ, h⟩, hMψ, rfl⟩⟩, ?_⟩, hYt hψ⟩
    refine (Representation.mem_invariants _ _).mpr fun k => ?_
    funext g
    exact hYU ψ hψ g k k.2

  have hfd : ∀ j : Fin n, FiniteDimensional ℂ ↥(VM ⊓ Representation.invariants ((rightRegular F).comp U.subtype) ⊓
      archCutSubmodule F (⟨fun _ => 1, fun w _ => τs j w⟩ : AutomorphicForm.ArchTypeFamily F)) := by
    intro j
    set X := VM ⊓ Representation.invariants ((rightRegular F).comp U.subtype) ⊓
      archCutSubmodule F (⟨fun _ => 1, fun w _ => τs j w⟩ : AutomorphicForm.ArchTypeFamily F) with hX
    have hXc : X ≤ cuspMemberSubmodule F Φ₀ ξ := fun ψ hψ => hmem hψ.1.1.1
    refine finiteDimensional_single hΦ₀ σ ξ hσ M hM U hU O hO hUO (τs j) (hirr j) X hXc ?_ ?_ inf_le_right
    · intro ψ hψ
      obtain ⟨φ, hφM, hφψ⟩ := hψ.1.1.2
      have : (⟨ψ, hXc hψ⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) = φ := Subtype.ext hφψ.symm
      rw [this]; exact hφM
    · intro ψ hψ g k hk
      have h := (Representation.mem_invariants _ _).mp hψ.1.2 ⟨k, hk⟩
      exact congrFun h g
  haveI := hfd
  haveI : FiniteDimensional ℂ ↥(⨆ j : Fin n, VM ⊓ Representation.invariants ((rightRegular F).comp U.subtype) ⊓
      archCutSubmodule F (⟨fun _ => 1, fun w _ => τs j w⟩ : AutomorphicForm.ArchTypeFamily F)) :=
    Submodule.finiteDimensional_iSup _
  exact Submodule.finiteDimensional_of_le (hYle.trans hsplit)

-- AutomorphicForm_CuspidalSpectrum_exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero
theorem AutomorphicForm.CuspidalSpectrum.exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero
    (F : Type) [Field F] [NumberField F] {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)}
    (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) (σ : ℝ)
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (hσ : HasModulus F ξ σ)
    (v : ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hv : v ≠ 0) :
    ∃ (tys : ArchTypeFamily F) (f : AdelicGL2 (𝓞 F) F → ℂ),
      IsFactorizableTestFn F f ∧ IsArchBiFinite F tys f ∧ flat F σ f = f ∧
      ∃ Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →L[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ),
        IsCompactOperator Tc ∧ (Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ)).IsSymmetric ∧
        IsCuspLift F hΦ₀ σ ξ (fun φ => rightConv F φ f) Tc ∧ Tc v ≠ 0 := by
  obtain ⟨tys, U, hUf, hUo, hUc, hUi, ψ, hψ, hψt, hψU, hinner⟩ :=
    exists_mem_archCutSubmodule_inner_toCuspSubcarrier_ne_zero_of_ne_zero F hΦ₀ σ ξ hσ v hv
  set a : ℂ := ⟪v, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩⟫_ℂ with ha
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr hinner
  set ε : ℝ := ‖a‖ / (‖v‖ + 1) with hεdef
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hε : 0 < ε := div_pos ha0 hv1
  obtain ⟨f, hft, hsph, hflat, hψf, hclose⟩ :=
    exists_isLevelSphericalOfType_flat_norm_toCuspSubcarrier_sub_lt_of_forall_apply_mul_eq
      F hΦ₀ σ ξ hσ U hUf hUo hUc hUi tys ψ hψ hψU hψt ε hε
  obtain ⟨fa, -, hfa_bf, -, hfa_eq⟩ := hsph
  have hfbf : IsArchBiFinite F tys f :=
    IsArchBiFinite.of_factorization F (tys := tys) (f := f) (fa := fa)
      (ff := fun z => Set.indicator ((AdelicLevel.glFin (𝓞 F) F) '' (U : Set (AdelicGL2 (𝓞 F) F)))
        (fun _ => (1 : ℂ)) z) hfa_eq hfa_bf
  obtain ⟨Tc, hcpt, hsymm, hlift⟩ :=
    exists_isCompactOperator_isSymmetric_lift_rightConv F hΦ₀ σ ξ hσ f hft hflat
  refine ⟨tys, f, hft, hfbf, hflat, Tc, hcpt, hsymm, hlift, ?_⟩
  intro h0
  have h1 : ⟪Tc v, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩⟫_ℂ =
      ⟪v, toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F ψ f, hψf⟩⟫_ℂ := by
    rw [← hlift ⟨ψ, hψ⟩ hψf]
    exact hsymm v _
  rw [h0, inner_zero_left] at h1
  have h2 : ⟪v, toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F ψ f, hψf⟩⟫_ℂ =
      a - ⟪v, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩ -
        toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F ψ f, hψf⟩⟫_ℂ := by
    rw [inner_sub_right, ha]; ring
  have h3 : ‖⟪v, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩ -
      toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F ψ f, hψf⟩⟫_ℂ‖ < ‖a‖ := by
    calc _ ≤ ‖v‖ * ‖toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩ -
          toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F ψ f, hψf⟩‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * ε := mul_le_mul_of_nonneg_left hclose.le (norm_nonneg _)
      _ < ‖a‖ := by
          rw [hεdef, mul_div_assoc']
          rw [div_lt_iff₀ hv1]
          nlinarith [norm_nonneg v]
  have h4 : ⟪v, toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F ψ f, hψf⟩⟫_ℂ ≠ 0 := by
    rw [h2]
    intro hz
    rw [sub_eq_zero] at hz
    rw [← hz] at h3
    exact lt_irrefl _ h3
  exact h4 h1.symm

namespace AutomorphicForm.CuspidalSpectrum.NonzeroKfin

/-- The compactness of `f` survives restriction of the codomain to a closed submodule that `f` maps
into itself. -/
private theorem isCompactOperator_codRestrict {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {f : E' →L[ℂ] E} (hf : IsCompactOperator f) (p : Submodule ℂ E) (hp : IsClosed (p : Set E))
    (h : ∀ x, f x ∈ p) : IsCompactOperator (f.codRestrict p h) := by
  obtain ⟨K, hK, hKn⟩ := hf
  refine ⟨Subtype.val ⁻¹' K, hp.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
  exact hKn

end AutomorphicForm.CuspidalSpectrum.NonzeroKfin

-- the frozen statement keeps `hd` and `hcov`, which this proof does not use
set_option linter.unusedVariables false in
-- AutomorphicForm_CuspidalSpectrum_exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot
theorem AutomorphicForm.CuspidalSpectrum.exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (σ : ℝ) (hσ : HasModulus F ξ σ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (M : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hM : IsClosedCuspSubrep F hΦ₀ σ ξ M) (hM0 : M ≠ ⊥) :
    ∃ ψ : AdelicGL2 (𝓞 F) F → ℂ, ψ ≠ 0 ∧
      ψ ∈ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ ∧
      ∃ h : ψ ∈ cuspMemberSubmodule F Φ₀ ξ, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, h⟩ ∈ M := by
  classical
  obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  obtain ⟨tys, f, hf, hft, hflat, Tc, hcpt, hsymm, hlift, hTv⟩ :=
    exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero F hΦ₀ σ ξ hσ v hv0
  have hstab : ∀ x ∈ M, Tc x ∈ M := fun x hx =>
    hM.map_le_of_rightConv f tys hf hft Tc hlift ⟨x, hx, rfl⟩

  haveI : CompleteSpace ↥(cuspSubcarrier F hΦ₀ σ ξ) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI iM1 : NormedAddCommGroup ↥M := Submodule.normedAddCommGroup M
  letI iM2 : InnerProductSpace ℂ ↥M := Submodule.innerProductSpace M
  haveI : CompleteSpace ↥M := hM.isClosed.completeSpace_coe
  obtain ⟨T', hT'def⟩ : ∃ T' : ↥M →L[ℂ] ↥M,
      T' = (Tc.comp M.subtypeL).codRestrict M (fun x => hstab _ x.2) := ⟨_, rfl⟩
  have hT'apply : ∀ x : ↥M, ((T' x : ↥M) : ↥(cuspSubcarrier F hΦ₀ σ ξ)) = Tc x := fun x => by
    rw [hT'def]; rfl
  have hT'cpt : IsCompactOperator T' := by
    rw [hT'def]
    exact NonzeroKfin.isCompactOperator_codRestrict (hcpt.comp_clm M.subtypeL) M hM.isClosed _
  have hT'symm : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥M) (T' : ↥M →ₗ[ℂ] ↥M) := by
    intro x y
    show ⟪((T' x : ↥M) : ↥(cuspSubcarrier F hΦ₀ σ ξ)), (y : ↥(cuspSubcarrier F hΦ₀ σ ξ))⟫_ℂ =
      ⟪(x : ↥(cuspSubcarrier F hΦ₀ σ ξ)), ((T' y : ↥M) : ↥(cuspSubcarrier F hΦ₀ σ ξ))⟫_ℂ
    rw [hT'apply, hT'apply]
    exact hsymm _ _
  have hker := ContinuousLinearMap.orthogonal_iSup_eigenspace_ne_zero_eq_ker hT'cpt hT'symm

  have hvker : (⟨v, hvM⟩ : ↥M) ∉ LinearMap.ker (T' : ↥M →ₗ[ℂ] ↥M) := by
    intro hmem
    rw [LinearMap.mem_ker] at hmem
    apply hTv
    have := congrArg (fun z : ↥M => (z : ↥(cuspSubcarrier F hΦ₀ σ ξ))) hmem
    simp only [ContinuousLinearMap.coe_coe, hT'apply] at this
    exact this

  have hex : ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.eigenspace (T' : Module.End ℂ ↥M) μ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have hbot : (⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace (T' : Module.End ℂ ↥M) μ) = ⊥ := by
      refine iSup_eq_bot.mpr fun μ => iSup_eq_bot.mpr fun hμ => hall μ hμ
    rw [hbot, Submodule.bot_orthogonal_eq_top] at hker
    exact hvker (hker ▸ Submodule.mem_top)
  obtain ⟨μ, hμ, hEμ⟩ := hex
  obtain ⟨w', hw'E, hw'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEμ
  have hw'eig : T' w' = μ • w' := Module.End.mem_eigenspace_iff.mp hw'E
  set w : ↥(cuspSubcarrier F hΦ₀ σ ξ) := (w' : ↥(cuspSubcarrier F hΦ₀ σ ξ)) with hwdef
  have hwM : w ∈ M := w'.2
  have hw0 : w ≠ 0 := fun h => hw'0 (Subtype.ext h)
  have hweig : Tc w = μ • w := by
    have := congrArg (fun z : ↥M => (z : ↥(cuspSubcarrier F hΦ₀ σ ξ))) hw'eig
    simpa only [hT'apply, Submodule.coe_smul] using this

  obtain ⟨ψ, hψ, hψw, hψeig⟩ :=
    exists_mem_cuspMemberSubmodule_toCuspSubcarrier_eq_rightConv_eq_smul
      F hΦ₀ σ ξ hσ f hf Tc hlift μ hμ w hweig
  have hconv := rightConv_mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_isArchBiFinite
      F c u d₁ d₂ T hc hd₁ ξ hΦ₀ tys f hf hft ψ hψ
  have hψkf : ψ ∈ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ := by
    have hψeq : ψ = μ⁻¹ • rightConv F ψ f := by
      rw [hψeig, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [hψeq]
    exact Submodule.smul_mem _ _ hconv
  have hψ0 : ψ ≠ 0 := by
    intro h0
    apply hw0
    rw [← hψw]
    have : (⟨ψ, hψ⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) = 0 := Subtype.ext h0
    rw [this, map_zero]
  exact ⟨ψ, hψ0, hψkf, hψ, hψw ▸ hwM⟩

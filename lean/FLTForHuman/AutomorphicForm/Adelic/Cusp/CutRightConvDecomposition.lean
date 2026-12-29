/-
  A cut vector of a cuspidal constituent is a finite sum of right-convolution translates.

  `rightConv` at a level-one test function acts on the cut
  (`isotypicCuspSubmodule ⊓ archCutSubmodule`) as a compact self-adjoint operator; its eigenspaces
  span, so every vector of the cut is a finite sum `∑ c • rightConv φ` — the decomposition that
  turns the cut's spectral theory into a statement about `rightConv`'s range, and the input of the
  `iSup`-membership criterion (`mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul`).

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule.lean`
  (1 declaration), its `S_` source `P2M/Sol/S_…` (607 lines).

  ## Port deltas

  The pin's 21 declarations are all accounted for: 18 are transcribed as `private` helpers here
  (the pin keeps the whole engine in its `BenchFS` namespace, which is not public surface either),
  2 are the port's public copies imported instead of restated (FR-0274), and 1 is the row itself.

  * `:163` `window_mono` and `:169` `pos_of_coversModCentre` — **imported, not restated**: the port's
    public copies are `AutomorphicForm.CuspidalConstituent.CutWindow.window_mono_left` (used at the
    pin's `:565` call site) and `AutomorphicForm.CuspidalConstituent.CutWindow.pos_of_coversModCentre`
    (used at the pin's `:554`); the pin's two statements are the same statements.
  * `:58` `setOf (fun μ => e μ ≠ 0)` → the set-builder `{μ | e μ ≠ 0}`: v4.34 deprecates `setOf` in
    favour of `Set.ofPred` (drift table, the `setOf` → `setOfPred` family), so the explicit `setOf`
    warns. The term is the same.
  * `:271`, `:350`, `:354`, `:360`, `:362`, `:445`, `:463` — the pin's `haveI` for the Prop-valued
    bindings (`FiniteDimensional`, `CompleteSpace`, and the `∀`-instance of `:271`) are written
    `have`: v4.34 turns on `linter.style.haveILetI`, which warns on `haveI` when the value's type is
    a proposition. The type is proof-irrelevant, so instance search still finds them (`hfin` is in
    addition passed explicitly where the pin passes it explicitly); proof content unchanged.
  * `:25`–`:30`, `:39`, `:586` — the pin's `attribute [-instance]`/`attribute [-simp]` preamble and
    its two `attribute [local instance] NumberField.AdelicHaar.glBorel` lines are **not**
    transcribed: they exist to undo the pin's monolithic `import Mathlib`, and the port's narrow
    import block needs neither (the lemmas transcribed from the pin all elaborate without them).
  * `open scoped` keeps the pin's `ComplexConjugate ENNReal InnerProductSpace` and adds `Classical`
    in place of the pin's `BigOperators` (empty on v4.34).

  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutDerivBounds
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentDetermination
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentCutFiniteness
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumApproximation
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumEigenspaceDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CarrierWindowMonotonicity
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CentreCutVanishing
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.IrreducibleSpine
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.WindowCriterion
public import FLTForHuman.Analysis.InnerProductSpace.HighPart

@[expose] public section

set_option autoImplicit false

open IsDedekindDomain NumberField MeasureTheory Matrix
open NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.SiegelVolume
open AutomorphicForm.CuspidalConstituent
open AutomorphicForm.CuspidalSpectrum
open scoped ComplexConjugate ENNReal InnerProductSpace Classical

noncomputable section

/-! ## The Hilbert-space engine

The pin's `BenchFS.Hilbert`: a compact self-adjoint operator on a Hilbert space and a finite
dimensional subspace `K`, plus an orthogonal family of eigenvectors one per nonzero eigenvalue. A
vector is then within `‖v - T v‖` of `K`, and a vector approximable to arbitrary precision from a
finite-dimensional `K` lies in `K`. -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem exists_mem_norm_sub_le (T : E →L[ℂ] E) (hT : IsCompactOperator T)
    (hT' : (T : E →ₗ[ℂ] E).IsSymmetric)
    (K : Submodule ℂ E) [FiniteDimensional ℂ K] (v : E)
    (e : {μ : ℂ // μ ≠ 0} → E) (heK : ∀ μ, e μ ∈ K)
    (heig : ∀ μ : {μ : ℂ // μ ≠ 0}, e μ ∈ Module.End.eigenspace (T : Module.End ℂ E) μ.1)
    (horth : ∀ μ : {μ : ℂ // μ ≠ 0},
      ∀ y ∈ Module.End.eigenspace (T : Module.End ℂ E) μ.1, ⟪v - e μ, y⟫_ℂ = 0) :
    ∃ k ∈ K, ‖v - k‖ ≤ ‖v - T v‖ := by
  classical
  have horthfam := hT'.orthogonalFamily_eigenspaces

  set M : Set {μ : ℂ // μ ≠ 0} := {μ : {μ : ℂ // μ ≠ 0} | e μ ≠ 0} with hM
  have hpair : Pairwise fun (i j : M) => ⟪e i, e j⟫_ℂ = 0 := by
    intro i j hij
    have hne : ((i : {μ : ℂ // μ ≠ 0}) : ℂ) ≠ ((j : {μ : ℂ // μ ≠ 0}) : ℂ) :=
      fun h => hij (Subtype.ext (Subtype.ext h))
    exact horthfam hne ⟨e i, heig i⟩ ⟨e j, heig j⟩
  have hli : LinearIndependent ℂ (fun i : M => (⟨e i, heK i⟩ : K)) := by
    have h1 : LinearIndependent ℂ (fun i : M => e (i : {μ : ℂ // μ ≠ 0})) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => i.2) hpair
    exact LinearIndependent.of_comp K.subtype h1
  have hMfin : M.Finite := Set.finite_coe_iff.mp hli.finite_of_isNoetherian
  refine ⟨∑ μ ∈ hMfin.toFinset, e μ, K.sum_mem fun μ _ => heK μ, ?_⟩
  set k : E := ∑ μ ∈ hMfin.toFinset, e μ with hk
  set s : E := v - k with hs

  have hs_orth : ∀ (ν₀ : {μ : ℂ // μ ≠ 0}),
      ∀ y ∈ Module.End.eigenspace (T : Module.End ℂ E) (ν₀ : ℂ), ⟪y, s⟫_ℂ = 0 := by
    intro ν₀ y hy
    have hsplit : k = (∑ ν ∈ hMfin.toFinset.erase ν₀, e ν) + e ν₀ := by
      by_cases hm : ν₀ ∈ hMfin.toFinset
      · rw [hk, Finset.sum_erase_add _ _ hm]
      · have h0 : e ν₀ = 0 := by
          by_contra h
          exact hm (hMfin.mem_toFinset.mpr h)
        rw [h0, add_zero, Finset.erase_eq_of_notMem hm]
    have h1 : ⟪y, v - e ν₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth ν₀ y hy, map_zero]
    have h2 : ∀ ν ∈ hMfin.toFinset.erase ν₀, ⟪y, e ν⟫_ℂ = 0 := by
      intro ν hν
      have hne : (ν₀ : ℂ) ≠ ((ν : {μ : ℂ // μ ≠ 0}) : ℂ) :=
        fun h => (Finset.mem_erase.mp hν).1 (Subtype.ext h.symm)
      exact horthfam hne ⟨y, hy⟩ ⟨e ν, heig ν⟩
    have : s = (v - e ν₀) - ∑ ν ∈ hMfin.toFinset.erase ν₀, e ν := by
      rw [hs, hsplit]; abel
    rw [this, inner_sub_right, h1, inner_sum, Finset.sum_eq_zero h2, sub_zero]

  have hs_mem : s ∈ (⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace (T : Module.End ℂ E) μ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.iSup_induction _ (motive := fun u => ⟪u, s⟫_ℂ = 0) hu ?_ (inner_zero_left _) ?_
    · intro μ y hy
      refine Submodule.iSup_induction _ (motive := fun u => ⟪u, s⟫_ℂ = 0) hy
        (fun hμ z hz => hs_orth ⟨μ, hμ⟩ z hz) (inner_zero_left _) ?_
      intro a b ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro a b ha hb
      rw [inner_add_left, ha, hb, add_zero]
  have hTs : T s = 0 := by
    rw [ContinuousLinearMap.orthogonal_iSup_eigenspace_ne_zero_eq_ker hT hT'] at hs_mem
    exact hs_mem

  have hkTk : ⟪s, k - T k⟫_ℂ = 0 := by
    have hexp : k - T k = ∑ ν ∈ hMfin.toFinset, (e ν - T (e ν)) := by
      rw [hk, map_sum, Finset.sum_sub_distrib]
    rw [hexp, inner_sum]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hev : T (e ν) = ((ν : {μ : ℂ // μ ≠ 0}) : ℂ) • e ν :=
      Module.End.mem_eigenspace_iff.mp (heig ν)
    have hrw : e ν - T (e ν) = (1 - ((ν : {μ : ℂ // μ ≠ 0}) : ℂ)) • e ν := by
      rw [hev, sub_smul, one_smul]
    rw [hrw, inner_smul_right, ← inner_conj_symm, hs_orth ν (e ν) (heig ν), map_zero, mul_zero]
  have hdecomp : v - T v = s + (k - T k) := by
    have hv : v = s + k := by rw [hs]; abel
    conv_lhs => rw [hv]
    rw [map_add, hTs, zero_add]
    abel
  have hsq : ‖v - T v‖ * ‖v - T v‖ = ‖s‖ * ‖s‖ + ‖k - T k‖ * ‖k - T k‖ := by
    rw [hdecomp]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hkTk
  have hle : ‖s‖ * ‖s‖ ≤ ‖v - T v‖ * ‖v - T v‖ := by
    rw [hsq]; exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr hle

omit [CompleteSpace E] in
private theorem mem_of_forall_exists_norm_sub_lt (K : Submodule ℂ E) [FiniteDimensional ℂ K] (v : E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k ∈ K, ‖v - k‖ < ε) : v ∈ K := by
  have hcl : IsClosed (K : Set E) := K.closed_of_finiteDimensional
  rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk, hlt⟩ := h ε hε
  exact ⟨k, hk, by rwa [dist_eq_norm]⟩

end Hilbert

/-! ## Plumbing

The pin's `BenchFS.Plumbing` and `BenchFS.Core`: the isotypic component and the windowed cut, the
spectral `Wc` carrier, and its finite sum decomposition. -/

section Plumbing

variable {F : Type} [Field F] [NumberField F]

private theorem iso_le_level (pins : CarrierPins F) (ξ : pins.Z →* ℂˣ) (N : Ideal (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ) :
    isotypicCuspSubmodule F pins ξ N S Ψ ≤ levelInvariantSubmodule F pins N :=
  Submodule.span_le.mpr fun _ hφ => hφ.level_invariant

private theorem iso_le_member (D : Set (AdelicGL2 (𝓞 F) F))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ) :
    isotypicCuspSubmodule F (productionPinsOf F D
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ ≤ memberSubmodule F D ξ :=
  Submodule.span_le.mpr fun _ hφ => hφ.smoothCusp.1.1

private theorem iso_antitone (D D' : Set (AdelicGL2 (𝓞 F) F)) (hD : D' ⊆ D)
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ) :
    isotypicCuspSubmodule F (productionPinsOf F D
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ ≤
      isotypicCuspSubmodule F (productionPinsOf F D'
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ := by
  refine Submodule.span_mono fun φ hφ => ?_
  have hA : IsAutomorphicFnAt F (fdPins F D') ξ φ := by
    have h := (isAutomorphicFnAt_fdPins_iff F D ξ φ).mp hφ.smoothCusp.1.1
    exact (isAutomorphicFnAt_fdPins_iff F D' ξ φ).mpr
      ⟨h.1, h.2.mono_measure (Measure.restrict_mono hD le_rfl)⟩
  exact ⟨⟨⟨hA, hφ.smoothCusp.1.2⟩, hφ.smoothCusp.2⟩, hφ.continuous, hφ.level_invariant,
    hφ.hecke_eigen, hφ.central_eigen⟩

private theorem bifinite_and_support_of_sph (tys : ArchTypeFamily F)
    (U : Subgroup (AdelicGL2 (𝓞 F) F)) (f : AdelicGL2 (𝓞 F) F → ℂ)
    (hsph : IsLevelSphericalOfType F tys U f) :
    IsArchBiFinite F tys f ∧
      ∀ x, f x ≠ 0 → ∃ a k : AdelicGL2 (𝓞 F) F,
        glFin (𝓞 F) F a = 1 ∧ k ∈ U ∧ x = a * k := by
  obtain ⟨fa, -, hbf, -, hfac⟩ := hsph
  refine ⟨IsArchBiFinite.of_factorization F hfac hbf, fun x hx => ?_⟩
  have hind : Set.indicator ((AdelicLevel.glFin (𝓞 F) F) '' (U : Set (AdelicGL2 (𝓞 F) F)))
      (fun _ => (1 : ℂ)) (AdelicLevel.glFin (𝓞 F) F x) ≠ 0 := by
    intro h0; rw [hfac, h0, mul_zero] at hx; exact hx rfl
  obtain ⟨k, hk, hkx⟩ := Set.mem_of_indicator_ne_zero hind
  refine ⟨x * k⁻¹, k, ?_, hk, by rw [inv_mul_cancel_right]⟩
  rw [map_mul, map_inv, hkx, mul_inv_cancel]

end Plumbing

section Core

variable {F : Type} [Field F] [NumberField F]

private theorem subsingleton_meeting (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ) :
    Set.Subsingleton {V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) |
        IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V} :=
  fun _ h₁ _ h₂ => AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre
    F c u d₁ d₂ T hd hcov ξ N S Ψ _ _ h₁.1 h₂.1 h₁.2 h₂.2

private def 𝒱fin (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ) :
    Finset (Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) :=
  (subsingleton_meeting c u d₁ d₂ T hd hcov ξ N S Ψ).finite.toFinset

private theorem mem_𝒱fin_iff (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) :
    V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ ↔
      IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V := by
  unfold 𝒱fin
  rw [Set.Finite.mem_toFinset]
  rfl

private def Wc (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) :
    Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) :=
  ⨆ V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ,
    (V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)

private theorem Wc_le_level (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) :
    Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ≤ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N :=
  iSup₂_le fun _ _ => inf_le_left.trans inf_le_right

private theorem Wc_le_cut (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) :
    Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ≤ archCutSubmodule F tys :=
  iSup₂_le fun _ _ => inf_le_right

private theorem Wc_le_cuspKFinite (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) :
    Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ≤ cuspKFiniteSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ :=
  iSup₂_le fun V hV =>
    inf_le_left.trans (inf_le_left.trans ((mem_𝒱fin_iff c u d₁ d₂ T hd hcov ξ N S Ψ V).mp hV).1.1.le)

private theorem Wc_finiteDimensional (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) (hN : N ≠ ⊥) :
    FiniteDimensional ℂ ↥(Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ) := by
  have hfd : ∀ V : ↥(𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ),
      FiniteDimensional ℂ ↥((V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) ⊓
        levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) :=
    fun V => AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent
      F c u d₁ d₂ T hd hcov ξ N hN tys V ((mem_𝒱fin_iff c u d₁ d₂ T hd hcov ξ N S Ψ V).mp V.2).1
  have hle : Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ≤
      ⨆ V : ↥(𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ),
      ((V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) :=
    iSup₂_le fun V hV => le_iSup (fun V : ↥(𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ) =>
      ((V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys)) ⟨V, hV⟩
  exact Submodule.finiteDimensional_of_le hle

private theorem mem_Wc_of_slice (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) (hN : N ≠ ⊥)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) (lam : ℂ) (hlam : lam ≠ 0)
    (ψ : AdelicGL2 (𝓞 F) F → ℂ)
    (hψ : ψ ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys)
    (heig : rightConv F ψ f = lam • ψ) :
    ψ ∈ Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ := by
  have h := AutomorphicForm.CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul
    F c u d₁ d₂ T hd hcov ξ N hN S tys Ψ f hf lam hlam ψ hψ heig
  have hle : (⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
      (_ : IsCuspConstituent F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V ∧ V ⊓ archCutSubmodule F tys ≠ ⊥), V) ≤
      ⨆ V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ, V := by
    refine iSup₂_le fun V hV => ?_
    have hmem : V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ :=
      (mem_𝒱fin_iff c u d₁ d₂ T hd hcov ξ N S Ψ V).mpr ⟨hV.1, hV.2.1⟩
    exact le_iSup₂_of_le (f := fun (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
      (_ : V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ) => V) V hmem le_rfl
  have hW : ψ ∈ ⨆ V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ, V := hle h
  have hmem : ψ ∈ (⨆ V ∈ 𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ, V) ⊓
      levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys :=
    Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hW, iso_le_level (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ hψ.1⟩, hψ.2⟩
  exact AutomorphicForm.CuspidalConstituent.iSup_inf_levelInvariantSubmodule_inf_archCutSubmodule_le
    F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ N tys
    (𝒱fin c u d₁ d₂ T hd hcov ξ N S Ψ)
    (fun V hV => ((mem_𝒱fin_iff c u d₁ d₂ T hd hcov ξ N S Ψ V).mp hV).1.1) hmem

private theorem iso_inf_cut_le_Wc (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) (hN : N ≠ ⊥)
    (hc : 0 < c) (hd₁ : 0 < d₁) :
    isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ≤
      Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ := by
  classical
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  have hxi : x ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ := (Submodule.mem_inf.mp hx).1
  have hxt : x ∈ archCutSubmodule F tys := (Submodule.mem_inf.mp hx).2

  obtain ⟨σ, hσ⟩ := AutomorphicForm.CuspidalSpectrum.exists_hasModulus_of_isAutomorphicFnAt_of_continuous
    F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ x
    (iso_le_member (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ N S Ψ hxi)
    (continuous_of_mem_isotypicCuspSubmodule hxi) hx0
  obtain ⟨α, β, Φ₀, hΦ₀⟩ := AutomorphicForm.CuspidalSpectrum.exists_isSlabFundamentalDomain F
  have hxm : x ∈ cuspMemberSubmodule F Φ₀ ξ :=
    AutomorphicForm.CuspidalSpectrum.isotypicCuspSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hd hcov
      ξ N S Ψ hΦ₀ hxi
  have hxU : x ∈ levelInvariantSubmodule F (fdPins F Φ₀) N :=
    iso_le_level (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ hxi

  have := Wc_finiteDimensional c u d₁ d₂ T hd hcov ξ N S tys Ψ hN
  have hWm : Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ≤ cuspMemberSubmodule F Φ₀ ξ :=
    (Wc_le_cuspKFinite c u d₁ d₂ T hd hcov ξ N S tys Ψ).trans
      (AutomorphicForm.CuspidalSpectrum.cuspKFiniteSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hc hd₁
        hd hcov ξ hΦ₀)
  have hcptSpace : CompleteSpace ↥(cuspSubcarrier F hΦ₀ σ ξ) := by
    unfold cuspSubcarrier
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set L := toCuspSubcarrier F hΦ₀ σ ξ with hL
  set Kc : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ) :=
    Submodule.map L (Submodule.comap (cuspMemberSubmodule F Φ₀ ξ).subtype
      (Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ)) with hKc
  have hfdSub : FiniteDimensional ℂ ↥(Submodule.comap (cuspMemberSubmodule F Φ₀ ξ).subtype
      (Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ)) :=
    LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hWm).symm
  have hfdKc : FiniteDimensional ℂ ↥Kc := Module.Finite.map _ _

  have hxKc : L ⟨x, hxm⟩ ∈ Kc := by
    refine mem_of_forall_exists_norm_sub_lt Kc (L ⟨x, hxm⟩) fun ε hε => ?_

    obtain ⟨f, hf, hsph, hflat, hxf, hnorm⟩ :=
      AutomorphicForm.CuspidalSpectrum.exists_norm_toCarrier_sub_lt
      F hΦ₀ σ ξ hσ N hN tys x hxm hxU hxt ε hε

    obtain ⟨Tc, hcpt, hsymm, hcomm⟩ :=
      AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv F hΦ₀ σ ξ hσ f
        hf hflat

    have hT7 : ∀ μ : {μ : ℂ // μ ≠ 0}, ∃ (ψ : AdelicGL2 (𝓞 F) F → ℂ)
        (hψm : ψ ∈ cuspMemberSubmodule F Φ₀ ξ),
        ψ ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ∧
        rightConv F ψ f = (μ.1 : ℂ) • ψ ∧
        ∀ y ∈ Module.End.eigenspace (Tc : Module.End ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) μ.1,
          ⟪toCuspSubcarrier F hΦ₀ σ ξ ⟨x, hxm⟩ - toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψm⟩, y⟫_ℂ = 0 :=
      fun μ => AutomorphicForm.CuspidalSpectrum.exists_slice_sub_mem_eigenspace_orthogonal F c u d₁ d₂ T
        hc hd₁ hd hcov ξ N hN S tys Ψ x hx hΦ₀ σ hσ hxm f hf hsph hflat Tc hcomm μ.1 μ.2
    choose ψ hψm hψiso hψeig hψorth using hT7
    have heK : ∀ μ : {μ : ℂ // μ ≠ 0}, L ⟨ψ μ, hψm μ⟩ ∈ Kc := fun μ =>
      Submodule.mem_map_of_mem (mem_Wc_of_slice c u d₁ d₂ T hd hcov ξ N S tys Ψ hN f hf μ.1 μ.2
        (ψ μ) (hψiso μ) (hψeig μ))
    have heig : ∀ μ : {μ : ℂ // μ ≠ 0},
        L ⟨ψ μ, hψm μ⟩ ∈ Module.End.eigenspace (Tc : Module.End ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) μ.1 := by
      intro μ
      rw [Module.End.mem_eigenspace_iff]
      have hmem' : rightConv F (ψ μ) f ∈ cuspMemberSubmodule F Φ₀ ξ := by
        rw [hψeig μ]; exact Submodule.smul_mem _ _ (hψm μ)
      have h1 := hcomm ⟨ψ μ, hψm μ⟩ hmem'
      have h2 : (⟨rightConv F (ψ μ) f, hmem'⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) =
          (μ.1 : ℂ) • ⟨ψ μ, hψm μ⟩ :=
        Subtype.ext (hψeig μ)
      change Tc (L ⟨ψ μ, hψm μ⟩) = (μ.1 : ℂ) • L ⟨ψ μ, hψm μ⟩
      rw [hL, h1, h2, map_smul]
    obtain ⟨k, hk, hle⟩ := exists_mem_norm_sub_le Tc hcpt hsymm Kc (L ⟨x, hxm⟩)
      (fun μ => L ⟨ψ μ, hψm μ⟩) heK heig (fun μ => hψorth μ)
    refine ⟨k, hk, lt_of_le_of_lt hle ?_⟩
    have hTx : Tc (L ⟨x, hxm⟩) = L ⟨rightConv F x f, hxf⟩ := hcomm ⟨x, hxm⟩ hxf
    rw [hTx]
    exact hnorm

  obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.mp hxKc
  have hxw_mem : x - (w : AdelicGL2 (𝓞 F) F → ℂ) ∈ cuspMemberSubmodule F Φ₀ ξ :=
    (cuspMemberSubmodule F Φ₀ ξ).sub_mem hxm w.2
  have hsub : toCarrier F hΦ₀ σ ξ ⟨x - (w : AdelicGL2 (𝓞 F) F → ℂ), hxw_mem.1.1.1⟩ = 0 := by
    have h1 : L (⟨x, hxm⟩ - w) = 0 := by rw [map_sub, hwx, sub_self]
    have h2 := congrArg (fun z : ↥(cuspSubcarrier F hΦ₀ σ ξ) => (z : Carrier F Φ₀ σ)) h1
    simp [hL, toCuspSubcarrier_apply_coe] at h2
    exact h2
  have hxw : x - (w : AdelicGL2 (𝓞 F) F → ℂ) = 0 :=
    AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ _
      ⟨hxw_mem.1.1.1, hxw_mem.2⟩ hsub
  rw [sub_eq_zero] at hxw
  rw [hxw]
  exact hw

private theorem finspec_pos (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) (hN : N ≠ ⊥)
    (hc : 0 < c) (hd₁ : 0 < d₁) (x : AdelicGL2 (𝓞 F) F → ℂ)
    (hx : x ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys) :
    ∃ (f : AdelicGL2 (𝓞 F) F → ℂ) (_ : IsFactorizableTestFn F f) (n : ℕ) (lam : Fin n → ℂ)
      (_ : ∀ i, lam i ≠ 0) (ψ : Fin n → (AdelicGL2 (𝓞 F) F → ℂ)),
      (∀ i, ψ i ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ∧
        rightConv F (ψ i) f = lam i • ψ i) ∧
      x = ∑ i, ψ i := by
  classical
  by_cases hx0 : x = 0
  · obtain ⟨f, hf, -⟩ :=
      AutomorphicForm.CuspidalConstituent.exists_rightConv_injOn_of_finiteDimensional_of_le
      F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) N hN tys 0 ⊥ inferInstance
      (fun y hy => by rw [(Submodule.mem_bot ℂ).mp hy]; exact continuous_const) bot_le bot_le
    exact ⟨f, hf, 0, Fin.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, by simp [hx0]⟩
  have hxi : x ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ := (Submodule.mem_inf.mp hx).1
  obtain ⟨σ, hσ⟩ := AutomorphicForm.CuspidalSpectrum.exists_hasModulus_of_isAutomorphicFnAt_of_continuous
    F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ x
    (iso_le_member (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ N S Ψ hxi)
    (continuous_of_mem_isotypicCuspSubmodule hxi) hx0
  obtain ⟨α, β, Φ₀, hΦ₀⟩ := AutomorphicForm.CuspidalSpectrum.exists_isSlabFundamentalDomain F
  have := Wc_finiteDimensional c u d₁ d₂ T hd hcov ξ N S tys Ψ hN
  have hWm : Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ≤ cuspMemberSubmodule F Φ₀ ξ :=
    (Wc_le_cuspKFinite c u d₁ d₂ T hd hcov ξ N S tys Ψ).trans
      (AutomorphicForm.CuspidalSpectrum.cuspKFiniteSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hc hd₁
        hd hcov ξ hΦ₀)

  obtain ⟨f₀, hf₀, hsph₀, hflat₀, hinj₀⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_rightConv_injOn_of_finiteDimensional_of_le
      F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) N hN tys σ
      (Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ) inferInstance
      (fun y hy => (hWm hy).2) (Wc_le_level c u d₁ d₂ T hd hcov ξ N S tys Ψ)
      (Wc_le_cut c u d₁ d₂ T hd hcov ξ N S tys Ψ)
  obtain ⟨hbf₀, hfs₀⟩ := bifinite_and_support_of_sph tys _ f₀ hsph₀

  set V := Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ ⊓ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ with hV
  have hXV : V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys ≤ Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ :=
    inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hfin : FiniteDimensional ℂ ↥(V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys) :=
    Submodule.finiteDimensional_of_le hXV
  have hXc : V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys ≤ cuspMemberSubmodule F Φ₀ ξ := hXV.trans hWm
  have hXiso : V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys ≤
      isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys :=
    fun y hy => Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp (Submodule.mem_inf.mp
      (Submodule.mem_inf.mp hy).1).1).2, (Submodule.mem_inf.mp hy).2⟩
  have hmkX : ∀ y, y ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys →
      y ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys := by
    intro y hy
    have hyi : y ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ := (Submodule.mem_inf.mp hy).1
    exact Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr
      ⟨iso_inf_cut_le_Wc c u d₁ d₂ T hd hcov ξ N S tys Ψ hN hc hd₁ hy, hyi⟩,
        iso_le_level (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ hyi⟩, (Submodule.mem_inf.mp hy).2⟩
  have hpres : ∀ y ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys,
      rightConv F y f₀ ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys := by
    intro y hy
    exact hmkX _ (AutomorphicForm.CuspidalConstituent.rightConv_mem_isotypicCuspSubmodule_inf_archCutSubmodule
      F c u d₁ d₂ T hc hd₁ hd hcov ξ N hN S tys Ψ f₀ hf₀ hbf₀ hfs₀ y (hXiso hy))
  have hinj : ∀ y ∈ V ⊓ levelInvariantSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) N ⊓ archCutSubmodule F tys,
      rightConv F y f₀ = 0 → y = 0 := fun y hy h0 => hinj₀ y (hXV hy) h0

  obtain ⟨n, lam, hlam, E, hE, hle⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_le_iSup_rightConv_eq_smul_of_finiteDimensional
      F c u d₁ d₂ T ξ σ hσ N tys V hΦ₀ hXc hfin f₀ hf₀ hflat₀ hpres hinj
  have hxE : x ∈ ⨆ i ∈ (Finset.univ : Finset (Fin n)), E i := by
    have : (⨆ i ∈ (Finset.univ : Finset (Fin n)), E i) = ⨆ i, E i := by simp
    rw [this]; exact hle (hmkX x hx)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hxE
  exact ⟨f₀, hf₀, n, lam, hlam, fun i => (μ i : AdelicGL2 (𝓞 F) F → ℂ),
    fun i => ⟨hXiso ((hE i).1 (μ i).2), (hE i).2 _ (μ i).2⟩, hμ.symm⟩

private theorem finspec_all (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : φ ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys) :
    ∃ (f : AdelicGL2 (𝓞 F) F → ℂ) (_ : IsFactorizableTestFn F f) (n : ℕ) (lam : Fin n → ℂ)
      (_ : ∀ i, lam i ≠ 0) (ψ : Fin n → (AdelicGL2 (𝓞 F) F → ℂ)),
      (∀ i, ψ i ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ∧
        rightConv F (ψ i) f = lam i • ψ i) ∧
      φ = ∑ i, ψ i := by
  classical
  rcases le_or_gt c 0 with hc | hc
  · have hφA : IsAutomorphicFnAt F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ φ :=
      iso_le_member (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ N S Ψ hφ.1
    have hφ0 : φ = 0 :=
      AutomorphicForm.eq_zero_of_isAutomorphicFnAt_of_continuous_of_nonpos_of_lt_of_coversModCentre F c u d₁ d₂
        T hc hd hcov ξ φ hφA (continuous_of_mem_isotypicCuspSubmodule hφ.1)
    obtain ⟨f, hf, -⟩ :=
      AutomorphicForm.CuspidalConstituent.exists_rightConv_injOn_of_finiteDimensional_of_le
      F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) N hN tys 0 ⊥ inferInstance
      (fun y hy => by rw [(Submodule.mem_bot ℂ).mp hy]; exact continuous_const) bot_le bot_le
    exact ⟨f, hf, 0, Fin.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, by simp [hφ0]⟩
  rcases lt_or_ge 0 d₁ with hd₁ | hd₁
  · exact finspec_pos c u d₁ d₂ T hd hcov ξ N S tys Ψ hN hc hd₁ φ hφ
  · by_cases hφz : φ = 0
    · obtain ⟨f, hf, -⟩ :=
        AutomorphicForm.CuspidalConstituent.exists_rightConv_injOn_of_finiteDimensional_of_le
        F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) N hN tys 0 ⊥ inferInstance
        (fun y hy => by rw [(Submodule.mem_bot ℂ).mp hy]; exact continuous_const) bot_le bot_le
      exact ⟨f, hf, 0, Fin.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, by simp [hφz]⟩
    have hd₂ : 0 < d₂ := CutWindow.pos_of_coversModCentre hcov
    have hle' : d₁ ≤ d₂ / 2 := hd₁.trans (by positivity)
    have hpos' : 0 < d₂ / 2 := by positivity
    have hlt' : d₂ / 2 < d₂ := by linarith
    have hcov' : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (d₂ / 2) d₂) :=
      AutomorphicForm.coversModCentre_of_le_of_lt_of_coversModCentre F c u d₁ d₂ (d₂ / 2) T hle' hlt' hcov

    have hφ' : φ ∈ isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (d₂ / 2) d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys :=
      Submodule.mem_inf.mpr ⟨iso_antitone (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (d₂ / 2) d₂)
        (CutWindow.window_mono_left hle' T) ξ N S Ψ (Submodule.mem_inf.mp hφ).1,
        (Submodule.mem_inf.mp hφ).2⟩
    obtain ⟨f, hf, n, lam, hlam, ψ, hψ, hsum⟩ :=
      finspec_pos c u (d₂ / 2) d₂ T hlt' hcov' ξ N S tys Ψ hN hc hpos' φ hφ'

    have hne : isotypicCuspSubmodule F (productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ≠ ⊥ := by
      intro hbot
      have : φ ∈ (⊥ : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) := hbot ▸ hφ.1
      exact hφz ((Submodule.mem_bot ℂ).mp this)
    have hup := AutomorphicForm.isotypicCuspSubmodule_le_isotypicCuspSubmodule_of_le_of_ne_bot F c u d₁ d₂
      (d₂ / 2) T hc hle' hpos' hlt' hcov ξ N S Ψ hne
    exact ⟨f, hf, n, lam, hlam, ψ, fun i => ⟨Submodule.mem_inf.mpr
      ⟨hup (Submodule.mem_inf.mp (hψ i).1).1, (Submodule.mem_inf.mp (hψ i).1).2⟩, (hψ i).2⟩, hsum⟩

end Core

theorem AutomorphicForm.CuspidalConstituent.exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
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
    ∃ (f : AdelicGL2 (𝓞 F) F → ℂ) (_ : IsFactorizableTestFn F f) (n : ℕ) (lam : Fin n → ℂ) (_ : ∀ i, lam i ≠ 0)
      (ψ : Fin n → (AdelicGL2 (𝓞 F) F → ℂ)),
      (∀ i, ψ i ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ∧
        rightConv F (ψ i) f = lam i • ψ i) ∧
      φ = ∑ i, ψ i :=
  finspec_all c u d₁ d₂ T hd hcov ξ N hN S tys Ψ φ hφ

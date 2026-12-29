/-
The compact operator on the cusp subcarrier, and the submodule API around it.

Five rows closing the compact-operator story SET-AF118 opened:

* `exists_isCompactOperator_isSymmetric_lift_rightConv` (114) — the lifted right convolution is a **compact,
  symmetric** operator on the cusp subcarrier (compactness is SET-AF118's; symmetry is the Haar-measure
  invariance).
* `exists_isCuspLift_rightConv_isCompactOperator` (43) — the cusp-lift form of the same operator.
* `isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep` (182) —
  the `K`-finite part of a closed cuspidal subrepresentation, intersected along the subcarrier's subtype
  map, is a cusp subrepresentation.
* `exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc` (105) — a uniform bound for `rightConv` on the
  determinant-norm slab `[α, β]`, from the finite central covering.
* `finiteDimensional_of_forall_mem_rightConv_eq_smul` (68) — the eigenvector form of SET-AF118's
  `finiteDimensional_of_forall_mem_rightConv_eq_self` (`· = φ` replaced by `· = λ • φ`).

## The rows

* `AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv` — 114 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightConv_isCompactOperator` — 43 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep` — 182 pin `S_` lines.
* `AutomorphicForm.exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc` — 105 pin `S_` lines.
* `AutomorphicForm.finiteDimensional_of_forall_mem_rightConv_eq_smul` — 68 pin `S_` lines.

## Port deltas

The five headlines are the pin wrappers' statements verbatim; every other declaration is its pin
`S_` file's, at the pin's name, with no token in any namespace. What differs:

* **Label namespaces renamed to subject names.** The 114 row's `AutomorphicForm.CuspidalSpectrum.C8S5`
  becomes `AutomorphicForm.CuspidalSpectrum.CuspSubcarrierLift`; the 105 row's `C5aD1` becomes
  `AutomorphicForm.RightConvInvariance`; the 68 row's `AutomorphicForm.C8EigenSlice` becomes
  `AutomorphicForm.RightConvScale`.
* `toCuspSubcarrier_apply_coe` (`S_…_isSymmetric_lift_rightConv.lean`:46) is **not** restated: the port
  already holds it public as `AutomorphicForm.CuspidalSpectrum.toCuspSubcarrier_apply_coe`
  (`Cusp/SpectrumCarrier.lean`, FR-0274 forbids the duplicate full name).
* `ιc` (`S_…_isSymmetric_lift_rightConv.lean`:38) is **not** ported: nothing in this module or in the
  pin's own proof of the five rows consumes it.
* `centralScalar_mul_comm` (`S_…_ideleNorm_det_mem_Icc.lean`:25) is **not** restated: the port holds it
  public as `AutomorphicForm.centralScalar_mul_comm` (`Adelic/Basic.lean`), with the two sides of the
  equation exchanged, so the 105 row's proof rewrites with `← centralScalar_mul_comm`.
* The 182 row's statement keeps the wrapper's `hd`/`hcov`, which its proof does not use: the bindings
  stay and a declaration-scoped `set_option linter.unusedVariables false in` silences the linter (the
  precedent of `Cusp/SpectrumCarrierAPI.lean`). Its proof also drops the pin's unused `set KF`/`set VM`
  abbreviations; the statement is untouched.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isCompactOperator_isSymmetric_lift_rightConv.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isCuspLift_rightConv_isCompactOperator.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_finiteDimensional_of_forall_mem_rightConv_eq_smul.lean>

spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isCompactOperator_isSymmetric_lift_rightConv.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_isCompactOperator_isSymmetric_lift_rightConv.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isCuspLift_rightConv_isCompactOperator.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_isCuspLift_rightConv_isCompactOperator.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep.lean
spec-pin: Theorems/Thm_AutomorphicForm_exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc.lean
spec-pin: Theorems/Thm_AutomorphicForm_finiteDimensional_of_forall_mem_rightConv_eq_smul.lean
spec-pin: P2M/Sol/S_AutomorphicForm_finiteDimensional_of_forall_mem_rightConv_eq_smul.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchApproximation
public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentModulus
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.RightConvSubmoduleStability
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrier
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumConvAction
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumLift
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumSubrep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumTranslation
public import FLTForHuman.AutomorphicForm.Adelic.IsotypicCuspSpace
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.FiniteCover
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.RightConvWindowBound
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCovering
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCoveringTheorems
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal Filter Topology
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

namespace AutomorphicForm
namespace CuspidalSpectrum
namespace CuspSubcarrierLift

variable {F : Type} [Field F] [NumberField F]

theorem cuspMember_le_member (Φ₀ : Set (AdelicGL2 (𝓞 F) F)) (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) :
    cuspMemberSubmodule F Φ₀ ξ ≤ memberSubmodule F Φ₀ ξ := fun _ h => h.1.1.1

theorem cuspMember_le_contMember (Φ₀ : Set (AdelicGL2 (𝓞 F) F)) (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) :
    cuspMemberSubmodule F Φ₀ ξ ≤ contMemberSubmodule F Φ₀ ξ := fun _ h => ⟨h.1.1.1, h.2⟩

/-- Two lifts of one operator agree on the cusp subcarrier: they agree on the dense image of the
cusp member submodule, and both are continuous. -/
theorem eqOn_cuspSubcarrier_of_isLift {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)}
    (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) (σ : ℝ) (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    {Tfun : (AdelicGL2 (𝓞 F) F → ℂ) → (AdelicGL2 (𝓞 F) F → ℂ)} {T T' : Carrier F Φ₀ σ →L[ℂ] Carrier F Φ₀ σ}
    (hT : IsLift F hΦ₀ σ ξ Tfun T) (hT' : IsLift F hΦ₀ σ ξ Tfun T') :
    ∀ v ∈ cuspSubcarrier F hΦ₀ σ ξ, T v = T' v := by
  intro v hv
  have key : Set.EqOn T T' ((Submodule.map (toCarrier F hΦ₀ σ ξ)
      (Submodule.comap (memberSubmodule F Φ₀ ξ).subtype (cuspMemberSubmodule F Φ₀ ξ))) :
        Set (Carrier F Φ₀ σ)) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    have hψc : (ψ : AdelicGL2 (𝓞 F) F → ℂ) ∈ contMemberSubmodule F Φ₀ ξ := ⟨ψ.2, hψ.2⟩
    have e1 := hT.comm (ψ : AdelicGL2 (𝓞 F) F → ℂ) hψc
    have e2 := hT'.comm (ψ : AdelicGL2 (𝓞 F) F → ℂ) hψc
    have hψeq : (⟨(ψ : AdelicGL2 (𝓞 F) F → ℂ), hψc.1⟩ : ↥(memberSubmodule F Φ₀ ξ)) = ψ := Subtype.ext rfl
    rw [hψeq] at e1 e2
    show T (toCarrier F hΦ₀ σ ξ ψ) = T' (toCarrier F hΦ₀ σ ξ ψ)
    rw [e1, e2]
  have hcl := key.closure T.continuous T'.continuous
  have hv' : v ∈ closure ((Submodule.map (toCarrier F hΦ₀ σ ξ)
      (Submodule.comap (memberSubmodule F Φ₀ ξ).subtype (cuspMemberSubmodule F Φ₀ ξ))) : Set (Carrier F Φ₀ σ)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact hcl hv'

end CuspSubcarrierLift

theorem exists_isCompactOperator_isSymmetric_lift_rightConv
    (F : Type) [Field F] [NumberField F] {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (σ : ℝ) (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (hσ : HasModulus F ξ σ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) (hflat : flat F σ f = f) :
    ∃ Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →L[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ),
      IsCompactOperator Tc ∧ (Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →ₗ[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ)).IsSymmetric ∧
      ∀ (φ : ↥(cuspMemberSubmodule F Φ₀ ξ)) (hφ' : rightConv F φ f ∈ cuspMemberSubmodule F Φ₀ ξ),
        Tc (toCuspSubcarrier F hΦ₀ σ ξ φ) = toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F φ f, hφ'⟩ := by
  obtain ⟨hfc, hfs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn F f hf
  obtain ⟨T, T', hT, hT', hadj⟩ := exists_isLift_rightConv F α β Φ₀ hΦ₀ σ ξ hσ f hfc hfs
  rw [hflat] at hT'
  have hinv := (fun v hv => apply_mem_cuspSubcarrier_of_isLift_rightConv F hΦ₀ σ ξ hσ f hf T hT v hv)
  have heq := CuspSubcarrierLift.eqOn_cuspSubcarrier_of_isLift hΦ₀ σ ξ hT hT'
  set E := cuspSubcarrier F hΦ₀ σ ξ with hE
  let Tc : ↥E →L[ℂ] ↥E := T.restrict hinv
  refine ⟨Tc, ?_, ?_, ?_⟩
  ·
    have hcpt := isCompactOperator_lift_rightConv_comp_cuspSubcarrier F α β Φ₀ hΦ₀ σ ξ hσ f hf T hT
    have hclosed : IsClosed (E : Set (Carrier F Φ₀ σ)) := by
      rw [hE]; exact Submodule.isClosed_topologicalClosure _
    have := hcpt.codRestrict (V := E) (fun x => hinv x x.2) hclosed
    exact this
  ·
    intro x y
    show inner ℂ ((Tc x : ↥E) : Carrier F Φ₀ σ) (y : Carrier F Φ₀ σ) =
      inner ℂ (x : Carrier F Φ₀ σ) ((Tc y : ↥E) : Carrier F Φ₀ σ)
    have e1 : ((Tc x : ↥E) : Carrier F Φ₀ σ) = T x := rfl
    have e2 : ((Tc y : ↥E) : Carrier F Φ₀ σ) = T y := rfl
    rw [e1, e2, ← ContinuousLinearMap.adjoint_inner_right, hadj, ← heq y y.2]
  · intro φ hφ'
    apply Subtype.ext
    show T (toCuspSubcarrier F hΦ₀ σ ξ φ : Carrier F Φ₀ σ) = _
    rw [toCuspSubcarrier_apply_coe, toCuspSubcarrier_apply_coe]
    have hφc : (φ : AdelicGL2 (𝓞 F) F → ℂ) ∈ contMemberSubmodule F Φ₀ ξ :=
      CuspSubcarrierLift.cuspMember_le_contMember Φ₀ ξ φ.2
    have := hT.comm (φ : AdelicGL2 (𝓞 F) F → ℂ) hφc
    exact this

end CuspidalSpectrum
end AutomorphicForm

namespace AutomorphicForm
namespace CuspidalSpectrum

theorem exists_isCuspLift_rightConv_isCompactOperator
    (F : Type) [Field F] [NumberField F] {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)}
    (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) (σ : ℝ)
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (hσ : HasModulus F ξ σ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) :
    ∃ Tc : ↥(cuspSubcarrier F hΦ₀ σ ξ) →L[ℂ] ↥(cuspSubcarrier F hΦ₀ σ ξ),
      IsCuspLift F hΦ₀ σ ξ (fun φ => rightConv F φ f) Tc ∧ IsCompactOperator Tc := by
  haveI : CompleteSpace ↥(cuspSubcarrier F hΦ₀ σ ξ) := by
    unfold cuspSubcarrier; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨hgc, hgs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn F f hf
  obtain ⟨T, T', hT, -, -⟩ := exists_isLift_rightConv F α β Φ₀ hΦ₀ σ ξ hσ f hgc hgs
  have hmem : ∀ v : ↥(cuspSubcarrier F hΦ₀ σ ξ), (T.comp (cuspSubcarrier F hΦ₀ σ ξ).subtypeL) v ∈
      cuspSubcarrier F hΦ₀ σ ξ := fun v =>
    apply_mem_cuspSubcarrier_of_isLift_rightConv F hΦ₀ σ ξ hσ f hf T hT v v.2
  have hclosed : IsClosed ((cuspSubcarrier F hΦ₀ σ ξ : Submodule ℂ (Carrier F Φ₀ σ)) : Set (Carrier F Φ₀ σ)) := by
    unfold cuspSubcarrier; exact Submodule.isClosed_topologicalClosure _
  refine ⟨(T.comp (cuspSubcarrier F hΦ₀ σ ξ).subtypeL).codRestrict (cuspSubcarrier F hΦ₀ σ ξ) hmem, ?_, ?_⟩
  · intro φ h
    apply Subtype.ext
    show T (toCuspSubcarrier F hΦ₀ σ ξ φ : Carrier F Φ₀ σ) =
      (toCuspSubcarrier F hΦ₀ σ ξ ⟨rightConv F φ f, h⟩ : Carrier F Φ₀ σ)
    rw [toCuspSubcarrier_apply_coe, toCuspSubcarrier_apply_coe]
    exact hT.comm φ ⟨φ.2.1.1.1, φ.2.2⟩
  · exact (isCompactOperator_lift_rightConv_comp_cuspSubcarrier F α β Φ₀ hΦ₀ σ ξ hσ f hf T hT).codRestrict
      hmem hclosed

end CuspidalSpectrum
end AutomorphicForm

namespace AutomorphicForm
namespace CuspidalSpectrum

-- The pin's statement keeps `hd` and `hcov` in the wrapper's hypothesis block although its proof
-- does not use them; the bindings stay and only the unused-variable linter is silenced.
set_option linter.unusedVariables false in
theorem isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (σ : ℝ) (hσ : HasModulus F ξ σ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (M : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hM : IsClosedCuspSubrep F hΦ₀ σ ξ M) :
    IsCuspSubrep F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ
      (cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ ⊓
        Submodule.map (cuspMemberSubmodule F Φ₀ ξ).subtype (Submodule.comap (toCuspSubcarrier F hΦ₀ σ ξ) M)) := by
  classical
  set pins := productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F) with hpins
  refine ⟨inf_le_left, ?_, ?_, ?_⟩
  ·
    rintro g hg ψ ⟨hψK, hψV⟩
    obtain ⟨hψm, hψM⟩ := (AutomorphicForm.CuspidalSpectrum.mem_map_subtype_comap_iff hΦ₀ σ ξ M ψ).mp hψV
    have hm' : rightTranslate F g ψ ∈ cuspMemberSubmodule F Φ₀ ξ :=
      AutomorphicForm.CuspidalSpectrum.rightTranslate_mem_cuspMemberSubmodule F hΦ₀ ξ g ψ hψm
    obtain ⟨S, hS, -⟩ :=
      AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightTranslate_and_norm_le F hΦ₀ σ ξ hσ g
    refine ⟨AutomorphicForm.CuspidalSpectrum.rightTranslate_fin_mem_cuspKFiniteSubmodule F pins ξ hψK hg,
      (AutomorphicForm.CuspidalSpectrum.mem_map_subtype_comap_iff hΦ₀ σ ξ M _).mpr ⟨hm', ?_⟩⟩
    exact AutomorphicForm.CuspidalSpectrum.toCuspSubcarrier_mem_of_isCuspLift hΦ₀ σ ξ M _ S hS
      (hM.map_le_of_rightTranslate_fin g hg S hS) hψm hψM hm'
  ·
    rintro w k ψ ⟨hψK, hψV⟩
    obtain ⟨hψm, hψM⟩ := (AutomorphicForm.CuspidalSpectrum.mem_map_subtype_comap_iff hΦ₀ σ ξ M ψ).mp hψV
    have hm' : rightTranslate F (rowIsometryInclAt₀ F w k) ψ ∈ cuspMemberSubmodule F Φ₀ ξ :=
      AutomorphicForm.CuspidalSpectrum.rightTranslate_mem_cuspMemberSubmodule F hΦ₀ ξ _ ψ hψm
    obtain ⟨S, hS, -⟩ :=
      AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightTranslate_and_norm_le F hΦ₀ σ ξ hσ
        (rowIsometryInclAt₀ F w k)
    refine ⟨rightTranslate_rowIsometryInclAt₀_mem_cuspKFiniteSubmodule F pins ξ hψK w k,
      (AutomorphicForm.CuspidalSpectrum.mem_map_subtype_comap_iff hΦ₀ σ ξ M _).mpr ⟨hm', ?_⟩⟩
    exact AutomorphicForm.CuspidalSpectrum.toCuspSubcarrier_mem_of_isCuspLift hΦ₀ σ ξ M _ S hS
      (hM.map_le_of_rightTranslate_arch w k S hS) hψm hψM hm'
  ·
    rintro f tys hf hft ψ ⟨hψK, hψV⟩
    obtain ⟨hψm, hψM⟩ := (AutomorphicForm.CuspidalSpectrum.mem_map_subtype_comap_iff hΦ₀ σ ξ M ψ).mp hψV
    have hm' : rightConv F ψ f ∈ cuspMemberSubmodule F Φ₀ ξ :=
      AutomorphicForm.CuspidalSpectrum.rightConv_mem_cuspMemberSubmodule F hΦ₀ ξ f hf ψ hψm
    obtain ⟨S, hS⟩ := AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightConv hΦ₀ σ ξ hσ f hf
    refine ⟨?_, (AutomorphicForm.CuspidalSpectrum.mem_map_subtype_comap_iff hΦ₀ σ ξ M _).mpr ⟨hm', ?_⟩⟩
    · exact AutomorphicForm.CuspidalSpectrum.rightConv_mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_isArchBiFinite
        F c u d₁ d₂ T hc hd₁ ξ hΦ₀ tys f hf hft ψ hψm
    · exact AutomorphicForm.CuspidalSpectrum.toCuspSubcarrier_mem_of_isCuspLift hΦ₀ σ ξ M _ S hS
        (hM.map_le_of_rightConv f tys hf hft S hS) hψm hψM hm'

end CuspidalSpectrum
end AutomorphicForm

namespace AutomorphicForm
namespace RightConvInvariance

variable {F : Type} [Field F] [NumberField F]

/-- `rightConv` of a left-`GL₂(K)`-invariant function is left-`GL₂(K)`-invariant. -/
theorem rightConv_globalPoints_mul {φ : AdelicGL2 (𝓞 F) F → ℂ}
    (hφ : ∀ (γ : GL (Fin 2) F) (g : AdelicGL2 (𝓞 F) F), φ (globalPoints (𝓞 F) F γ * g) = φ g)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (γ : GL (Fin 2) F) (g : AdelicGL2 (𝓞 F) F) :
    rightConv F φ f (globalPoints (𝓞 F) F γ * g) = rightConv F φ f g := by
  rw [← rightConv_comp_mul_left]
  congr 1
  funext x
  exact hφ γ x

/-- `rightConv` of a central-character eigenfunction is again an eigenfunction with the same
character. -/
theorem rightConv_centralScalar_mul {φ : AdelicGL2 (𝓞 F) F → ℂ} {z : (AdeleRing (𝓞 F) F)ˣ} {cz : ℂ}
    (hφ : ∀ g : AdelicGL2 (𝓞 F) F, φ (centralScalar (𝓞 F) F z * g) = cz * φ g)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (g : AdelicGL2 (𝓞 F) F) :
    rightConv F φ f (centralScalar (𝓞 F) F z * g) = cz * rightConv F φ f g := by
  rw [← rightConv_comp_mul_left]
  simp only [rightConv, hφ, mul_assoc]
  exact integral_const_mul _ _

end RightConvInvariance

theorem exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc
    (F : Type) [Field F] [NumberField F]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : IsCuspAutomorphicFnAt F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f)
    (α β : ℝ) (hα : 0 < α) :
    ∃ M : ℝ, ∀ g : AdelicGL2 (𝓞 F) F,
      ideleNorm F (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β → ‖rightConv F φ f g‖ ≤ M := by
  classical

  have hls : IsLsXiFunction (𝓞 F) F _ ξ φ := by
    letI := (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).mS
    exact ((lsXiMemberAt_iff _ _ _ _ ξ _ φ).mp hφ.1).1
  have hZ : ∀ n : (AdeleRing (𝓞 F) F)ˣ, n ∈ (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z := fun n => by
    rw [productionPinsOf_Z]; exact Subgroup.mem_top n

  obtain ⟨T₀, c₀, hc₀, u₀, hcov₀⟩ :=
    AutomorphicForm.SiegelCovering.exists_finset_coversModCentre_iUnion_mul_centreCutSiegelSet F
  have hcov₁ := hcov₀ 1 2 two_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_finset_central_slab_covering_of_coversModCentre F c₀ u₀ 1 2 T₀
    (by norm_num) hcov₁ α β hα

  obtain ⟨C', hC'⟩ :=
    (isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre F c u d₁ d₂ T
      hd hcov ξ φ hφ hcont f hf) c₀ u₀ 1 2 T₀ hc₀ one_pos
  refine ⟨(∑ n ∈ N, ‖((ξ ⟨n, hZ n⟩ : ℂˣ) : ℂ)‖) * max C' 0, fun g hg => ?_⟩
  obtain ⟨γ, n, hn, x, hx, hmem⟩ := hN g hg
  obtain ⟨s, hs, hsg⟩ := hmem

  have hsg' : s * (centralScalar (𝓞 F) F n * x) = globalPoints (𝓞 F) F γ * g := hsg
  have h1 : rightConv F φ f g = ((ξ ⟨n, hZ n⟩ : ℂˣ) : ℂ) * rightConv F φ f (s * x) := by
    rw [← RightConvInvariance.rightConv_globalPoints_mul hls.left_invariant f γ g, ← hsg', ← mul_assoc,
      ← centralScalar_mul_comm, mul_assoc]
    exact RightConvInvariance.rightConv_centralScalar_mul (fun g' => hls.central_transform ⟨n, hZ n⟩ g') f
      (s * x)
  have h2 : ‖rightConv F φ f (s * x)‖ ≤ max C' 0 :=
    (hC' (s * x) (Set.mem_iUnion₂.mpr ⟨x, hx, s, hs, rfl⟩)).trans (le_max_left _ _)
  have h3 : ‖((ξ ⟨n, hZ n⟩ : ℂˣ) : ℂ)‖ ≤ ∑ m ∈ N, ‖((ξ ⟨m, hZ m⟩ : ℂˣ) : ℂ)‖ :=
    Finset.single_le_sum (f := fun m => ‖((ξ ⟨m, hZ m⟩ : ℂˣ) : ℂ)‖) (fun _ _ => norm_nonneg _) hn
  rw [h1, norm_mul]
  exact mul_le_mul h3 h2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

end AutomorphicForm

namespace AutomorphicForm
namespace RightConvScale

variable {F : Type} [Field F] [NumberField F]

theorem isFactorizableTestFn_const_smul {f : AdelicGL2 (𝓞 F) F → ℂ} (hf : IsFactorizableTestFn F f) (a : ℂ) :
    IsFactorizableTestFn F (fun x => a * f x) := by
  obtain ⟨fa, ff, ⟨⟨Φ, hΦ, hfaΦ⟩, hsupp⟩, hff, hfac⟩ := hf
  refine ⟨fun y => a * fa y, ff, ⟨⟨fun e => a * Φ e, contDiff_const.mul hΦ, fun g => by
      show a * fa g = a * Φ (archEntries F g); rw [hfaΦ]⟩, ?_⟩, hff,
    fun g => by show a * f g = a * fa (glArch (𝓞 F) F g) * ff (glFin (𝓞 F) F g); rw [hfac, mul_assoc]⟩
  exact hsupp.mul_left

theorem rightConv_const_mul_right (φ f : AdelicGL2 (𝓞 F) F → ℂ) (a : ℂ) (g : AdelicGL2 (𝓞 F) F) :
    rightConv F φ (fun x => a * f x) g = a * rightConv F φ f g := by
  simp only [rightConv]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

end RightConvScale

theorem finiteDimensional_of_forall_mem_rightConv_eq_smul
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁)
    (hd : d₁ < d₂) (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f)
    (lam : ℂ) (hlam : lam ≠ 0)
    (E : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    (hE : ∀ φ ∈ E, IsSmoothCuspAutomorphicFnAt F
        (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ φ ∧
      Continuous φ ∧ rightConv F φ f = lam • φ) :
    FiniteDimensional ℂ ↥E := by
  refine finiteDimensional_of_forall_mem_rightConv_eq_self F c u d₁ d₂ T hc hd₁ hd hcov ξ
    (fun x => lam⁻¹ * f x) (RightConvScale.isFactorizableTestFn_const_smul hf lam⁻¹) E
    fun φ hφ => ?_
  obtain ⟨h1, h2, h3⟩ := hE φ hφ
  refine ⟨h1, h2, ?_⟩
  funext g
  rw [RightConvScale.rightConv_const_mul_right, h3, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ hlam]

end AutomorphicForm

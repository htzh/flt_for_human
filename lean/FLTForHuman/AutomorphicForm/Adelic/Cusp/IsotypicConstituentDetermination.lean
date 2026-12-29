/-
  An isotypic cusp submodule is spanned by the constituents that meet it, on the cut.

    The isotypic part of the cusp space, cut by the archimedean type family, is contained in the
    supremum of the cusp constituents that meet it and whose own cut is non-zero; and conversely an
    arithmetic genuine cusp realizable Hecke eigensystem yields such a constituent carrying the
    isotypic vector.  The two rows are the `iSup`-form of the constituent determination and its
    arithmetic instantiation.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent.lean` and `P2M/Sol/S_AutomorphicForm_isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent.lean`.
  `Theorems/Thm_AutomorphicForm_exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable.lean` and `P2M/Sol/S_AutomorphicForm_exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable.lean`.

  ## Port deltas

  (filled by the order that proves the rows)

  spec-pin: Theorems/Thm_AutomorphicForm_isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent.lean
  spec-pin: Theorems/Thm_AutomorphicForm_exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.RationalCentreHaar
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutDerivBounds
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutRightConvDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentDetermination
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ArchTypeCutIsotypic
public import FLTForHuman.AutomorphicForm.Adelic.IsotypicArchType
public import FLTForHuman.LanglandsTunnell.IsotypicCuspSubmodule

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent
open IsDedekindDomain NumberField.AdelicHaar NumberField.SiegelVolume

noncomputable section

theorem AutomorphicForm.isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂) (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ) :
    isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys ≤
      ⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
        (_ : IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ N S Ψ V ∧
              V ⊓ archCutSubmodule F tys ≠ ⊥), V := by
  classical
  intro φ hφ
  rcases eq_or_ne N ⊥ with rfl | hN
  · have h0 : φ ∈ (⊥ : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) := by
      rw [← AutomorphicForm.isotypicCuspSubmodule_bot_eq_bot_of_productionPinsOf F
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) (adelicBox F) ξ S Ψ]
      exact hφ.1
    rw [(Submodule.mem_bot ℂ).mp h0]
    exact Submodule.zero_mem _
  obtain ⟨f, hf, n, lam, hlam, ψ, hψ, rfl⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule
      F c u d₁ d₂ T hd hcov ξ N hN S tys Ψ φ hφ
  exact Submodule.sum_mem _ fun i _ =>
    AutomorphicForm.CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul
      F c u d₁ d₂ T hd hcov ξ N hN S tys Ψ f hf (lam i) (hlam i) (ψ i) (hψ i).1 (hψ i).2

theorem AutomorphicForm.exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
      (S : Finset (HeightOneSpectrum (𝓞 K))) (tys : AutomorphicForm.ArchTypeFamily K)
      (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ)) (φ : AdelicGL2 (𝓞 K) K → ℂ),
      IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V ∧ φ ∈ V ∧ φ ≠ 0 ∧
        IsIsotypicCuspFormAt K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ Θ.level S Θ φ ∧ φ ∈ archCutSubmodule K tys := by
  obtain ⟨R, hR⟩ := hΘ
  have hne := R.isotypicCuspSubmodule_ne_bot hR
  obtain ⟨tys, htys⟩ :=
    AutomorphicForm.exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot K c u d₁ d₂ T
      hc hd₁ hcov R.centralChar Θ.level Θ.level_ne_bot R.exceptionalSet Θ hne
  obtain ⟨ψ, hψmem, hψ0⟩ := (Submodule.ne_bot_iff _).1 htys
  obtain ⟨hψI, hψT⟩ := Submodule.mem_inf.1 hψmem
  have hdict := AutomorphicForm.isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent K
    c u d₁ d₂ T hd hcov R.centralChar Θ.level R.exceptionalSet tys Θ
  obtain ⟨𝒱, h𝒱, hle⟩ := AutomorphicForm.exists_finset_isCuspConstituent_le_iSup_of_cuspConstituentMeets K
    c u d₁ d₂ T hd hcov R.centralChar Θ.level Θ.level_ne_bot R.exceptionalSet Θ
  have hsupeq : (⨆ W ∈ 𝒱, W) ≤ 𝒱.sup id := by
    rw [Finset.sup_eq_iSup]
    exact le_rfl
  have h2 := hdict.trans (iSup_le fun V => iSup_le fun hV => (hle V hV.1 hV.2.1).trans hsupeq)
  have hmem : ψ ∈ 𝒱.sup id := h2 hψmem
  obtain ⟨V, hV𝒱, hVne⟩ :=
    LanglandsTunnell.exists_mem_finset_inf_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot_of_mem_sup K
      c u d₁ d₂ T R.centralChar Θ.level R.exceptionalSet Θ tys 𝒱 h𝒱 ψ hmem hψI hψT hψ0
  obtain ⟨φ, hφmem, hφ0⟩ := (Submodule.ne_bot_iff _).1 hVne
  obtain ⟨hφVI, hφT⟩ := Submodule.mem_inf.1 hφmem
  obtain ⟨hφV, hφI⟩ := Submodule.mem_inf.1 hφVI
  have hiso := AutomorphicForm.isIsotypicCuspFormAt_of_mem_isotypicCuspSubmodule K _ _ _
    R.centralChar Θ.level R.exceptionalSet Θ φ hφI hφ0
  exact ⟨R.centralChar, R.exceptionalSet, tys, V, φ, h𝒱 V hV𝒱, hφV, hφ0, hiso, hφT⟩

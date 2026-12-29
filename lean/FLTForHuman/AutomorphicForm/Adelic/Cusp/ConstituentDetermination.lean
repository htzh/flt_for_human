/-
Determination and realization of cusp constituents.

Two rows about what a cusp constituent *is*:

* `AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre` — two cusp
  constituents that meet the same spectral data (the same level ideal `N`, the same finite set `S` of
  places and the same Hecke eigensystem `Ψ`, over one ample centre-cut window) are equal. A constituent
  is determined, not merely bounded, by its spectral data.
* `AutomorphicForm.CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep`
  — every irreducible cuspidal subrepresentation `M` of the cusp subcarrier has a cusp constituent `V`
  such that a `K`-finite cusp vector lies in `V` exactly when its subcarrier class lies in `M`. The
  converse direction of the correspondence between constituents and irreducible subrepresentations.

## The rows

* `AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre` — 340 pin `S_` lines.
* `AutomorphicForm.CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep` — 251 pin `S_` lines.

The first is a uniqueness statement for the cuspidal part of the spectrum — the input that lets the
spectral argument identify two constituents built by different routes. The second is its converse
half: the `K`-finite part of a constituent is the preimage of an irreducible subrepresentation.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep.lean>

spec-pin: Theorems/Thm_AutomorphicForm_eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre.lean
spec-pin: P2M/Sol/S_AutomorphicForm_eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalSpectrum_exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalSpectrum_exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep.lean
  spec-pin: Theorems/Thm_AutomorphicForm_exists_finset_isCuspConstituent_le_iSup_of_cuspConstituentMeets.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_exists_finset_isCuspConstituent_le_iSup_of_cuspConstituentMeets.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ArchTypeSpan
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CentreCutVanishing
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentCutFiniteness
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.IrreducibleSpine
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.LevelSphericalEigenvector
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.RightConvSubmoduleStability
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumConstituentClosure
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumEigenspaceDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumSubrep
public import FLTForHuman.AutomorphicForm.Adelic.DetNormSlab
public import FLTForHuman.AutomorphicForm.Adelic.KfSmoothReduction
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RationalCentreHaar
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.AmpleWindowComparison
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.CentreCutCover
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.WindowCriterion

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal AutomorphicForm.CuspidalConstituent
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

/-! ## Nesting: shrinking the centre-cut window

The whole determination argument runs at a window narrower than the one the constituent was built
at, so the first block is bookkeeping: a smooth cusp form, the `K`-finite cusp span, the constituent
predicate and the isotypic condition all transport to a smaller window, and the union of right
translates of a window shrinks with it. -/

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

/-- A smooth cusp form for a window is a smooth cusp form for every smaller window; the `L²` bound
is the only part that moves. -/
theorem isSmoothCuspAutomorphicFnAt_of_subset {D D' : Set (AdelicGL2 (𝓞 F) F)} (hDD' : D' ⊆ D)
    (U : Ideal (𝓞 F) → Subgroup (AdelicGL2 (𝓞 F) F)) (gen : HeightOneSpectrum (𝓞 F) → AdelicGL2 (𝓞 F) F)
    (B : Set (AdeleRing (𝓞 F) F))
    (ξ : (productionPinsOf F D U gen B).Z →* ℂˣ) {φ : AdelicGL2 (𝓞 F) F → ℂ}
    (h : IsSmoothCuspAutomorphicFnAt F (productionPinsOf F D U gen B) ξ φ) :
    IsSmoothCuspAutomorphicFnAt F (productionPinsOf F D' U gen B) ξ φ := by
  obtain ⟨⟨hA, hC⟩, hK⟩ := h
  refine ⟨⟨?_, hC⟩, hK⟩
  have hA' := (lsXiMemberAt_iff (𝓞 F) F (adelicGLHaar (Fin 2) (𝓞 F) F) ⊤ ξ D φ).mp hA
  exact (lsXiMemberAt_iff (𝓞 F) F (adelicGLHaar (Fin 2) (𝓞 F) F) ⊤ ξ D' φ).mpr
    ⟨hA'.1, hA'.2.mono_measure (Measure.restrict_mono_set _ hDD')⟩

/-- The `K`-finite cusp span is monotone in the window: shrinking the window keeps the span. -/
theorem cuspKFiniteSubmodule_le_of_subset {D D' : Set (AdelicGL2 (𝓞 F) F)} (hDD' : D' ⊆ D)
    (U : Ideal (𝓞 F) → Subgroup (AdelicGL2 (𝓞 F) F)) (gen : HeightOneSpectrum (𝓞 F) → AdelicGL2 (𝓞 F) F)
    (B : Set (AdeleRing (𝓞 F) F))
    (ξ : (productionPinsOf F D U gen B).Z →* ℂˣ) :
    CuspidalConstituent.cuspKFiniteSubmodule F (productionPinsOf F D U gen B) ξ ≤
      CuspidalConstituent.cuspKFiniteSubmodule F (productionPinsOf F D' U gen B) ξ := by
  refine Submodule.span_mono ?_
  rintro φ ⟨hsat, hc, htys⟩
  exact ⟨fun g => isSmoothCuspAutomorphicFnAt_of_subset F hDD' U gen B ξ (hsat g), hc, htys⟩

/-- A constituent for a window is a constituent for a smaller window, provided its span stays
inside the `K`-finite span there. -/
theorem isCuspConstituent_of_le {D : Set (AdelicGL2 (𝓞 F) F)} (D' : Set (AdelicGL2 (𝓞 F) F))
    (U : Ideal (𝓞 F) → Subgroup (AdelicGL2 (𝓞 F) F)) (gen : HeightOneSpectrum (𝓞 F) → AdelicGL2 (𝓞 F) F)
    (B : Set (AdeleRing (𝓞 F) F))
    (ξ : (productionPinsOf F D U gen B).Z →* ℂˣ) {V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)}
    (hV : CuspidalConstituent.IsCuspConstituent F (productionPinsOf F D U gen B) ξ V)
    (hle : V ≤ CuspidalConstituent.cuspKFiniteSubmodule F (productionPinsOf F D' U gen B) ξ) :
    CuspidalConstituent.IsCuspConstituent F (productionPinsOf F D' U gen B) ξ V := by
  obtain ⟨hsub, hne, hmin⟩ := hV
  refine ⟨⟨hle, hsub.rightTranslate_fin_mem, hsub.rightTranslate_arch_mem, hsub.rightConv_mem⟩, hne, ?_⟩
  intro W hW hWV
  exact hmin W ⟨hWV.trans hsub.le, hW.rightTranslate_fin_mem, hW.rightTranslate_arch_mem,
    hW.rightConv_mem⟩ hWV

/-- The isotypic condition at a smaller window: only the smooth-cusp part changes. -/
theorem isIsotypicCuspFormAt_of_isSmoothCuspAutomorphicFnAt {D : Set (AdelicGL2 (𝓞 F) F)}
    (D' : Set (AdelicGL2 (𝓞 F) F))
    (U : Ideal (𝓞 F) → Subgroup (AdelicGL2 (𝓞 F) F)) (gen : HeightOneSpectrum (𝓞 F) → AdelicGL2 (𝓞 F) F)
    (B : Set (AdeleRing (𝓞 F) F))
    (ξ : (productionPinsOf F D U gen B).Z →* ℂˣ) {N : Ideal (𝓞 F)} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {Ψ : HeckeEigensystem F ℂ} {φ : AdelicGL2 (𝓞 F) F → ℂ}
    (h : IsIsotypicCuspFormAt F (productionPinsOf F D U gen B) ξ N S Ψ φ)
    (hs : IsSmoothCuspAutomorphicFnAt F (productionPinsOf F D' U gen B) ξ φ) :
    IsIsotypicCuspFormAt F (productionPinsOf F D' U gen B) ξ N S Ψ φ :=
  ⟨hs, h.continuous, h.level_invariant, h.hecke_eigen, h.central_eigen⟩

/-- Re-homing a smooth cusp realization of an eigensystem to a smaller window: the function, its
central character, its level invariance and its eigen-conditions are unchanged. -/
noncomputable def SmoothCuspRealizationAt.rehome {D : Set (AdelicGL2 (𝓞 F) F)}
    (D' : Set (AdelicGL2 (𝓞 F) F))
    (U : Ideal (𝓞 F) → Subgroup (AdelicGL2 (𝓞 F) F)) (gen : HeightOneSpectrum (𝓞 F) → AdelicGL2 (𝓞 F) F)
    (B : Set (AdeleRing (𝓞 F) F)) {Φ : HeckeEigensystem F ℂ}
    (R : SmoothCuspRealizationAt F (productionPinsOf F D U gen B) Φ)
    (hs : IsSmoothCuspAutomorphicFnAt F (productionPinsOf F D' U gen B) R.centralChar R.toFun) :
    SmoothCuspRealizationAt F (productionPinsOf F D' U gen B) Φ where
  toFun := R.toFun
  exists_ne_zero := R.exists_ne_zero
  centralChar := R.centralChar
  smoothCusp := hs
  level_invariant := R.level_invariant
  exceptionalSet := R.exceptionalSet
  hecke_eigen := R.hecke_eigen
  central_eigen := R.central_eigen

/-- A union of right translates of `S` is contained in the corresponding union for `S' ⊇ S`. -/
theorem iUnion_image_mul_mono {S S' : Set (AdelicGL2 (𝓞 F) F)} (h : S ⊆ S')
    (T : Finset (AdelicGL2 (𝓞 F) F)) :
    (⋃ x ∈ T, (· * x) '' S) ⊆ ⋃ x ∈ T, (· * x) '' S' :=
  Set.iUnion₂_mono fun _ _ => Set.image_mono h

/-- Enlarging the lower cut bound shrinks the centre-cut Siegel set. -/
theorem centreCutSiegelSet_subset_of_le (c u : ℝ) {d₁ d₁' : ℝ} (d₂ : ℝ) (h : d₁ ≤ d₁') :
    centreCutSiegelSet F c u d₁' d₂ ⊆ centreCutSiegelSet F c u d₁ d₂ :=
  fun _ hg => ⟨hg.1, hg.2.1, hg.2.2.1, fun w => ⟨h.trans (hg.2.2.2 w).1, (hg.2.2.2 w).2⟩⟩

namespace ArchTypeFamily

/-- Concatenation of archimedean type families: the archimedean types of the two families, gathered
over the same place. -/
noncomputable def append (t₁ t₂ : ArchTypeFamily F) : ArchTypeFamily F where
  card w := t₁.card w + t₂.card w
  rep w := Fin.append (t₁.rep w) (t₂.rep w)

end ArchTypeFamily

/-- The archimedean cut of `t₁` is contained in the cut of the concatenation. -/
theorem archCutSubmodule_le_append_left (t₁ t₂ : ArchTypeFamily F) :
    archCutSubmodule F t₁ ≤ archCutSubmodule F (ArchTypeFamily.append F t₁ t₂) := by
  intro f hf
  rw [mem_archCutSubmodule_iff] at hf ⊢
  intro w
  have hle : (⨆ i, archTypeSubmoduleAt F w (t₁.rep w i))
      ≤ ⨆ j, archTypeSubmoduleAt F w ((ArchTypeFamily.append F t₁ t₂).rep w j) :=
    iSup_le fun i => le_iSup_of_le (Fin.castAdd (t₂.card w) i) (le_of_eq (by
      show archTypeSubmoduleAt F w (t₁.rep w i)
          = archTypeSubmoduleAt F w (Fin.append (t₁.rep w) (t₂.rep w) (Fin.castAdd (t₂.card w) i))
      rw [Fin.append_left]))
  exact hle (hf w)

/-- The archimedean cut of `t₂` is contained in the cut of the concatenation. -/
theorem archCutSubmodule_le_append_right (t₁ t₂ : ArchTypeFamily F) :
    archCutSubmodule F t₂ ≤ archCutSubmodule F (ArchTypeFamily.append F t₁ t₂) := by
  intro f hf
  rw [mem_archCutSubmodule_iff] at hf ⊢
  intro w
  have hle : (⨆ i, archTypeSubmoduleAt F w (t₂.rep w i))
      ≤ ⨆ j, archTypeSubmoduleAt F w ((ArchTypeFamily.append F t₁ t₂).rep w j) :=
    iSup_le fun i => le_iSup_of_le (Fin.natAdd (t₁.card w) i) (le_of_eq (by
      show archTypeSubmoduleAt F w (t₂.rep w i)
          = archTypeSubmoduleAt F w (Fin.append (t₁.rep w) (t₂.rep w) (Fin.natAdd (t₁.card w) i))
      rw [Fin.append_right]))
  exact hle (hf w)

/-- A `K`-finite cusp vector has a finite archimedean type. -/
theorem CuspidalConstituent.exists_mem_archCutSubmodule_of_mem_cuspKFiniteSubmodule
    (pins : CarrierPins F) (ξ : pins.Z →* ℂˣ) {φ : AdelicGL2 (𝓞 F) F → ℂ}
    (hφ : φ ∈ CuspidalConstituent.cuspKFiniteSubmodule F pins ξ) :
    ∃ tys : ArchTypeFamily F, φ ∈ archCutSubmodule F tys := by
  refine Submodule.span_induction (p := fun φ _ => ∃ tys : ArchTypeFamily F, φ ∈ archCutSubmodule F tys)
    ?_ ?_ ?_ ?_ hφ
  · rintro φ ⟨-, -, tys, htys⟩
    exact ⟨tys, htys⟩
  · exact ⟨⟨fun _ => 0, fun _ i => i.elim0⟩, Submodule.zero_mem _⟩
  · rintro f g - - ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    exact ⟨ArchTypeFamily.append F t₁ t₂, Submodule.add_mem _
      (archCutSubmodule_le_append_left F t₁ t₂ h₁) (archCutSubmodule_le_append_right F t₁ t₂ h₂)⟩
  · rintro a f - ⟨t, h⟩
    exact ⟨t, Submodule.smul_mem _ a h⟩

end AutomorphicForm

/-! ## The matched pair at an ample window

Two constituents whose isotypic cuts share one witness over a common ample window are equal: the
spectral approximation identifies the second witness inside the first constituent, and the
irreducibility criterion closes the equality. -/

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

/-- The pins the determination argument works with: the level subgroups, the unramified Hecke
generators and the adelic box, over the given centre-cut window. -/
noncomputable abbrev stdPins (D : Set (AdelicGL2 (𝓞 F) F)) : CarrierPins F :=
  productionPinsOf F D (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
    (adelicBox F)

/-- **Determination at an ample window.** Two cusp constituents carrying isotypic forms with the same
level `N`, the same finite place set `S` and the same eigensystem, over one ample centre-cut window,
are equal. -/
theorem eq_of_isCuspConstituent_of_isIsotypicCuspFormAt_of_coversModCentre_ample
    (c u d₁ d₂ κ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂) (hκ : 1 ≤ κ) (hc : 0 < c) (hd₁ : 0 < d₁)
    (hcovA : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple F c u d₁ d₂ κ))
    (ξ : (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    (V₁ V₂ : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    (h₁ : CuspidalConstituent.IsCuspConstituent F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ V₁)
    (h₂ : CuspidalConstituent.IsCuspConstituent F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ V₂)
    (φ₁ φ₂ : AdelicGL2 (𝓞 F) F → ℂ) (hφ₁V : φ₁ ∈ V₁) (hφ₁0 : φ₁ ≠ 0)
    (hφ₁ : IsIsotypicCuspFormAt F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ N S Ψ φ₁)
    (hφ₂V : φ₂ ∈ V₂) (hφ₂0 : φ₂ ≠ 0)
    (hφ₂ : IsIsotypicCuspFormAt F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ N S Ψ φ₂) :
    V₁ = V₂ := by
  have hsub : (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple F c u d₁ d₂ κ)
      ⊆ ⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂ :=
    iUnion_image_mul_mono F (centreCutSiegelSetAmple_subset c u d₁ d₂ κ) T

  obtain ⟨Ψ₁, R₁, -, ha₁, hb₁, hf₁, hξ₁, -⟩ :=
    IsIsotypicCuspFormAt.exists_smoothCuspRealizationAt_toFun_eq_of_ne_bot F _ ξ N hN S Ψ φ₁ hφ₁ hφ₁0
  obtain ⟨Ψ₂, R₂, -, ha₂, hb₂, hf₂, hξ₂, -⟩ :=
    IsIsotypicCuspFormAt.exists_smoothCuspRealizationAt_toFun_eq_of_ne_bot F _ ξ N hN S Ψ φ₂ hφ₂ hφ₂0
  subst hf₁
  subst hf₂

  have hs₁ : IsSmoothCuspAutomorphicFnAt F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple F c u d₁ d₂ κ)) ξ R₁.toFun :=
    isSmoothCuspAutomorphicFnAt_of_subset F hsub _ _ _ ξ hφ₁.smoothCusp
  have hs₂ : IsSmoothCuspAutomorphicFnAt F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple F c u d₁ d₂ κ)) ξ R₂.toFun :=
    isSmoothCuspAutomorphicFnAt_of_subset F hsub _ _ _ ξ hφ₂.smoothCusp

  let R₁a := SmoothCuspRealizationAt.rehome F
    (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple F c u d₁ d₂ κ) _ _ _ R₁ (by rw [hξ₁]; exact hs₁)
  let R₂a := SmoothCuspRealizationAt.rehome F
    (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple F c u d₁ d₂ κ) _ _ _ R₂ (by rw [hξ₂]; exact hs₂)
  have hagree : Ψ₁.AgreesAwayFromFinite Ψ₂ :=
    ⟨∅, fun v _ => ⟨(ha₁ v).trans (ha₂ v).symm, (hb₁ v).trans (hb₂ v).symm⟩⟩
  have happrox :=
    exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample
      F c u d₁ d₂ κ T hd hκ hc hd₁ hcovA Ψ₁ Ψ₂ hagree R₁a hφ₁.continuous R₂a
      hφ₂.continuous

  obtain ⟨tys, htys⟩ :=
    CuspidalConstituent.exists_mem_archCutSubmodule_of_mem_cuspKFiniteSubmodule F _ ξ (h₂.1.le hφ₂V)

  have hmem : R₂.toFun ∈ V₁ :=
    CuspidalConstituent.mem_of_isCuspConstituent_of_mem_of_forall_exists_setLIntegral_ample_sub_sum_mul_translate_sq_lt
      F c u d₁ d₂ κ T hd hκ hc hd₁ hcovA ξ N hN tys V₁ h₁ R₁.toFun hφ₁V R₂.toFun hs₂ hφ₂.continuous
      (fun g u hu => hφ₂.level_invariant g u hu) htys happrox

  exact CuspidalConstituent.eq_of_isCuspConstituent_of_exists_mem_ne_zero F _ ξ V₁ V₂ h₁ h₂
    ⟨R₂.toFun, ⟨hmem, hφ₂V⟩, hφ₂0⟩

/-- **Determination at any covering window.** The same conclusion at a window that merely covers the
centre, by cutting it down to a strictly narrower window and cutting the constituents with it. -/
theorem eq_of_isCuspConstituent_of_isIsotypicCuspFormAt_of_pos
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂) (hc : 0 < c) (hd₁ : 0 < d₁)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    (V₁ V₂ : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    (h₁ : CuspidalConstituent.IsCuspConstituent F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ V₁)
    (h₂ : CuspidalConstituent.IsCuspConstituent F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ V₂)
    (φ₁ φ₂ : AdelicGL2 (𝓞 F) F → ℂ) (hφ₁V : φ₁ ∈ V₁) (hφ₁0 : φ₁ ≠ 0)
    (hφ₁ : IsIsotypicCuspFormAt F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ N S Ψ φ₁)
    (hφ₂V : φ₂ ∈ V₂) (hφ₂0 : φ₂ ≠ 0)
    (hφ₂ : IsIsotypicCuspFormAt F (stdPins F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) ξ N S Ψ φ₂) :
    V₁ = V₂ := by
  obtain ⟨κ, R, hκ, -, hamp⟩ := exists_coversModCentre_centreCutSiegelSetAmple F
  have hcovA := hamp c u d₁ d₂ T hcov

  have hle₁ :=
    CuspidalConstituent.le_cuspKFiniteSubmodule_of_isCuspConstituent_of_exists_mem_levelInvariantSubmodule
      F c u d₁ d₂ T hc hd₁ hd hcov ξ V₁ h₁ N hN
      ⟨φ₁, hφ₁V, hφ₁0, fun g u hu => hφ₁.level_invariant g u hu⟩ c (max u R) d₁ d₂ T hc hd₁
  have hle₂ :=
    CuspidalConstituent.le_cuspKFiniteSubmodule_of_isCuspConstituent_of_exists_mem_levelInvariantSubmodule
      F c u d₁ d₂ T hc hd₁ hd hcov ξ V₂ h₂ N hN
      ⟨φ₂, hφ₂V, hφ₂0, fun g u hu => hφ₂.level_invariant g u hu⟩ c (max u R) d₁ d₂ T hc hd₁
  have h₁' := isCuspConstituent_of_le F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c (max u R) d₁ d₂)
    _ _ _ ξ h₁ hle₁
  have h₂' := isCuspConstituent_of_le F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c (max u R) d₁ d₂)
    _ _ _ ξ h₂ hle₂

  have hs₁ :=
    (CuspidalConstituent.continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule
      F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c (max u R) d₁ d₂)
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      ξ φ₁ (hle₁ hφ₁V)).2 1
  have hs₂ :=
    (CuspidalConstituent.continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule
      F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c (max u R) d₁ d₂)
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      ξ φ₂ (hle₂ hφ₂V)).2 1
  have hrt : ∀ φ : AdelicGL2 (𝓞 F) F → ℂ, CuspidalConstituent.rightTranslate F 1 φ = φ := fun φ => by
    funext x; rw [CuspidalConstituent.rightTranslate_apply, mul_one]
  rw [hrt] at hs₁ hs₂
  exact eq_of_isCuspConstituent_of_isIsotypicCuspFormAt_of_coversModCentre_ample F c (max u R) d₁ d₂ κ T
    hd hκ hc hd₁ hcovA ξ N hN S Ψ V₁ V₂ h₁' h₂' φ₁ φ₂ hφ₁V hφ₁0
    (isIsotypicCuspFormAt_of_isSmoothCuspAutomorphicFnAt F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c (max u R) d₁ d₂) _ _ _ ξ hφ₁ hs₁) hφ₂V hφ₂0
    (isIsotypicCuspFormAt_of_isSmoothCuspAutomorphicFnAt F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c (max u R) d₁ d₂) _ _ _ ξ hφ₂ hs₂)

end AutomorphicForm

-- AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre
theorem AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    (V₁ V₂ : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
    (h₁ : AutomorphicForm.CuspidalConstituent.IsCuspConstituent F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ V₁)
    (h₂ : AutomorphicForm.CuspidalConstituent.IsCuspConstituent F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ V₂)
    (m₁ : AutomorphicForm.CuspidalConstituent.CuspConstituentMeets F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ N S Ψ V₁)
    (m₂ : AutomorphicForm.CuspidalConstituent.CuspConstituentMeets F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ N S Ψ V₂) :
    V₁ = V₂
  := by
  obtain ⟨φ₁, hφ₁V, hφ₁0, hφ₁⟩ := m₁
  obtain ⟨φ₂, hφ₂V, hφ₂0, hφ₂⟩ := m₂

  rcases le_or_gt c 0 with hc | hc
  · exact absurd (AutomorphicForm.eq_zero_of_isAutomorphicFnAt_of_continuous_of_nonpos_of_lt_of_coversModCentre
      F c u d₁ d₂ T hc hd hcov ξ φ₁ hφ₁.smoothCusp.1.1 hφ₁.continuous) hφ₁0

  by_cases hN : N = ⊥
  · exfalso
    subst hN
    have hb := AutomorphicForm.isotypicCuspSubmodule_bot_eq_bot_of_productionPinsOf F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) (adelicBox F) ξ S Ψ
    have hmem := hφ₁.mem_isotypicCuspSubmodule
    rw [hb, Submodule.mem_bot] at hmem
    exact hφ₁0 hmem

  have hd₂ : 0 < d₂ := CuspidalConstituent.CutWindow.pos_of_coversModCentre hcov
  have hle : d₁ ≤ max d₁ (d₂ / 2) := le_max_left _ _
  have hd₁' : 0 < max d₁ (d₂ / 2) := lt_max_of_lt_right (half_pos hd₂)
  have hlt : max d₁ (d₂ / 2) < d₂ := max_lt hd (half_lt_self hd₂)
  have hcov' := AutomorphicForm.coversModCentre_of_le_of_lt_of_coversModCentre F c u d₁ d₂
    (max d₁ (d₂ / 2)) T hle hlt hcov
  have hsub : (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (max d₁ (d₂ / 2)) d₂)
      ⊆ ⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂ :=
    iUnion_image_mul_mono F (AutomorphicForm.centreCutSiegelSet_subset_of_le F c u d₂ hle) T
  have hK := cuspKFiniteSubmodule_le_of_subset F hsub
    (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F) ξ

  exact AutomorphicForm.eq_of_isCuspConstituent_of_isIsotypicCuspFormAt_of_pos F c u
    (max d₁ (d₂ / 2)) d₂ T hlt hc hd₁' hcov' ξ N hN S Ψ V₁ V₂
    (AutomorphicForm.isCuspConstituent_of_le F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (max d₁ (d₂ / 2)) d₂) _ _ _ ξ h₁ (h₁.1.le.trans hK))
    (AutomorphicForm.isCuspConstituent_of_le F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (max d₁ (d₂ / 2)) d₂) _ _ _ ξ h₂ (h₂.1.le.trans hK))
    φ₁ φ₂ hφ₁V hφ₁0
    (AutomorphicForm.isIsotypicCuspFormAt_of_isSmoothCuspAutomorphicFnAt F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (max d₁ (d₂ / 2)) d₂) _ _ _ ξ hφ₁
      (AutomorphicForm.isSmoothCuspAutomorphicFnAt_of_subset F hsub _ _ _ ξ hφ₁.smoothCusp))
    hφ₂V hφ₂0
    (AutomorphicForm.isIsotypicCuspFormAt_of_isSmoothCuspAutomorphicFnAt F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u (max d₁ (d₂ / 2)) d₂) _ _ _ ξ hφ₂
      (AutomorphicForm.isSmoothCuspAutomorphicFnAt_of_subset F hsub _ _ _ ξ hφ₂.smoothCusp))

/-! ## Bridge reduce: archimedean type families and the slab carrier

The realization row identifies an irreducible cuspidal subrepresentation `M` of the slab carrier
with the subcarrier image of the `K`-finite part of a constituent. The engine concatenates
archimedean type families so that a `K`-finite vector has a finite archimedean type, and moves the
`K`-finite span of one window inside the span attached to a slab fundamental domain. -/

open AutomorphicForm.CuspidalSpectrum

namespace SubrepRealization

variable (F : Type) [Field F] [NumberField F]

/-- Concatenation of archimedean type families: the types of the two families, gathered over the
same place. -/
noncomputable def concatFamily (t₁ t₂ : ArchTypeFamily F) : ArchTypeFamily F :=
  ⟨fun w => t₁.card w + t₂.card w, fun w => Fin.append (t₁.rep w) (t₂.rep w)⟩

/-- The archimedean cut of `t₁` sits inside the cut of the concatenation. -/
theorem archCutSubmodule_le_concat_left (t₁ t₂ : ArchTypeFamily F) :
    archCutSubmodule F t₁ ≤ archCutSubmodule F (concatFamily F t₁ t₂) := by
  intro f hf
  rw [mem_archCutSubmodule_iff] at hf ⊢
  intro w
  have hle : (⨆ i, archTypeSubmoduleAt F w (t₁.rep w i)) ≤
      ⨆ j, archTypeSubmoduleAt F w ((concatFamily F t₁ t₂).rep w j) := iSup_le fun i => by
    have : (concatFamily F t₁ t₂).rep w (Fin.castAdd (t₂.card w) i) = t₁.rep w i := by
      show Fin.append (t₁.rep w) (t₂.rep w) (Fin.castAdd (t₂.card w) i) = t₁.rep w i
      rw [Fin.append_left]
    rw [← this]
    exact le_iSup (fun j => archTypeSubmoduleAt F w ((concatFamily F t₁ t₂).rep w j))
      (Fin.castAdd (t₂.card w) i)
  exact hle (hf w)

/-- The archimedean cut of `t₂` sits inside the cut of the concatenation. -/
theorem archCutSubmodule_le_concat_right (t₁ t₂ : ArchTypeFamily F) :
    archCutSubmodule F t₂ ≤ archCutSubmodule F (concatFamily F t₁ t₂) := by
  intro f hf
  rw [mem_archCutSubmodule_iff] at hf ⊢
  intro w
  have hle : (⨆ i, archTypeSubmoduleAt F w (t₂.rep w i)) ≤
      ⨆ j, archTypeSubmoduleAt F w ((concatFamily F t₁ t₂).rep w j) := iSup_le fun i => by
    have : (concatFamily F t₁ t₂).rep w (Fin.natAdd (t₁.card w) i) = t₂.rep w i := by
      show Fin.append (t₁.rep w) (t₂.rep w) (Fin.natAdd (t₁.card w) i) = t₂.rep w i
      rw [Fin.append_right]
    rw [← this]
    exact le_iSup (fun j => archTypeSubmoduleAt F w ((concatFamily F t₁ t₂).rep w j))
      (Fin.natAdd (t₁.card w) i)
  exact hle (hf w)

/-- The `K`-finite cusp span over a covering window is contained in the span attached to a slab
fundamental domain: changing the window moves automorphy of a cusp form, not its `K`-finiteness. -/
theorem cuspKFiniteSubmodule_le_cuspKFiniteSubmodule_fdPins
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F)) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) :
    cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ ≤ cuspKFiniteSubmodule F (fdPins F Φ₀) ξ := by
  refine Submodule.span_le.mpr ?_
  rintro φ ⟨hsat, hcont, tys, htys⟩
  refine Submodule.subset_span ⟨fun g => ?_, hcont, tys, htys⟩
  have h := hsat g
  exact ⟨⟨isAutomorphicFnAt_of_isFundamentalDomain_of_isAutomorphicFnAt_of_coversModCentre F c u d₁ d₂ T
      hd hcov α β hΦ₀.pos Φ₀ hΦ₀.subset hΦ₀.isFundamentalDomain ξ _ h.1.1, h.1.2⟩, h.2⟩


end SubrepRealization

-- AutomorphicForm.CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
theorem AutomorphicForm.CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (σ : ℝ) (hσ : HasModulus F ξ σ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (M : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hM : IsIrreducibleCuspSubrep F hΦ₀ σ ξ M) :
    ∃ V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ),
      IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧
      ∀ ψ : AdelicGL2 (𝓞 F) F → ℂ, ψ ∈ V ↔
        ψ ∈ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ ∧
          ∃ h : ψ ∈ cuspMemberSubmodule F Φ₀ ξ, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, h⟩ ∈ M
  := by
  classical
  set pins := (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) with hpins
  set K : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) := cuspKFiniteSubmodule F pins ξ with hK
  set Mb : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) := cuspMemberSubmodule F Φ₀ ξ with hMb
  set ι := toCuspSubcarrier F hΦ₀ σ ξ with hι
  set V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) := K ⊓ Submodule.map Mb.subtype (Submodule.comap ι M)
    with hV
  have hKMb : K ≤ Mb :=
    cuspKFiniteSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hc hd₁ hd hcov ξ hΦ₀

  have hmem : ∀ ψ : AdelicGL2 (𝓞 F) F → ℂ, ψ ∈ V ↔ ψ ∈ K ∧ ∃ h : ψ ∈ Mb, ι ⟨ψ, h⟩ ∈ M := by
    intro ψ
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa using hy⟩
    · rintro ⟨h, hM'⟩
      exact ⟨⟨ψ, h⟩, hM', rfl⟩

  have hsub : IsCuspSubrep F pins ξ V :=
    isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep
      F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ M hM.isClosedCuspSubrep

  have hne : V ≠ ⊥ := by
    obtain ⟨ψ, hψ0, hψK, h, hψM⟩ :=
      exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot
        F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ M hM.isClosedCuspSubrep hM.ne_bot
    intro hbot
    have : ψ ∈ V := (hmem ψ).mpr ⟨hψK, h, hψM⟩
    rw [hbot, Submodule.mem_bot] at this
    exact hψ0 this

  have hmin : ∀ W : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ), IsCuspSubrep F pins ξ W → W ≤ V →
      W = ⊥ ∨ W = V := by
    intro W hW hWV
    by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    refine Or.inr (le_antisymm hWV ?_)

    have hWfd : IsCuspSubrep F (fdPins F Φ₀) ξ W :=
      ⟨hW.le.trans (SubrepRealization.cuspKFiniteSubmodule_le_cuspKFiniteSubmodule_fdPins F c u d₁ d₂ T hd hcov ξ hΦ₀),
        hW.rightTranslate_fin_mem, hW.rightTranslate_arch_mem, hW.rightConv_mem⟩
    set N : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ) :=
      (Submodule.map ι (Submodule.comap Mb.subtype W)).topologicalClosure with hN
    have hNcl : IsClosedCuspSubrep F hΦ₀ σ ξ N :=
      isClosedCuspSubrep_topologicalClosure_map_toCuspSubcarrier_of_isCuspSubrep F hΦ₀ σ ξ W hWfd
    have hmapM : Submodule.map ι (Submodule.comap Mb.subtype W) ≤ M := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨-, h, hyM⟩ := (hmem (y : AdelicGL2 (𝓞 F) F → ℂ)).mp (hWV hy)
      exact hyM
    have hNM : N ≤ M := Submodule.topologicalClosure_minimal _ hmapM hM.isClosedCuspSubrep.isClosed
    have hN0 : N ≠ ⊥ := by
      obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW0
      have hwMb : w ∈ Mb := hKMb (hsub.le (hWV hwW))
      intro hNbot
      have hwN : ι ⟨w, hwMb⟩ ∈ N := Submodule.le_topologicalClosure _ ⟨⟨w, hwMb⟩, hwW, rfl⟩
      rw [hNbot, Submodule.mem_bot] at hwN
      have h0 : toCarrier F hΦ₀ σ ξ ⟨w, hwMb.1.1.1⟩ = 0 := congrArg Subtype.val hwN
      exact hw0 (eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ w ⟨hwMb.1.1.1, hwMb.2⟩ h0)
    have hNeq : N = M := (hM.2.2 N hNcl hNM).resolve_left hN0

    intro ψ hψV
    have hψK : ψ ∈ K := hψV.1
    have hψMb : ψ ∈ Mb := hKMb hψK
    obtain ⟨U, O, hU, hO, hUO, hψU⟩ :=
      exists_isCompact_isOpen_eq_inf_forall_apply_mul_eq_of_isKfSmooth F ψ hψMb.1.2
    obtain ⟨tys, hψt⟩ := CutWindowTransfer.exists_mem_archCutSubmodule_of_mem_cuspKFiniteSubmodule pins ξ hψK

    obtain ⟨P, -, -, hP2, hP3, -⟩ :=
      exists_idempotent_cutProjector_of_isCompact F hΦ₀ σ ξ hσ U hU O hO hUO tys
    have hfix : P (ι ⟨ψ, hψMb⟩) = ι ⟨ψ, hψMb⟩ := hP2 ψ hψMb hψU hψt
    have hψN : ι ⟨ψ, hψMb⟩ ∈ N := by
      rw [hNeq]; exact ((hmem ψ).mp hψV).2.2

    set Y : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) :=
      W ⊓ Representation.invariants ((rightRegular F).comp U.subtype) ⊓ archCutSubmodule F tys with hY
    have hYU : ∀ y ∈ Y, ∀ g : AdelicGL2 (𝓞 F) F, ∀ k ∈ U, y (g * k) = y g := by
      rintro y ⟨⟨-, hy⟩, -⟩ g k hk
      have := (Representation.mem_invariants _ _).mp hy ⟨k, hk⟩
      exact congrFun this g
    have hPimg : ∀ v ∈ Submodule.map ι (Submodule.comap Mb.subtype W),
        P v ∈ Submodule.map ι (Submodule.comap Mb.subtype Y) := by
      rintro _ ⟨y, hyW, rfl⟩
      have hyK : (y : AdelicGL2 (𝓞 F) F → ℂ) ∈ K := hsub.le (hWV hyW)
      obtain ⟨φ', hφ', hφ'U, hφ't, hφ'stab, hPy⟩ :=
        hP3 y y.2 (CutWindowTransfer.exists_mem_archCutSubmodule_of_mem_cuspKFiniteSubmodule pins ξ hyK)
      have hφ'W : φ' ∈ W := hφ'stab W hW.rightTranslate_fin_mem hW.rightTranslate_arch_mem hyW
      refine ⟨⟨φ', hφ'⟩, ⟨⟨hφ'W, ?_⟩, hφ't⟩, ?_⟩
      · show φ' ∈ Representation.invariants ((rightRegular F).comp U.subtype)
        rw [Representation.mem_invariants]
        rintro ⟨k, hk⟩
        funext g
        exact hφ'U g k hk
      · rw [hPy]

    haveI hYfd : FiniteDimensional ℂ ↥Y :=
      finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
        F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ M hM U hU O hO hUO tys Y
        (fun y hy => hsub.le (hWV hy.1.1))
        (fun y hy => ((hmem y).mp (hWV hy.1.1)).2) hYU (fun y hy => hy.2)
    haveI hYfd' : FiniteDimensional ℂ ↥(Submodule.comap Mb.subtype Y) := by
      refine FiniteDimensional.of_injective
        (((Mb.subtype.domRestrict (Submodule.comap Mb.subtype Y)).codRestrict Y fun y => y.2)) ?_
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥Y => (z : AdelicGL2 (𝓞 F) F → ℂ)) hab
    haveI hYfd'' : FiniteDimensional ℂ ↥(Submodule.map ι (Submodule.comap Mb.subtype Y)) :=
      Module.Finite.map _ _
    have hYcl : IsClosed ((Submodule.map ι (Submodule.comap Mb.subtype Y) : Submodule ℂ _) :
        Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) :=
      Submodule.closed_of_finiteDimensional _

    have hψimg : ι ⟨ψ, hψMb⟩ ∈ closure
        ((Submodule.map ι (Submodule.comap Mb.subtype Y)) : Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) := by
      rw [← hfix]
      have hNcoe : (N : Set ↥(cuspSubcarrier F hΦ₀ σ ξ)) =
          closure ((Submodule.map ι (Submodule.comap Mb.subtype W)) : Set _) :=
        Submodule.topologicalClosure_coe _
      have hψN' : ι ⟨ψ, hψMb⟩ ∈ closure ((Submodule.map ι (Submodule.comap Mb.subtype W)) : Set _) := by
        rw [← hNcoe]; exact hψN
      have h1 : P (ι ⟨ψ, hψMb⟩) ∈
          P '' closure ((Submodule.map ι (Submodule.comap Mb.subtype W)) : Set _) :=
        ⟨_, hψN', rfl⟩
      refine closure_mono ?_ (image_closure_subset_closure_image P.continuous h1)
      rintro _ ⟨v, hv, rfl⟩
      exact hPimg v hv
    rw [hYcl.closure_eq] at hψimg
    obtain ⟨y, hyY, hyeq⟩ := hψimg

    have hdiff0 : toCarrier F hΦ₀ σ ξ ⟨ψ - (y : AdelicGL2 (𝓞 F) F → ℂ),
        (Mb.sub_mem hψMb y.2).1.1.1⟩ = 0 := by
      have : ι (⟨ψ, hψMb⟩ - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hyeq.symm
      exact congrArg Subtype.val this
    have hψy : ψ - (y : AdelicGL2 (𝓞 F) F → ℂ) = 0 :=
      eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ _
        ⟨(Mb.sub_mem hψMb y.2).1.1.1, (Mb.sub_mem hψMb y.2).2⟩ hdiff0
    rw [sub_eq_zero] at hψy
    rw [hψy]
    exact hyY.1.1
  exact ⟨V, ⟨hsub, hne, hmin⟩, hmem⟩

-- A cusp constituent is bounded by the `iSup` of the finite set of constituents that meet it.
-- `hN : N ≠ ⊥` is the pin's own binder and its proof does not reference it; the statement is the
-- pin's, so the linter is silenced at this declaration only.
set_option linter.unusedVariables false in
theorem AutomorphicForm.exists_finset_isCuspConstituent_le_iSup_of_cuspConstituentMeets
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂) (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (Ψ : HeckeEigensystem F ℂ) :
    ∃ 𝒱 : Finset (Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)),
      (∀ W ∈ 𝒱, IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ W) ∧
      ∀ V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ),
        IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ V →
        CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ N S Ψ V →
          V ≤ ⨆ W ∈ 𝒱, W := by
  classical
  have hsub : Set.Subsingleton {V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ) |
      IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V} :=
    fun _ h₁ _ h₂ => AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre
      F c u d₁ d₂ T hd hcov ξ N S Ψ _ _ h₁.1 h₂.1 h₁.2 h₂.2
  refine ⟨hsub.finite.toFinset, fun W hW => ((Set.Finite.mem_toFinset hsub.finite).mp hW).1, fun V hV hM => ?_⟩
  have hVmem : V ∈ hsub.finite.toFinset := (Set.Finite.mem_toFinset hsub.finite).mpr ⟨hV, hM⟩
  exact le_iSup₂_of_le V hVmem le_rfl

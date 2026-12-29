/-
  Existence of a slash-invariant meromorphic differential on `X_H(M)` with prescribed
  simple-pole residues at two distinct places.

  For a complex-place dictionary `D` over `Γ_H(M)` and two points `τ₁, τ₂` with
  `D.pt τ₁ ≠ D.pt τ₂`, there is a function `ω : ℍ → ℂ` invariant under the weight-two slash
  action of `Γ_H(M)`, exponentially small at every cusp, and a finitely supported residue
  function `r` carried by `D.pt τ₁` and `D.pt τ₂` with `r (D.pt τ₁) ≠ 0`, such that `ω` has
  the simple-pole principal part `D.ramification τ * r (D.pt τ) / (z - τ)` at every `τ : ℍ`.

  The proof is the pin's: Riemann–Roch produces a differential `θ` with simple poles at
  `D.pt τ₁` and `D.pt τ₂` and no other poles; `θ = a · dXj` reads `θ` as
  `a · (realizeOf Xj)'`; the `realizeOf · deriv` residue identity (from
  `RealizeOfDerivResidue`) identifies its principal parts, the place-independence of the
  residue coefficient gives a well-defined `r`, and the slash-decay theorem
  (`RealizeDerivSlashDecay`) gives the cusp bound.  All proof helpers are private, so
  `check_port` diffs only the headline.

  The same module also proves the degree-zero assembly: for any finitely supported integer
  combination `c` of points whose image under `D.pt` has degree zero, there is a
  slash-invariant `ω` with exactly the prescribed simple-pole residues
  `D.ramification τ * ∑ c τ` at every `τ`.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH.lean
  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH.lean
-/
module

public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryPoint
public import FLTForHuman.ModularCurve.Period.RealizeOfDerivResidue
public import FLTForHuman.ModularCurve.Period.RealizeDerivSlashDecay
public import FLTForHuman.ModularCurve.CardStabilizerRamification
public import FLTForHuman.ModularCurve.X1.FunctionFieldFinrankIsAlgClosed
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ThirdKindExistence
public import FLTForHuman.AlgebraicCurve.Defs.KaehlerTranscendental
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.ResidueTheorem.RRAssembly
public import FLTForHuman.ModularCurve.Period.SumResidueGammaH
public import FLTForHuman.ModularCurve.PlaceDegree

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open UpperHalfPlane Filter AlgebraicCurve
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve
namespace ComplexPlaceDictionaryOf
namespace ResidueAssembly

open AlgebraicCurve

private abbrev CF (M : ℕ) (H : Subgroup (ZMod M)ˣ) : Type :=
  ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))

private def Xj (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : CF M H :=
  ⟨ModularCurve.jqModC ℂ, ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange ℂ
    (CohCarrier.GammaH M H)⟩

private theorem coe_Xj (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ((Xj M H : CF M H) : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl

private theorem transcendental_Xj (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Transcendental ℂ (Xj M H) :=
  (ModularCurve.transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
    ℂ (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H) (Xj M H)
    (coe_Xj M H)).1

private theorem Xj_mem_pt (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (τ : ℍ) : Xj M H ∈ (D.pt τ).toValuationSubring := by
  haveI : Fact (ModularGroup.T ∈ CohCarrier.GammaH M H) :=
    ⟨CohCarrier.translation_mem_GammaH M H⟩
  rw [D.mem_pt_iff τ (Xj M H)]
  have h := isBoundedUnder_realizeOf_jqModC (Γ := CohCarrier.GammaH M H) (τ := τ)
  simpa [Xj] using h

private def μ (γ : SL(2, ℤ)) (z : ℂ) : ℂ := ((γ • ofComplex z : ℍ) : ℂ)

private theorem μ_coe (γ : SL(2, ℤ)) (τ : ℍ) : μ γ τ = ((γ • τ : ℍ) : ℂ) := by
  simp [μ, ofComplex_apply]

private theorem hasDerivAt_μ (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (μ γ) (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0:ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; norm_num
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ)) = μ γ := by
    funext z
    rw [μ, MulAction.compHom_smul_def]
  rw [h2] at h1
  convert h1 using 1; try rfl
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

private theorem slash_two_apply (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[(2 : ℤ)] γ) τ =
      f (γ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) :=
  ModularForm.SL_slash_apply f γ τ

private theorem comp_μ_eq {f : ℍ → ℂ} {γ : SL(2, ℤ)} (hf : ∀ τ : ℍ, f (γ • τ) = f τ) :
    (fun w : ℂ => f (ofComplex w)) ∘ μ γ = fun w : ℂ => f (ofComplex w) := by
  funext z
  simp only [Function.comp_apply, μ, ofComplex_apply]
  exact hf _

private theorem deriv_comp_ofComplex_smul {f : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hf : ∀ τ : ℍ, f (γ • τ) = f τ) (τ : ℍ) :
    deriv (fun w : ℂ => f (ofComplex w)) ↑(γ • τ) *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) =
      deriv (fun w : ℂ => f (ofComplex w)) ↑τ := by
  set F : ℂ → ℂ := fun w => f (ofComplex w) with hF
  have hf' : ∀ τ : ℍ, f (γ⁻¹ • τ) = f τ := fun τ => by
    conv_rhs => rw [← smul_inv_smul γ τ]
    exact (hf _).symm
  by_cases hd : DifferentiableAt ℂ F ↑(γ • τ)
  · have h1 : HasDerivAt F (deriv F ↑(γ • τ)) (μ γ ↑τ) := by
      rw [μ_coe]; exact hd.hasDerivAt
    have h2 := h1.comp ((τ : ℍ) : ℂ) (hasDerivAt_μ γ τ)
    rw [comp_μ_eq hf] at h2
    exact h2.deriv.symm
  · have hd' : ¬ DifferentiableAt ℂ F ↑τ := by
      intro hτ
      apply hd
      have h1 : DifferentiableAt ℂ F (μ γ⁻¹ ↑(γ • τ)) := by
        rwa [μ_coe, inv_smul_smul]
      have h2 := h1.comp (((γ • τ : ℍ)) : ℂ) (hasDerivAt_μ γ⁻¹ (γ • τ)).differentiableAt
      rwa [comp_μ_eq hf'] at h2
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', zero_mul]

private theorem eq_of_sub_algebraMap_mem_nonunits {F : Type*} [Field F] [Algebra ℂ F]
    (v : Place ℂ F) {y : F} {ρ ρ' : ℂ}
    (h : y - algebraMap ℂ F ρ ∈ v.toValuationSubring.nonunits)
    (h' : y - algebraMap ℂ F ρ' ∈ v.toValuationSubring.nonunits) : ρ = ρ' := by
  by_contra hne
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at h h'
  obtain ⟨hm, hmax⟩ := h
  obtain ⟨hm', hmax'⟩ := h'
  have hsub := Ideal.sub_mem _ hmax' hmax
  have hcalc : (⟨y - algebraMap ℂ F ρ', hm'⟩ : v.toValuationSubring) -
      ⟨y - algebraMap ℂ F ρ, hm⟩ =
      algebraMap ℂ v.toValuationSubring (ρ - ρ') := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, Place.coe_algebraMap, map_sub]
    ring
  rw [hcalc] at hsub
  have hu : IsUnit (algebraMap ℂ v.toValuationSubring (ρ - ρ')) :=
    (IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map _
  exact (IsLocalRing.mem_maximalIdeal _).mp hsub hu

end ResidueAssembly
end ComplexPlaceDictionaryOf
end ModularCurve

open ModularCurve.ComplexPlaceDictionaryOf.ResidueAssembly in
theorem ModularCurve.ComplexPlaceDictionaryOf.exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    {τ₁ τ₂ : ℍ} (hne : D.pt τ₁ ≠ D.pt τ₂) :
    ∃ (ω : ℍ → ℂ) (r : AlgebraicCurve.Place ℂ (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →₀ ℂ),
      (∀ γ ∈ CohCarrier.GammaH M H, ω ∣[(2 : ℤ)] γ = ω) ∧
      (∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im)) ∧
      r (D.pt τ₁) ≠ 0 ∧
      (∀ P, r P ≠ 0 → P = D.pt τ₁ ∨ P = D.pt τ₂) ∧
      ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) =
          (D.ramification τ : ℂ) * r (D.pt τ) / (z - τ) + g z := by
  classical
  let Γ : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H
  let CF : Type := ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))
  let X : CF := ResidueAssembly.Xj M H
  have hT : ModularGroup.T ∈ Γ := CohCarrier.translation_mem_GammaH M H
  have htr : Transcendental ℂ X := ResidueAssembly.transcendental_Xj M H
  have hfd : FiniteDimensional (IntermediateField.adjoin ℂ ({X} : Set CF)) CF :=
    (ModularCurve.transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      ℂ Γ hT X (ResidueAssembly.coe_Xj M H)).2
  haveI hfdI : FiniteDimensional (IntermediateField.adjoin ℂ ({X} : Set CF)) CF := hfd
  haveI : IsCurveOver ℂ CF :=
    isCurveOver_of_isAlgClosed_of_transcendental X htr
  haveI : Algebra.EssFiniteType ℂ CF :=
    essFiniteType_of_transcendental_of_finiteDimensional htr hfd
  haveI : HasCanonicalDivisor (K := ℂ) (F := CF) := hasCanonicalDivisor_of_isCurveOver
  haveI : ∀ w : Place ℂ CF, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hRR : FunctionFieldRiemannRoch ℂ CF :=
    functionFieldRiemannRoch_of_isAlgClosed_of_transcendental htr hfd
  obtain ⟨θ, hθ0, hP, hQ, hrest⟩ :=
    AlgebraicCurve.exists_ordDifferential_eq_neg_one_of_ne (K := ℂ) (F := CF) hRR hne
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({X} : Set CF)) CF :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({X} : Set CF)) CF :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨a, ha, -⟩ :=
    KaehlerDifferential.exists_unique_smul_D_of_transcendental ℂ X htr θ
  have hord : ∀ τ : ℍ, -1 ≤ (D.pt τ).ordDifferential θ := by
    intro τ
    by_cases h1 : D.pt τ = D.pt τ₁
    · rw [h1, hP]
    by_cases h2 : D.pt τ = D.pt τ₂
    · rw [h2, hQ]
    have := hrest _ h1 h2
    omega
  have loc : ∀ τ : ℍ, ∃ (ρ : ℂ) (g : ℂ → ℂ),
      (D.pt τ).differentialCoeff θ * (D.pt τ).uniformizer - algebraMap ℂ CF ρ ∈
        (D.pt τ).toValuationSubring.nonunits ∧
      (ρ ≠ 0 ↔ (D.pt τ).ordDifferential θ = -1) ∧
      AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ),
        realizeOf Γ (a : LaurentSeries ℂ) (ofComplex z) *
            deriv (fun w : ℂ => realizeOf Γ ((X : CF) : LaurentSeries ℂ) (ofComplex w)) z =
          (D.ramification τ : ℂ) * ρ / (z - τ) + g z :=
    fun τ => ModularCurve.ComplexPlaceDictionaryOf.exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH M H D
      a X (D.pt τ).uniformizer τ θ ha hθ0 (hord τ) (D.pt τ).ord_uniformizer (D.pt τ).dCoord_eq
  choose ρ g hnu hiff han hloc using loc
  have hρ : ∀ τ τ' : ℍ, D.pt τ = D.pt τ' → ρ τ = ρ τ' := by
    intro τ τ' hpt
    have h1 := hnu τ
    have h2 := hnu τ'
    rw [← hpt] at h2
    exact eq_of_sub_algebraMap_mem_nonunits _ h1 h2
  refine ⟨fun τ : ℍ => realizeOf Γ (a : LaurentSeries ℂ) τ *
      deriv (fun w : ℂ => realizeOf Γ ((X : CF) : LaurentSeries ℂ) (ofComplex w)) τ,
    Finsupp.single (D.pt τ₁) (ρ τ₁) + Finsupp.single (D.pt τ₂) (ρ τ₂),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    funext τ
    rw [slash_two_apply, ModularCurve.ComplexPlaceDictionaryOf.CardStabilizerDvd.realizeOf_smul
      Γ hT _ hγ, mul_assoc,
      deriv_comp_ofComplex_smul (fun τ' =>
        ModularCurve.ComplexPlaceDictionaryOf.CardStabilizerDvd.realizeOf_smul Γ hT _ hγ τ')]
  · intro σ
    refine ModularCurve.exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg
      Γ hT (ModularCurve.xHFunctionField M H) rfl a X X (ResidueAssembly.coe_Xj M H)
      (fun v hv => ?_) σ
    have h1 : v ≠ D.pt τ₁ := fun h => hv (h ▸ ResidueAssembly.Xj_mem_pt M H D τ₁)
    have h2 : v ≠ D.pt τ₂ := fun h => hv (h ▸ ResidueAssembly.Xj_mem_pt M H D τ₂)
    simpa [ha] using hrest v h1 h2
  · have h : (Finsupp.single (D.pt τ₁) (ρ τ₁) + Finsupp.single (D.pt τ₂) (ρ τ₂)) (D.pt τ₁) =
        ρ τ₁ := by
      simp [Ne.symm hne]
    rw [h]
    exact (hiff τ₁).mpr hP
  · intro v hv
    by_contra hcon
    push Not at hcon
    apply hv
    simp [Ne.symm hcon.1, Ne.symm hcon.2]
  · intro τ
    refine ⟨g τ, han τ, ?_⟩
    have hval : (Finsupp.single (D.pt τ₁) (ρ τ₁) + Finsupp.single (D.pt τ₂) (ρ τ₂)) (D.pt τ) =
        ρ τ := by
      by_cases h1 : D.pt τ = D.pt τ₁
      · rw [hρ τ τ₁ h1, h1]
        simp [Ne.symm hne]
      by_cases h2 : D.pt τ = D.pt τ₂
      · rw [hρ τ τ₂ h2, h2]
        simp [hne]
      have h0 : ρ τ = 0 := by
        by_contra hρ0
        have := (hiff τ).mp hρ0
        have := hrest _ h1 h2
        omega
      rw [h0]
      simp [Ne.symm h1, Ne.symm h2]
    have him : ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im :=
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
    filter_upwards [hloc τ, him] with z hz hzim
    rw [hval, ← hz, ofComplex_apply_of_im_pos hzim]

namespace ModularCurve
namespace ComplexPlaceDictionaryOf
namespace ThirdKindAssemblyH

open ResidueAssembly
open UpperHalfPlane Filter Set
open scoped MatrixGroups Topology ModularForm

private def Inv (Γ : Subgroup SL(2, ℤ)) (ω : ℍ → ℂ) : Prop := ∀ γ ∈ Γ, ω ∣[(2 : ℤ)] γ = ω

private def Cusp (ω : ℍ → ℂ) : Prop :=
  ∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
    (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im)

private def Loc (ω : ℍ → ℂ) (ρ : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = ρ τ / (z - τ) + g z

private structure Good (Γ : Subgroup SL(2, ℤ)) (ω : ℍ → ℂ) (ρ : ℍ → ℂ) : Prop where
  inv : Inv Γ ω
  cusp : Cusp ω
  loc : Loc ω ρ

variable {Γ : Subgroup SL(2, ℤ)}

private theorem exp_isBigO_exp_of_le {δ δ' : ℝ} (h : δ' ≤ δ) :
    (fun τ : ℍ => Real.exp (-δ * τ.im)) =O[atImInfty] fun τ : ℍ => Real.exp (-δ' * τ.im) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, one_mul, Real.exp_le_exp]
  nlinarith [τ.im_pos.le, h]

private theorem Good.zero : Good Γ 0 0 := by
  refine ⟨fun γ _ => SlashAction.zero_slash _ _, fun σ => ⟨1, one_pos, ?_⟩,
    fun τ => ⟨0, analyticAt_const, Eventually.of_forall fun z => by simp⟩⟩
  rw [SlashAction.zero_slash]
  exact Asymptotics.isBigO_zero _ _

private theorem Good.add {ω₁ ω₂ ρ₁ ρ₂ : ℍ → ℂ} (h₁ : Good Γ ω₁ ρ₁) (h₂ : Good Γ ω₂ ρ₂) :
    Good Γ (ω₁ + ω₂) (ρ₁ + ρ₂) := by
  refine ⟨fun γ hγ => ?_, fun σ => ?_, fun τ => ?_⟩
  · rw [SlashAction.add_slash, h₁.inv γ hγ, h₂.inv γ hγ]
  · obtain ⟨δ₁, hδ₁, hO₁⟩ := h₁.cusp σ
    obtain ⟨δ₂, hδ₂, hO₂⟩ := h₂.cusp σ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rw [SlashAction.add_slash]
    exact (hO₁.trans (exp_isBigO_exp_of_le (min_le_left _ _))).add
      (hO₂.trans (exp_isBigO_exp_of_le (min_le_right _ _)))
  · obtain ⟨g₁, hg₁, he₁⟩ := h₁.loc τ
    obtain ⟨g₂, hg₂, he₂⟩ := h₂.loc τ
    refine ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
    filter_upwards [he₁, he₂] with z hz₁ hz₂
    simp only [Pi.add_apply, hz₁, hz₂]
    ring

private theorem Good.smul {ω ρ : ℍ → ℂ} (h : Good Γ ω ρ) (a : ℂ) : Good Γ (a • ω) (a • ρ) := by
  refine ⟨fun γ hγ => ?_, fun σ => ?_, fun τ => ?_⟩
  · rw [ModularForm.SL_smul_slash, h.inv γ hγ]
  · obtain ⟨δ, hδ, hO⟩ := h.cusp σ
    refine ⟨δ, hδ, ?_⟩
    rw [ModularForm.SL_smul_slash]
    exact hO.const_smul_left a
  · obtain ⟨g, hg, he⟩ := h.loc τ
    refine ⟨fun z => a * g z, analyticAt_const.mul hg, ?_⟩
    filter_upwards [he] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, hz]
    ring

private theorem Good.congr_res {ω ρ ρ' : ℍ → ℂ} (h : Good Γ ω ρ) (e : ∀ τ, ρ τ = ρ' τ) :
    Good Γ ω ρ' := by
  obtain rfl : ρ = ρ' := funext e
  exact h

private theorem Good.sum {ι : Type*} (s : Finset ι) (ω ρ : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, Good Γ (ω i) (ρ i)) : Good Γ (∑ i ∈ s, ω i) (∑ i ∈ s, ρ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (Good.zero : Good Γ 0 0)
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons.2 (Or.inl rfl))).add
      (ih fun i hi => h i (Finset.mem_cons.2 (Or.inr hi)))

private theorem μ_of_im_pos (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    μ g z = ((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := by
  rw [μ, ofComplex_apply_of_im_pos hz]

private theorem continuousAt_μ (γ : SL(2, ℤ)) (τ : ℍ) : ContinuousAt (μ γ) ↑τ :=
  (hasDerivAt_μ γ τ).continuousAt

private theorem eventually_μ_ne (γ : SL(2, ℤ)) (τ : ℍ) :
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), μ γ z ≠ μ γ τ := by
  have h1 : ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im :=
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzτ
  rw [μ_of_im_pos γ hz, μ_coe]
  intro h
  have h' : γ • (⟨z, hz⟩ : ℍ) = γ • τ := UpperHalfPlane.ext h
  have h'' := MulAction.injective γ h'
  exact hzτ (congrArg UpperHalfPlane.coe h'')

private theorem tendsto_μ_nhdsNE (γ : SL(2, ℤ)) (τ : ℍ) :
    Tendsto (μ γ) (𝓝[≠] (τ : ℂ)) (𝓝[≠] ((γ • τ : ℍ) : ℂ)) := by
  rw [← μ_coe]
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(continuousAt_μ γ τ).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  exact eventually_μ_ne γ τ

private theorem continuous_denom (g : GL (Fin 2) ℝ) : Continuous (fun z : ℂ => denom g z) := by
  simp only [denom]
  fun_prop

private theorem eventually_im_pos (τ : ℍ) : ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im :=
  mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private theorem coe_ofComplex_of_im_pos {z : ℂ} (hz : 0 < z.im) : ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos hz]

private theorem im_ofComplex_of_im_pos {z : ℂ} (hz : 0 < z.im) : (ofComplex z : ℍ).im = z.im := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

private def HasLim (ω : ℍ → ℂ) (τ : ℍ) (L : ℂ) : Prop :=
  Tendsto (fun z : ℂ => ω (ofComplex z)) (𝓝[≠] (τ : ℂ)) (𝓝 L)

open Classical in
private def reg (ω : ℍ → ℂ) (τ : ℍ) : ℂ := if h : ∃ L, HasLim ω τ L then h.choose else ω τ

private theorem reg_eq_of_hasLim {ω : ℍ → ℂ} {τ : ℍ} {L : ℂ} (h : HasLim ω τ L) : reg ω τ = L := by
  have hex : ∃ L, HasLim ω τ L := ⟨L, h⟩
  rw [reg, dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec h

private theorem reg_eq_of_not {ω : ℍ → ℂ} {τ : ℍ} (h : ¬ ∃ L, HasLim ω τ L) : reg ω τ = ω τ := by
  rw [reg, dite_eq_right h]

private theorem hasLim_slash {ω : ℍ → ℂ} (σ : SL(2, ℤ)) (τ : ℍ) {L : ℂ}
    (h : HasLim ω (σ • τ) L) :
    HasLim (ω ∣[(2 : ℤ)] σ) τ
      (L * denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) ↑τ ^ (-2 : ℤ)) := by
  have hev : ∀ᶠ z in 𝓝[≠] (τ : ℂ), (ω ∣[(2 : ℤ)] σ) (ofComplex z) =
      ω (ofComplex (μ σ z)) * denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) z ^ (-2 : ℤ) := by
    filter_upwards [eventually_im_pos τ] with z hz
    rw [slash_two_apply, ofComplex_apply_of_im_pos hz, μ_of_im_pos σ hz, ofComplex_apply]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  refine (h.comp (tendsto_μ_nhdsNE σ τ)).mul ?_
  exact (((continuous_denom _).continuousAt.zpow₀ _ (Or.inl (denom_ne_zero _ τ))).tendsto).mono_left
    nhdsWithin_le_nhds

private theorem inv_reg {ω : ℍ → ℂ} (hω : Inv Γ ω) : Inv Γ (reg ω) := by
  intro γ hγ
  funext τ
  rw [slash_two_apply]
  by_cases h : ∃ L, HasLim ω (γ • τ) L
  · obtain ⟨L, hL⟩ := h
    have h1 : HasLim ω τ (L * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) := by
      have := hasLim_slash γ τ hL
      rwa [hω γ hγ] at this
    rw [reg_eq_of_hasLim hL, reg_eq_of_hasLim h1]
  · have h' : ¬ ∃ L, HasLim ω τ L := by
      rintro ⟨L, hL⟩
      apply h
      have hL' : HasLim ω (γ⁻¹ • (γ • τ)) L := by rwa [inv_smul_smul]
      have := hasLim_slash γ⁻¹ (γ • τ) hL'
      rw [hω γ⁻¹ (Subgroup.inv_mem _ hγ)] at this
      exact ⟨_, this⟩
    rw [reg_eq_of_not h, reg_eq_of_not h', ← slash_two_apply, hω γ hγ]

private theorem cusp_reg {ω : ℍ → ℂ} (hω : Cusp ω) : Cusp (reg ω) := by
  intro σ
  obtain ⟨δ, hδ, hO⟩ := hω σ
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hC
  refine ⟨δ, hδ, Asymptotics.IsBigO.of_bound C ?_⟩
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨A + 1, fun τ hτ => ?_⟩
  have hAτ : A < τ.im := by linarith
  show ‖(reg ω ∣[(2 : ℤ)] σ) τ‖ ≤ C * ‖Real.exp (-δ * τ.im)‖
  rw [slash_two_apply]
  by_cases h : ∃ L, HasLim ω (σ • τ) L
  · obtain ⟨L, hL⟩ := h
    rw [reg_eq_of_hasLim hL]
    have hlim := hasLim_slash σ τ hL
    have hf : Tendsto (fun z => ‖(ω ∣[(2 : ℤ)] σ) (ofComplex z)‖) (𝓝[≠] (τ : ℂ))
        (𝓝 ‖L * denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) ↑τ ^ (-2 : ℤ)‖) := hlim.norm
    have hc : Continuous fun z : ℂ => C * ‖Real.exp (-δ * z.im)‖ := by fun_prop
    have hg : Tendsto (fun z : ℂ => C * ‖Real.exp (-δ * (ofComplex z : ℍ).im)‖) (𝓝[≠] (τ : ℂ))
        (𝓝 (C * ‖Real.exp (-δ * τ.im)‖)) := by
      refine ((hc.tendsto (τ : ℂ)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [eventually_im_pos τ] with z hz
      rw [im_ofComplex_of_im_pos hz]
    refine le_of_tendsto_of_tendsto hf hg ?_
    have hopen : IsOpen {z : ℂ | A < z.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [eventually_im_pos τ, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hAτ)]
      with z hz hzA
    exact hA (ofComplex z) (by rw [im_ofComplex_of_im_pos hz]; exact le_of_lt hzA)
  · rw [reg_eq_of_not h, ← slash_two_apply]
    exact hA τ hAτ.le

private theorem reg_ofComplex_eventuallyEq {ω : ℍ → ℂ} {τ : ℍ} {a : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g τ)
    (he : ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = a / (z - τ) + g z) :
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), reg ω (ofComplex z) = ω (ofComplex z) := by
  have h1 : ∀ᶠ z in 𝓝 (τ : ℂ), AnalyticAt ℂ g z := hg.eventually_analyticAt
  have h2 : ∀ᶠ z in 𝓝 (τ : ℂ), ∀ᶠ w in 𝓝 z, w ≠ (τ : ℂ) → ω (ofComplex w) = a / (w - τ) + g w :=
    (eventually_nhdsWithin_iff.mp he).eventually_nhds
  have h3 : ∀ᶠ z in 𝓝 (τ : ℂ), 0 < z.im := isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3 hzτ
  apply reg_eq_of_hasLim
  have hF : ContinuousAt (fun w => a / (w - τ) + g w) z :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hzτ)).add
      hz1.continuousAt
  have hev : (fun w => ω (ofComplex w)) =ᶠ[𝓝 z] fun w => a / (w - τ) + g w := by
    filter_upwards [hz2, isOpen_ne.mem_nhds hzτ] with w hw hwτ
    exact hw hwτ
  have hlim : Tendsto (fun w => ω (ofComplex w)) (𝓝 z) (𝓝 (ω (ofComplex z))) := by
    rw [show ω (ofComplex z) = a / (z - τ) + g z from hev.self_of_nhds]
    exact hF.tendsto.congr' hev.symm
  show Tendsto _ (𝓝[≠] ((ofComplex z : ℍ) : ℂ)) _
  rw [coe_ofComplex_of_im_pos hz3]
  exact hlim.mono_left nhdsWithin_le_nhds

private theorem loc_reg {ω ρ : ℍ → ℂ} (h : Loc ω ρ) (τ : ℍ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ ∧
      (∀ᶠ z in 𝓝[≠] (τ : ℂ), reg ω (ofComplex z) = ρ τ / (z - τ) + g z) ∧
      (ρ τ = 0 → reg ω τ = g τ) := by
  obtain ⟨g, hg, he⟩ := h τ
  refine ⟨g, hg, ?_, fun h0 => ?_⟩
  · filter_upwards [reg_ofComplex_eventuallyEq hg he, he] with z h1 h2
    rw [h1, h2]
  · apply reg_eq_of_hasLim
    have hev : (fun z => ω (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)] g := by
      filter_upwards [he] with z hz
      rw [hz, h0, zero_div, zero_add]
    exact ((hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' hev.symm

private abbrev Pl (M : ℕ) (H : Subgroup (ZMod M)ˣ) : Type _ :=
  AlgebraicCurve.Place ℂ (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
  (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (ModularCurve.xHFunctionField M H))

private def Res (d : Pl M H →₀ ℂ) (τ : ℍ) : ℂ := (D.ramification τ : ℂ) * d (D.pt τ)

private theorem finsupp_eq_sum_smul_single_sub {α : Type*} [DecidableEq α] (d : α →₀ ℂ) {Q : α}
    (hQ : Q ∈ d.support) (hsum : d.sum (fun _ a => a) = 0) :
    ∑ v ∈ d.support.erase Q, d v • (Finsupp.single v (1 : ℂ) - Finsupp.single Q 1) = d := by
  have hS : ∑ v ∈ d.support.erase Q, d v = -d Q := by
    rw [Finset.sum_erase_eq_sub hQ]
    change d.sum (fun _ a => a) - d Q = -d Q
    rw [hsum, zero_sub]
  ext w
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.coe_sub, Pi.sub_apply, smul_eq_mul,
    Finsupp.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (d.support.erase Q) w (fun v => d v), Finset.sum_ite_irrel,
    Finset.sum_const_zero, hS]
  by_cases hQw : Q = w
  · subst hQw
    simp
  · rw [ite_eq_right hQw, sub_zero]
    by_cases hw : w ∈ d.support
    · rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm hQw, hw⟩)]
    · rw [ite_eq_right (fun h => hw (Finset.mem_of_mem_erase h)), eq_comm]
      exact Finsupp.notMem_support_iff.mp hw

variable {D} in
omit [NeZero M] in
private theorem Res_finset_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : ι → Pl M H →₀ ℂ) (τ : ℍ) :
    (∑ i ∈ s, a i • Res D (f i)) τ = Res D (∑ i ∈ s, a i • f i) τ := by
  simp only [Res, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem exists_good_twoPoint {τ₁ τ₂ : ℍ} (hne : D.pt τ₁ ≠ D.pt τ₂) :
    ∃ ω : ℍ → ℂ, Good (CohCarrier.GammaH M H) ω
      (Res D (Finsupp.single (D.pt τ₁) 1 - Finsupp.single (D.pt τ₂) 1)) := by
  classical
  obtain ⟨ω₀, r, hinv, hcusp, hr₁, hsupp, hloc⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH M H D hne
  have hsum : r.sum (fun _ a => a) = 0 := by
    refine ModularCurve.ComplexPlaceDictionaryOf.sum_residue_eq_zero_of_slashInvariant_gammaH M H D ω₀ r hinv
      hcusp (fun P hP => ?_) hloc
    rcases hsupp P (Finsupp.mem_support_iff.mp hP) with h | h
    · exact ⟨τ₁, h.symm⟩
    · exact ⟨τ₂, h.symm⟩
  have hPQ : r.sum (fun _ a => a) = r (D.pt τ₁) + r (D.pt τ₂) := by
    rw [Finsupp.sum_of_support_subset r (s := {D.pt τ₁, D.pt τ₂}) ?_ _ (fun _ _ => rfl)]
    · exact Finset.sum_pair hne
    · intro P hP
      rcases hsupp P (Finsupp.mem_support_iff.mp hP) with h | h <;> simp [h]
  set a := r (D.pt τ₁) with ha
  have hr₂ : r (D.pt τ₂) = -a := by
    rw [hPQ] at hsum
    linear_combination hsum
  have hr0 : ∀ τ, D.pt τ ≠ D.pt τ₁ → D.pt τ ≠ D.pt τ₂ → r (D.pt τ) = 0 := by
    intro τ h1 h2
    by_contra h
    rcases hsupp _ h with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hgood : Good (CohCarrier.GammaH M H) ω₀ (Res D r) := ⟨hinv, hcusp, hloc⟩
  refine ⟨a⁻¹ • ω₀, (hgood.smul a⁻¹).congr_res fun τ => ?_⟩
  simp only [Res, Pi.smul_apply, smul_eq_mul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  by_cases h₁ : D.pt τ₁ = D.pt τ
  · have h₂ : D.pt τ₂ ≠ D.pt τ := fun h => hne (h₁.trans h.symm)
    rw [ite_eq_left h₁, ite_eq_right h₂, ← h₁, ← ha]
    field_simp
    ring
  · rw [ite_eq_right h₁]
    by_cases h₂ : D.pt τ₂ = D.pt τ
    · rw [ite_eq_left h₂, ← h₂, hr₂]
      field_simp
      ring
    · rw [ite_eq_right h₂, hr0 τ (Ne.symm h₁) (Ne.symm h₂)]
      ring

private theorem exists_good_of_sum_eq_zero (d : Pl M H →₀ ℂ)
    (hsupp : ∀ v ∈ d.support, ∃ τ : ℍ, D.pt τ = v)
    (hsum : d.sum (fun _ a => a) = 0) : ∃ ω : ℍ → ℂ, Good (CohCarrier.GammaH M H) ω (Res D d) := by
  classical
  by_cases h0 : d = 0
  · subst h0
    exact ⟨0, Good.zero.congr_res fun τ => by simp [Res]⟩
  obtain ⟨Q, hQ⟩ := Finsupp.support_nonempty_iff.mpr h0
  obtain ⟨τQ, hτQ⟩ := hsupp Q hQ
  subst hτQ
  have key : ∀ v ∈ d.support.erase (D.pt τQ), ∃ ω : ℍ → ℂ,
      Good (CohCarrier.GammaH M H) ω (Res D (Finsupp.single v 1 - Finsupp.single (D.pt τQ) 1)) := by
    intro v hv
    obtain ⟨hvQ, hvS⟩ := Finset.mem_erase.mp hv
    obtain ⟨τv, hτv⟩ := hsupp v hvS
    subst hτv
    exact exists_good_twoPoint D hvQ
  choose! ωv hωv using key
  refine ⟨∑ v ∈ d.support.erase (D.pt τQ), d v • ωv v, ?_⟩
  have hG := Good.sum (Γ := CohCarrier.GammaH M H) (d.support.erase (D.pt τQ))
    (fun v => d v • ωv v)
    (fun v => d v • Res D (Finsupp.single v 1 - Finsupp.single (D.pt τQ) 1))
    fun v hv => (hωv v hv).smul (d v)
  refine hG.congr_res fun τ => ?_
  rw [Res_finset_sum_smul, finsupp_eq_sum_smul_single_sub d hQ hsum]

private theorem sum_eq_zero_of_degree_eq_zero
    (d₀ : AlgebraicCurve.Divisor ℂ (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
    (hdeg : AlgebraicCurve.Divisor.degree d₀ = 0) : d₀.sum (fun _ n => n) = 0 := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  haveI : (CohCarrier.GammaH M H).FiniteIndex := inferInstance
  have hdeg1 : ∀ v : Pl M H, v.deg = 1 := fun v =>
    ModularCurve.place_deg_eq_one_laurentBaseChange_qExpFunctionFieldC ℂ (CohCarrier.GammaH M H) hT
      (ModularCurve.xHFunctionField M H) rfl v
  have h1 : AlgebraicCurve.Divisor.degree d₀ = d₀.sum fun v n => n * (v.deg : ℤ) := by
    rw [AlgebraicCurve.Divisor.degree, Finsupp.liftAddHom_apply]
    rfl
  rw [h1] at hdeg
  simpa [hdeg1] using hdeg

end ThirdKindAssemblyH
end ComplexPlaceDictionaryOf
end ModularCurve

open ModularCurve.ComplexPlaceDictionaryOf.ThirdKindAssemblyH in
theorem ModularCurve.ComplexPlaceDictionaryOf.exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ ω : UpperHalfPlane → ℂ,
      (∀ γ ∈ CohCarrier.GammaH M H, ω ∣[(2 : ℤ)] γ = ω) ∧
      (∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[UpperHalfPlane.atImInfty] fun τ : UpperHalfPlane => Real.exp (-δ * τ.im)) ∧
      ∀ τ : UpperHalfPlane, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        (∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (UpperHalfPlane.ofComplex z) =
          (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : ℂ) / (z - τ) + g z) ∧
        ((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) = 0 → ω τ = g τ) := by
  classical
  set d₀ := Finsupp.mapDomain D.pt c with hd₀
  let d : Pl M H →₀ ℂ := Finsupp.mapRange (fun n : ℤ => (n : ℂ)) Int.cast_zero d₀
  have hd_apply : ∀ v, d v = (d₀ v : ℂ) := fun v => Finsupp.mapRange_apply ..
  have hsupp : ∀ v ∈ d.support, ∃ τ : ℍ, D.pt τ = v := by
    intro v hv
    have hv' : v ∈ d₀.support := Finsupp.support_mapRange hv
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv')
    exact ⟨τ, rfl⟩
  have hsum : d.sum (fun _ a => a) = 0 := by
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
    have h1 : (d₀.sum fun _ n => ((n : ℤ) : ℂ)) = ((d₀.sum fun _ n => n : ℤ) : ℂ) := by
      simp [Finsupp.sum]
    rw [h1, sum_eq_zero_of_degree_eq_zero d₀ hdeg, Int.cast_zero]
  obtain ⟨ω, hω⟩ := exists_good_of_sum_eq_zero D d hsupp hsum
  refine ⟨reg ω, inv_reg hω.inv, cusp_reg hω.cusp, fun τ => ?_⟩
  obtain ⟨g, hg, he, hv⟩ := loc_reg hω.loc τ
  have hres : Res D d τ = (((D.ramification τ : ℤ) * d₀ (D.pt τ) : ℤ) : ℂ) := by
    simp only [Res, hd_apply]
    push_cast
    ring
  refine ⟨g, hg, ?_, fun h0 => hv ?_⟩
  · filter_upwards [he] with z hz
    rw [hz, hres]
  · rw [hres, h0, Int.cast_zero]

/-
The Hecke-compositum degree: the degeneracy-cover degree multiplies.

Two headlines, because the pin states the same theorem twice and the port proves it once:

* `relfinrank_xHHeckeCompositum_eq_mul` — over `X_H(M)`, the full development below;
* `relfinrank_x1HeckeCompositum_eq_mul` — over `X₁(M)`, the `H := ⊥` instance of it, six
  lines at the bottom of the file.  The pin's `x1` file (884 lines) is *not* transcribed:
  every one of its 61 theorem/lemmas has a same-shape twin in the `xH` file, and the port
  holds the bridge `CohCarrier.GammaH_bot : CohCarrier.GammaH M ⊥ = Gamma1 M`, so the `x₁`
  statement is the `x_H` statement with `H := ⊥` (the three function fields are
  `qExpFunctionFieldC K _` of those subgroups and collapse by `rfl`).

For `ℓ, ℓ'` coprime, with `Γ_A = Γ_H(M) ⊓ Γ₀(Mℓ)`, `Γ_B = Γ_H(M) ⊓ Γ₀(Mℓ')` and
`Q = F(Γ_H(M))(q ^ ℓ)` the `q ↦ q ^ ℓ` stretch of the `q`-expansion function field of `Γ_H(M)`,

`[Q(F_A ⊔ F_B) : Q] = [F(Γ_H(M)) : F(Γ_B)] * [Q : Q F_A]`

over any `ℚ`-algebra `L` — the Hecke-compositum equality the `xH` Hecke operators are
built on.

The proof is the pin's.  It runs in three layers.

* **Groups.**  `Γ_H(M) = Γ₁(M)` up to a unipotent correction: every `g ∈ Γ_H(M)` factors
  `g = a · δ` with `a ∈ Γ₁(M)`, `δ ∈ Γ_H(M) ⊓ Γ₀(M ℓ ℓ')` chosen so that `g δ⁻¹` is
  congruent to `1` mod `M` (`exists_delta`); `Γ₁(M)` in turn factors through
  `Γ₁(M) ⊓ Γ₀(Mℓ)` and `Γ₁(M) ⊓ Γ₀(Mℓ')` (`exists_mul_eq_of_mem_Gamma1`, the Bezout
  argument).  The resulting surjection of coset spaces gives
  `[(Γ_H ⊓ Γ₀(Mℓ')) : Γ_H] ≤ [(Γ_H ⊓ Γ₀(Mℓ')) : (Γ_H ⊓ Γ₀(Mℓ))]`.
* **Over `ℂ`.**  `A(Γ) = adjoin ℂ (ratioSet Γ)` is `F(Γ)` for the groups at hand
  (`AA_GammaH_eq`, the only place the analytic input
  `qExpansion_div_mem_laurentBaseChange_xHFunctionField` enters), and the two engine
  bounds `relIndex_gamma0_le_relrank_adjoin_insert_jqNModC` and
  `relrank_adjoin_qExpansion_div_le_relIndex` sandwich the tower law
  `main_C`.
* **Base change `ℚ → L`.**  Everything is transported along `laurentBaseChange`
  (`relfinrank_laurentBaseChange_eq`), with a transcendental generator obtained from
  `JOneES.exists_transcendental_finiteDimensional_laurentBaseChange`.

The engine is `private`; the two headlines are the module's public content, each at its
wrapper's name and statement.  The ground this module stands on is frozen and is *not*
re-proved here:

* `ModularCurve/Degree/Relfinrank.lean` — the ten `RelFinrankKit` lemmas
  (`open ModularCurve.RelFinrankKit` gives the pin's call sites verbatim) and
  `relfinrank_laurentBaseChange_eq`;
* `ModularCurve/Degree/LaurentGlue.lean` — `laurentBaseChange_{map,sup,qExpFunctionFieldC}`;
* `ModularCurve/RelIndex/LeRelrank.lean` and `LeRelIndex.lean` — the two engine
  headlines, called in `main_C` and `relfinrank_FF1_FFB_le`;
* `ModularCurve/RelIndex/RatioField.lean` — `ratioSet` is the pin's `anSet`;
* `Modular/Algebra/CongruenceFactorization.lean` — the `Γ₁`/`Γ_H` Bézout
  factorizations and the relative-index inequality of the pin's `XHLDGroups`;
* `Modular/Algebra/HeckeDoubleCosets.lean` — `cocycle` (the pin's
  `conj_hyp_GammaH`) and `conj_hyp_top`;
* `ModularCurve/XH/DiamondLift.lean` — its `scoped instance finiteIndex_GammaH`;
* `ModularCurve/X1/QExpansionDiv.lean`, `X1/QExpandStretch.lean`,
  `X1/FunctionFieldBaseChange.lean` — the analytic ratio, the `q`-stretch of the ratio
  set, and the transcendental generator;
* `CongruenceSubgroup.{Gamma0_le_of_dvd,Gamma1_le_of_dvd,Gamma1_in_Gamma0}` are the
  pin's local `Gamma0_le_of_dvd` and the two congruence-subgroup facts.

`XHHeckeSol` holds the pin's `XHLDMain` block; the `XHLDGroups` block now lives in
`Modular/Algebra/CongruenceFactorization.lean`, and `conj_hyp_top`/`cocycle` in
`Modular/Algebra/HeckeDoubleCosets.lean`.  The pin's `XHLDField` block is
`RelFinrankKit`, its `XHLDLaurent` block is the frozen ground, so neither is
transcribed.

FLT provenance, pinned `aa2d8b3`:
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_relfinrank_xHHeckeCompositum_eq_mul.lean
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_relfinrank_xHHeckeCompositum_eq_mul.lean

https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_relfinrank_x1HeckeCompositum_eq_mul.lean
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_relfinrank_x1HeckeCompositum_eq_mul.lean

spec-pin: Theorems/Thm_ModularCurve_relfinrank_xHHeckeCompositum_eq_mul.lean
spec-pin: P2M/Sol/S_ModularCurve_relfinrank_xHHeckeCompositum_eq_mul.lean
spec-pin: Theorems/Thm_ModularCurve_relfinrank_x1HeckeCompositum_eq_mul.lean
-/
module

public import FLTForHuman.ModularCurve.Degree.LaurentGlue
public import FLTForHuman.ModularCurve.Degree.Relfinrank
public import FLTForHuman.ModularCurve.RelIndex.LeRelIndex
public import FLTForHuman.ModularCurve.RelIndex.LeRelrank
public import FLTForHuman.ModularCurve.X1.FunctionFieldBaseChange
public import FLTForHuman.ModularCurve.X1.QExpandStretch
public import FLTForHuman.ModularCurve.X1.QExpansionDiv
public import FLTForHuman.ModularCurve.XH.DiamondLift
public import FLTForHuman.Modular.Algebra.CongruenceFactorization
public import FLTForHuman.Modular.Algebra.HeckeDoubleCosets
public import FLTForHuman.ModularCurve.XH.FunctionField
public import FLTForHuman.NumberTheory.ModularForms.CongruenceSubgroupOrder

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups

open CongruenceSubgroup Matrix UpperHalfPlane IntermediateField Polynomial Cardinal
  HahnSeries

namespace ModularCurve

namespace XHHeckeSol

open RelFinrankKit Modular.Algebra Modular.Algebra.HeckeDoubleCosets

/-! ## The `FF` layer

`A(Γ) = adjoin ℂ (ratioSet Γ)` (the pin's `AA`, its `anSet` being `RelIndex.ratioSet`)
and `F(Γ) = qExpFunctionFieldC` (the pin's `FF`).  `AA_GammaH_eq` identifies the two at
`Γ_H(M)`: this is where the analytic input enters. -/

abbrev AA (Γ : Subgroup SL(2, ℤ)) : IntermediateField ℂ (LaurentSeries ℂ) :=
  adjoin ℂ (RelIndex.ratioSet Γ)

abbrev FF (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ)) :
    IntermediateField K (LaurentSeries K) :=
  qExpFunctionFieldC K Γ

private theorem FF_le_AA (Γ : Subgroup SL(2, ℤ)) : FF ℂ Γ ≤ AA Γ := by
  refine adjoin.mono ℂ _ _ ?_
  rintro x ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩
  have hf' : intSeriesC ℂ pf = HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 ⇑f) := by
    rw [intSeriesC]; exact congrArg _ hf
  have hg' : intSeriesC ℂ pg = HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 ⇑g) := by
    rw [intSeriesC]; exact congrArg _ hg
  refine ⟨k, f, g, ?_, by rw [hf', hg']; rfl⟩
  intro h0
  apply hg0
  rw [hg', h0, map_zero]

private theorem AA_GammaH_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    AA (CohCarrier.GammaH M H) = FF ℂ (CohCarrier.GammaH M H) := by
  refine le_antisymm ?_ (FF_le_AA _)
  refine adjoin_le_iff.mpr ?_
  rintro x ⟨k, f, g, hg, rfl⟩
  have hg' : g ≠ 0 := by
    intro h0
    apply hg
    rw [h0]
    exact qExpansion_zero 1
  have hmem := qExpansion_div_mem_laurentBaseChange_xHFunctionField M H f g hg'
  have hfield : laurentBaseChange ℂ (xHFunctionField M H) = FF ℂ (CohCarrier.GammaH M H) :=
    laurentBaseChange_qExpFunctionFieldC ℂ (CohCarrier.GammaH M H)
  rw [hfield] at hmem
  exact hmem

private theorem jqNModC_mem_FF (K : Type*) [Field K] {Γ' : Subgroup SL(2, ℤ)} (t : ℕ) [NeZero t]
    (h : Γ' ≤ Gamma0 t) : jqNModC K t ∈ FF K Γ' := by
  have hj : jqModC K ∈ intFormRatiosC K (⊤ : Subgroup SL(2, ℤ)) :=
    ModularCurve.jqModC_mem_intFormRatiosC K ⊤
  have hT : ModularGroup.T ∈ (⊤ : Subgroup SL(2, ℤ)) := Subgroup.mem_top _
  have hsub := ModularCurve.qExpand_image_intFormRatiosC_subset K (Γ := ⊤) (Γ' := Γ') hT t
    (conj_hyp_top t h)
  exact intFormRatiosC_subset K Γ' (hsub ⟨_, hj, rfl⟩)

private theorem map_FF_GammaH_le (K : Type*) [Field K] (M : ℕ) (H : Subgroup (ZMod M)ˣ) (t : ℕ)
    [NeZero M] [NeZero t] :
    (FF K (CohCarrier.GammaH M H)).map (qExpAlg K t) ≤ FF K (CohCarrier.GammaH M H ⊓ Gamma0 (M * t)) := by
  rw [← adjoin_qExpand_image]
  refine adjoin_le_iff.mpr ?_
  rintro x ⟨y, hy, rfl⟩
  have hsub := ModularCurve.qExpand_image_intFormRatiosC_subset K (Γ := CohCarrier.GammaH M H)
    (Γ' := CohCarrier.GammaH M H ⊓ Gamma0 (M * t)) (T_mem_GammaH M H) t
    (DiamondLift.XH.cocycle M H t)
  have hy' : qExpand K t y ∈ (FF K (CohCarrier.GammaH M H)).map (qExpAlg K t) := ⟨y, hy, rfl⟩
  have hmap : (FF K (CohCarrier.GammaH M H)).map (qExpAlg K t) =
      adjoin K (qExpand K t '' intFormRatiosC K (CohCarrier.GammaH M H)) := by
    show (qExpFunctionFieldC K (CohCarrier.GammaH M H)).map _ = _
    rw [qExpFunctionFieldC, adjoin_map]
    rfl
  rw [hmap] at hy'
  have := adjoin.mono K _ _ (hsub.trans (intFormRatiosC_subset K _)) hy'
  rwa [adjoin_self] at this

/-! ## The four fields and their inclusions

`Q = F(Γ_H)(q ^ ℓ)`, `F_A = F(Γ_A)`, `F_B = F(Γ_B)`, `roof = F_A ⊔ F_B(q ^ ℓ)`. -/

section Fields

variable (K : Type*) [Field K] (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ) [NeZero M] [NeZero ℓ]
  [NeZero ℓ']

abbrev GA : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)

abbrev GB : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ')

abbrev QQ : IntermediateField K (LaurentSeries K) :=
  (FF K (CohCarrier.GammaH M H)).map (qExpAlg K ℓ)

abbrev BP : IntermediateField K (LaurentSeries K) := (FF K (GB M H ℓ')).map (qExpAlg K ℓ)

abbrev roof : IntermediateField K (LaurentSeries K) := FF K (GA M H ℓ) ⊔ BP K M H ℓ ℓ'

omit [NeZero M] [NeZero ℓ] [NeZero ℓ'] in
private theorem FF1_le_FFB : FF K (CohCarrier.GammaH M H) ≤ FF K (GB M H ℓ') :=
  qExpFunctionFieldC_mono K inf_le_left

omit [NeZero ℓ'] in
theorem QQ_le_FFA : QQ K M H ℓ ≤ FF K (GA M H ℓ) := map_FF_GammaH_le K M H ℓ

omit [NeZero M] [NeZero ℓ'] in
theorem QQ_le_BP : QQ K M H ℓ ≤ BP K M H ℓ ℓ' := IntermediateField.map_mono _ (FF1_le_FFB K M H ℓ')

omit [NeZero ℓ'] in
theorem QQ_le_roof : QQ K M H ℓ ≤ roof K M H ℓ ℓ' := (QQ_le_FFA K M H ℓ).trans le_sup_left

end Fields

/-! ## The `ℂ` step

`main_C` is the heart: the two engine bounds and the tower law. -/

section OverC

variable (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ) [NeZero M] [NeZero ℓ] [NeZero ℓ']

private theorem theta_mem_BP : jqNModC ℂ (ℓ * (M * ℓ')) ∈ BP ℂ M H ℓ ℓ' := by
  have hN : NeZero (ℓ * (M * ℓ')) :=
    ⟨mul_ne_zero (NeZero.ne ℓ) (mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ'))⟩
  have hθ : jqNModC ℂ (M * ℓ') ∈ FF ℂ (GB M H ℓ') := jqNModC_mem_FF ℂ (M * ℓ') inf_le_right
  have : jqNModC ℂ (ℓ * (M * ℓ')) = qExpAlg ℂ ℓ (jqNModC ℂ (M * ℓ')) := by
    rw [qExpAlg_apply, jqNModC, jqNModC, qExpand_qExpand]
  rw [this]
  exact ⟨_, hθ, rfl⟩

omit [NeZero M] [NeZero ℓ] [NeZero ℓ'] in
private theorem Gamma0_inf_GA (hcop : Nat.Coprime ℓ ℓ') :
    Gamma0 (ℓ * (M * ℓ')) ⊓ GA M H ℓ = GB M H ℓ' ⊓ GA M H ℓ := by
  have hN : ℓ * (M * ℓ') = M * ℓ * ℓ' := by ring
  rw [hN, ← Gamma0_mul_inf_Gamma0_mul M ℓ ℓ' hcop]
  ext A
  simp only [GA, GB, Subgroup.mem_inf]
  tauto

private theorem relIndex_GB_le (hcop : Nat.Coprime ℓ ℓ') :
    (GB M H ℓ').relIndex (CohCarrier.GammaH M H) ≤ (Gamma0 (ℓ * (M * ℓ'))).relIndex (GA M H ℓ) := by
  rw [← Subgroup.inf_relIndex_right (Gamma0 _), Gamma0_inf_GA M H ℓ ℓ' hcop,
    Subgroup.inf_relIndex_right]
  exact relIndex_le_relIndex_infH M H ℓ ℓ' hcop

private theorem relIndex_GB_ne_zero : (GB M H ℓ').relIndex (CohCarrier.GammaH M H) ≠ 0 := by
  have hN : NeZero (M * ℓ') := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ')⟩
  have hfi : (GB M H ℓ').FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Gamma1 (M * ℓ'))
      (le_inf ((Gamma1_le_of_dvd (dvd_mul_right M ℓ')).trans (CohCarrier.Gamma1_le_GammaH M H))
        (Gamma1_in_Gamma0 _))
  intro h
  have := Subgroup.relIndex_mul_index (inf_le_left : GB M H ℓ' ≤ CohCarrier.GammaH M H)
  rw [h, zero_mul] at this
  exact Subgroup.FiniteIndex.index_ne_zero this.symm

private theorem relfinrank_FF1_FFB_le :
    relfinrank (FF ℂ (CohCarrier.GammaH M H)) (FF ℂ (GB M H ℓ')) ≤
      (GB M H ℓ').relIndex (CohCarrier.GammaH M H) := by
  have hU := ModularCurve.relrank_adjoin_qExpansion_div_le_relIndex (CohCarrier.GammaH M H)
    (GB M H ℓ') inf_le_left (T_mem_infH M H (M * ℓ')) (relIndex_GB_ne_zero M H ℓ')
  change relrank (AA (CohCarrier.GammaH M H)) (AA (GB M H ℓ')) ≤ _ at hU
  rw [AA_GammaH_eq] at hU
  exact relfinrank_le_of_relrank_le (FF1_le_FFB ℂ M H ℓ') (FF_le_AA _) hU

private theorem main_C (hcop : Nat.Coprime ℓ ℓ') :
    relfinrank (QQ ℂ M H ℓ) (roof ℂ M H ℓ ℓ') =
      relfinrank (FF ℂ (CohCarrier.GammaH M H)) (FF ℂ (GB M H ℓ')) *
        relfinrank (QQ ℂ M H ℓ) (FF ℂ (GA M H ℓ)) := by
  have hN : NeZero (ℓ * (M * ℓ')) :=
    ⟨mul_ne_zero (NeZero.ne ℓ) (mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ'))⟩
  set a := relfinrank (QQ ℂ M H ℓ) (FF ℂ (GA M H ℓ)) with ha
  set b := relfinrank (QQ ℂ M H ℓ) (BP ℂ M H ℓ ℓ') with hb
  set r := relfinrank (QQ ℂ M H ℓ) (roof ℂ M H ℓ ℓ') with hr
  have hbb : b = relfinrank (FF ℂ (CohCarrier.GammaH M H)) (FF ℂ (GB M H ℓ')) :=
    relfinrank_map_map _ _ _
  rw [← hbb]
  have hQA : QQ ℂ M H ℓ ≤ FF ℂ (GA M H ℓ) := QQ_le_FFA ℂ M H ℓ
  have hQB : QQ ℂ M H ℓ ≤ BP ℂ M H ℓ ℓ' := QQ_le_BP ℂ M H ℓ ℓ'
  have hAroof : FF ℂ (GA M H ℓ) ≤ roof ℂ M H ℓ ℓ' := le_sup_left
  have hBroof : BP ℂ M H ℓ ℓ' ≤ roof ℂ M H ℓ ℓ' := le_sup_right
  have htowerA := relfinrank_mul_relfinrank hQA hAroof
  have htowerB := relfinrank_mul_relfinrank hQB hBroof
  by_cases ha0 : a = 0
  · rw [ha0, mul_zero]
    rw [← hr, ← ha, ha0, zero_mul] at htowerA
    exact htowerA.symm
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul]
    rw [← hr, ← hb, hb0, zero_mul] at htowerB
    exact htowerB.symm
  obtain ⟨hrle, hr0⟩ := relfinrank_sup_le hQA hQB ha0 hb0
  rw [← hr, ← ha, ← hb] at hrle
  rw [← hr, ← ha] at htowerA
  set t := relfinrank (FF ℂ (GA M H ℓ)) (roof ℂ M H ℓ ℓ') with ht
  have ht0 : t ≠ 0 := by
    intro h0; apply hr0; rw [← hr, ← htowerA, h0, mul_zero]
  have hθroof : jqNModC ℂ (ℓ * (M * ℓ')) ∈ roof ℂ M H ℓ ℓ' := hBroof (theta_mem_BP M H ℓ ℓ')
  obtain ⟨hint, hdeg⟩ := isIntegral_and_finrank_adjoin_le_relfinrank hAroof ht0 hθroof
  obtain ⟨hint', _⟩ := isIntegral_and_natDegree_minpoly_le (FF_le_AA (GA M H ℓ)) hint
  have hdeg' := finrank_adjoin_simple_le_of_le (FF_le_AA (GA M H ℓ)) hint
  have hC := ModularCurve.relIndex_gamma0_le_relrank_adjoin_insert_jqNModC (GA M H ℓ)
    (T_mem_infH M H (M * ℓ)) (ℓ * (M * ℓ'))
  change ((Gamma0 (ℓ * (M * ℓ'))).relIndex (GA M H ℓ) : Cardinal) ≤
    relrank (AA (GA M H ℓ))
      (adjoin ℂ (insert (jqNModC ℂ (ℓ * (M * ℓ'))) (RelIndex.ratioSet (GA M H ℓ)))) at hC
  rw [AA, relrank_adjoin_insert_eq hint', Nat.cast_le] at hC
  have hidx := relIndex_GB_le M H ℓ ℓ' hcop
  have hup := relfinrank_FF1_FFB_le M H ℓ'
  rw [← hbb] at hup
  have hbt : b ≤ t := hup.trans (hidx.trans (hC.trans (hdeg'.trans hdeg)))
  refine le_antisymm ((mul_comm a b) ▸ hrle) ?_
  calc b * a = a * b := mul_comm _ _
    _ ≤ a * t := Nat.mul_le_mul_left a hbt
    _ = r := htowerA

end OverC

/-! ## The base change `ℚ → L` -/

section BaseChange

variable (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ) [NeZero M] [NeZero ℓ] [NeZero ℓ']

private theorem FF_eq_bc (L : Type*) [Field L] [Algebra ℚ L] (Γ : Subgroup SL(2, ℤ)) :
    FF L Γ = laurentBaseChange L (FF ℚ Γ) := (laurentBaseChange_qExpFunctionFieldC L Γ).symm

omit [NeZero M] [NeZero ℓ'] in
private theorem QQ_eq_bc (L : Type*) [Field L] [Algebra ℚ L] :
    QQ L M H ℓ = laurentBaseChange L (QQ ℚ M H ℓ) := by
  rw [QQ, QQ, laurentBaseChange_map, laurentBaseChange_qExpFunctionFieldC]

omit [NeZero M] [NeZero ℓ'] in
private theorem roof_eq_bc (L : Type*) [Field L] [Algebra ℚ L] :
    roof L M H ℓ ℓ' = laurentBaseChange L (roof ℚ M H ℓ ℓ') := by
  rw [roof, roof, laurentBaseChange_sup, BP, BP, laurentBaseChange_map,
    laurentBaseChange_qExpFunctionFieldC, laurentBaseChange_qExpFunctionFieldC]

private theorem exists_witness_gen (L : Type*) [Field L] [Algebra ℚ L] :
    ∃ t : LaurentSeries L, t ∈ FF L (CohCarrier.GammaH M H) ∧ Transcendental L t ∧
      relfinrank L⟮t⟯ (FF L (CohCarrier.GammaH M H)) ≠ 0 := by
  obtain ⟨x, hxtr, hxfin⟩ :=
    ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange L
      (CohCarrier.GammaH M H) (T_mem_GammaH M H)
  have := hxfin
  have hR : relfinrank L⟮(x : LaurentSeries L)⟯ (laurentBaseChange L (FF ℚ (CohCarrier.GammaH M H))) ≠ 0 := by
    rw [relfinrank_adjoin_simple_eq_finrank]
    convert (Module.finrank_pos (R := ↥L⟮x⟯)
      (M := ↥(laurentBaseChange L (FF ℚ (CohCarrier.GammaH M H))))).ne' using 3
  refine ⟨x, ?_, transcendental_coe hxtr, ?_⟩
  · show (x : LaurentSeries L) ∈ qExpFunctionFieldC L (CohCarrier.GammaH M H)
    rw [← laurentBaseChange_qExpFunctionFieldC L (CohCarrier.GammaH M H)]
    exact x.2
  · show relfinrank L⟮(x : LaurentSeries L)⟯ (qExpFunctionFieldC L (CohCarrier.GammaH M H)) ≠ 0
    rw [← laurentBaseChange_qExpFunctionFieldC L (CohCarrier.GammaH M H)]
    exact hR

omit [NeZero ℓ'] in
private theorem exists_witnesses :
    ∃ t₁ : LaurentSeries ℚ, t₁ ∈ FF ℚ (CohCarrier.GammaH M H) ∧ Transcendental ℚ t₁ ∧
      relfinrank ℚ⟮t₁⟯ (FF ℚ (CohCarrier.GammaH M H)) ≠ 0 ∧
      qExpand ℚ ℓ t₁ ∈ QQ ℚ M H ℓ ∧ Transcendental ℚ (qExpand ℚ ℓ t₁) ∧
      relfinrank ℚ⟮qExpand ℚ ℓ t₁⟯ (QQ ℚ M H ℓ) ≠ 0 := by
  obtain ⟨t₁, ht₁, htr, hR⟩ := exists_witness_gen M H ℚ
  refine ⟨t₁, ht₁, htr, hR, ⟨_, ht₁, rfl⟩, transcendental_map (qExpAlg ℚ ℓ) htr, ?_⟩
  have hmap : ℚ⟮qExpand ℚ ℓ t₁⟯ = (ℚ⟮t₁⟯).map (qExpAlg ℚ ℓ) := by
    rw [adjoin_map, Set.image_singleton]; rfl
  rw [hmap, QQ, relfinrank_map_map]
  exact hR

omit [NeZero ℓ'] in
private theorem relfinrank_bc (L : Type*) [Field L] [Algebra ℚ L] :
    relfinrank (QQ L M H ℓ) (roof L M H ℓ ℓ') = relfinrank (QQ ℚ M H ℓ) (roof ℚ M H ℓ ℓ') ∧
    relfinrank (QQ L M H ℓ) (FF L (GA M H ℓ)) = relfinrank (QQ ℚ M H ℓ) (FF ℚ (GA M H ℓ)) ∧
    relfinrank (FF L (CohCarrier.GammaH M H)) (FF L (GB M H ℓ')) =
      relfinrank (FF ℚ (CohCarrier.GammaH M H)) (FF ℚ (GB M H ℓ')) := by
  obtain ⟨t₁, ht₁, ht₁tr, hR₁, ht₂, ht₂tr, hR₂⟩ := exists_witnesses M H ℓ
  refine ⟨?_, ?_, ?_⟩
  · rw [QQ_eq_bc, roof_eq_bc]
    exact ModularCurve.relfinrank_laurentBaseChange_eq L (QQ_le_roof ℚ M H ℓ ℓ') ht₂ ht₂tr hR₂
  · rw [QQ_eq_bc, FF_eq_bc L]
    exact ModularCurve.relfinrank_laurentBaseChange_eq L (QQ_le_FFA ℚ M H ℓ) ht₂ ht₂tr hR₂
  · rw [FF_eq_bc L, FF_eq_bc L]
    exact ModularCurve.relfinrank_laurentBaseChange_eq L (FF1_le_FFB ℚ M H ℓ') ht₁ ht₁tr hR₁

private theorem main_L (L : Type*) [Field L] [Algebra ℚ L] (hcop : Nat.Coprime ℓ ℓ') :
    relfinrank (QQ L M H ℓ) (roof L M H ℓ ℓ') =
      relfinrank (FF L (CohCarrier.GammaH M H)) (FF L (GB M H ℓ')) *
        relfinrank (QQ L M H ℓ) (FF L (GA M H ℓ)) := by
  obtain ⟨h1, h2, h3⟩ := relfinrank_bc M H ℓ ℓ' L
  obtain ⟨c1, c2, c3⟩ := relfinrank_bc M H ℓ ℓ' ℂ
  rw [h1, h2, h3, ← c1, ← c2, ← c3]
  exact main_C M H ℓ ℓ' hcop

end BaseChange

/-! ## The headline -/

private theorem solution (L : Type*) [Field L] [Algebra ℚ L]
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ) [NeZero ℓ] [NeZero ℓ']
    (hℓ : Nat.Coprime ℓ ℓ') :
    IntermediateField.relfinrank
        (IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
          (ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField M H) :
            Set (LaurentSeries L))))
        (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)) ⊔
          IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
            (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ')) :
              Set (LaurentSeries L))))
      = IntermediateField.relfinrank
            (ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField M H))
            (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ')))
        * IntermediateField.relfinrank
            (IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
              (ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField M H) :
                Set (LaurentSeries L))))
            (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ))) := by
  change IntermediateField.relfinrank
      (IntermediateField.adjoin L
        (qExpand L ℓ '' (laurentBaseChange L (FF ℚ (CohCarrier.GammaH M H)) : Set (LaurentSeries L))))
      (laurentBaseChange L (FF ℚ (GA M H ℓ)) ⊔
        IntermediateField.adjoin L
          (qExpand L ℓ '' (laurentBaseChange L (FF ℚ (GB M H ℓ')) : Set (LaurentSeries L))))
    = IntermediateField.relfinrank (laurentBaseChange L (FF ℚ (CohCarrier.GammaH M H)))
        (laurentBaseChange L (FF ℚ (GB M H ℓ'))) *
      IntermediateField.relfinrank
        (IntermediateField.adjoin L
          (qExpand L ℓ '' (laurentBaseChange L (FF ℚ (CohCarrier.GammaH M H)) : Set (LaurentSeries L))))
        (laurentBaseChange L (FF ℚ (GA M H ℓ)))
  rw [laurentBaseChange_qExpFunctionFieldC, laurentBaseChange_qExpFunctionFieldC,
    laurentBaseChange_qExpFunctionFieldC, adjoin_qExpand_image, adjoin_qExpand_image]
  exact main_L M H ℓ ℓ' L hℓ

end XHHeckeSol

/-- **The Hecke-compositum degree.**  For `ℓ, ℓ'` coprime the degree of
`Q(F_A ⊔ F_B)` over `Q = F(Γ_H(M))(q ^ ℓ)` is the product of the degree of `F(Γ_H(M))`
over `F(Γ_H(M) ⊓ Γ₀(Mℓ'))` and the degree of `Q` over `Q F_A`, over any `ℚ`-algebra `L`.
Verbatim from `Theorems/Thm_ModularCurve_relfinrank_xHHeckeCompositum_eq_mul.lean`. -/
theorem relfinrank_xHHeckeCompositum_eq_mul (L : Type*) [Field L] [Algebra ℚ L]
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ) [NeZero ℓ] [NeZero ℓ']
    (hℓ : Nat.Coprime ℓ ℓ') :
    IntermediateField.relfinrank
        (IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
          (ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField M H) :
            Set (LaurentSeries L))))
        (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)) ⊔
          IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
            (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ')) :
              Set (LaurentSeries L))))
      = IntermediateField.relfinrank
            (ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField M H))
            (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ')))
        * IntermediateField.relfinrank
            (IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
              (ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField M H) :
                Set (LaurentSeries L))))
            (ModularCurve.laurentBaseChange L (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ))) :=
  XHHeckeSol.solution L M H ℓ ℓ' hℓ

/-- **The Hecke-compositum degree over `X₁(M)`.**  The `xH` theorem at `H := ⊥`, since
`CohCarrier.GammaH M ⊥ = Gamma1 M`.  Verbatim from
`Theorems/Thm_ModularCurve_relfinrank_x1HeckeCompositum_eq_mul.lean`; the pin's
`S_ModularCurve_relfinrank_x1HeckeCompositum_eq_mul.lean` is not transcribed. -/
theorem relfinrank_x1HeckeCompositum_eq_mul (L : Type*) [Field L] [Algebra ℚ L]
    (M : ℕ) [NeZero M] (ℓ ℓ' : ℕ) [NeZero ℓ] [NeZero ℓ'] (hℓ : Nat.Coprime ℓ ℓ') :
    IntermediateField.relfinrank
        (IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
          (ModularCurve.laurentBaseChange L (ModularCurve.x1FunctionField M) :
            Set (LaurentSeries L))))
        (ModularCurve.laurentBaseChange L (ModularCurve.x1x0FunctionFieldC ℚ M (M * ℓ)) ⊔
          IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
            (ModularCurve.laurentBaseChange L (ModularCurve.x1x0FunctionFieldC ℚ M (M * ℓ')) :
              Set (LaurentSeries L))))
      = IntermediateField.relfinrank
            (ModularCurve.laurentBaseChange L (ModularCurve.x1FunctionField M))
            (ModularCurve.laurentBaseChange L (ModularCurve.x1x0FunctionFieldC ℚ M (M * ℓ')))
        * IntermediateField.relfinrank
            (IntermediateField.adjoin L (ModularCurve.qExpand L ℓ ''
              (ModularCurve.laurentBaseChange L (ModularCurve.x1FunctionField M) :
                Set (LaurentSeries L))))
            (ModularCurve.laurentBaseChange L (ModularCurve.x1x0FunctionFieldC ℚ M (M * ℓ))) := by
  have h := relfinrank_xHHeckeCompositum_eq_mul L M ⊥ ℓ ℓ' hℓ
  simpa only [CohCarrier.GammaH_bot, xHFunctionFieldC, x1FunctionFieldC, xHTopFunctionFieldC,
    x1x0FunctionFieldC, xHFunctionField, x1FunctionField] using h

end ModularCurve

end

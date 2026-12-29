/-
# Divisibility of `Pic⁰` and the count of its torsion

Over an algebraically closed field of characteristic zero, a degree-zero divisor of a function field
is `n` times a divisor modulo principal divisors.  For the divisor `P - Q` of two places that is the
divisibility of the order of a single function: there is a nonzero function whose order at every
place differs from `(P - Q) v` by a multiple of `n`.

**The route.**  Uniformizers at `P` and `Q` generate finite extensions `K₀ ⊆ F₀ ⊆ F` over which the
two places are defined; there the row is proved, then ascended to `ℂ`, where the complex instance
(`Place.exists_natCast_dvd_ord_sub_single_sub_single_complex`) supplies the function, and finally
descended again along `F₀ ⊆ F` by `Divisor.exists_natCast_dvd_ord_sub_of_constantFieldExtension`.
The ascent is the point: a place of `F₁` either lies over a place of `F₀` — and then the order and
the single-sub-single reading transfer — or is trivial on `F₀`, in which case both sides vanish.

Wire: `spec/check_port.py` diffs every public declaration of this module against the pin files
named by the `spec-pin:` lines below.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_exists_natCast_dvd_ord_sub_single_sub_single.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_exists_natCast_dvd_ord_sub_single_sub_single.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_exists_nsmul_eq.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_exists_nsmul_eq.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_abelJacobiCard_genus.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_abelJacobiCard_genus.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Genus.ConstantFieldExtensionDivisor
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldDescent
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldExtensionExists
public import FLTForHuman.AlgebraicCurve.Pic0.Divisibility
public import FLTForHuman.AlgebraicCurve.Pic0.PeriodCard
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.Place.FromValuationSubring

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

section Basic

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨f, hf⟩ : v.toValuationSubring)) (by simpa [Subtype.ext_iff] using hf0) hπ
  have hcoe : f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (n : ℤ)) := by
    have h := congrArg (Subtype.val) hu
    push_cast at h
    rw [zpow_natCast]
    exact h
  rw [hcoe, v.ord_unit_smul_zpow u hπ (n : ℤ)]
  exact Int.natCast_nonneg n

private theorem ord_eq_zero_of_mem_of_inv_mem {f : F} (h1 : f ∈ v.toValuationSubring)
    (h2 : f⁻¹ ∈ v.toValuationSubring) : v.ord f = 0 := by
  have a := ord_nonneg_of_mem v h1
  have b := ord_nonneg_of_mem v h2
  rw [v.ord_inv] at b
  omega

private theorem exists_ord_eq_one : ∃ π : F, v.ord π = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  exact ⟨π, v.ord_coe_irreducible hπ⟩

private theorem inv_not_mem_of_ord_eq_one {π : F} (h : v.ord π = 1) : π⁻¹ ∉ v.toValuationSubring := by
  intro hmem
  have := ord_nonneg_of_mem v hmem
  rw [v.ord_inv] at this
  omega

end Basic

section CFE

variable {K₀ F₀ K₁ F₁ : Type*} [Field K₀] [Field F₀] [Field K₁] [Field F₁]
  [Algebra K₀ F₀] [Algebra K₁ F₁] [Algebra K₀ K₁] [Algebra F₀ F₁] [Algebra K₀ F₁]
  [IsScalarTower K₀ K₁ F₁] [IsScalarTower K₀ F₀ F₁]
  [IsAlgClosed K₀] [CharZero K₀]
  (hfg₀ : ∃ x : F₀, Transcendental K₀ x ∧
    FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀)
  (hfg₁ : ∃ x : F₁, Transcendental K₁ x ∧
    FiniteDimensional (IntermediateField.adjoin K₁ ({x} : Set F₁)) F₁)
  [IsCurveOver K₀ F₀]
  (hgen : IntermediateField.adjoin K₁ (Set.range (algebraMap F₀ F₁)) = ⊤)

omit [IsAlgClosed K₀] [IsCurveOver K₀ F₀] in
include hfg₀ in

private theorem over_or_trivial (v₁ : Place K₁ F₁) :
    (∃ v₀ : Place K₀ F₀,
        v₁.toValuationSubring.comap (algebraMap F₀ F₁) = v₀.toValuationSubring) ∨
      (∀ y : F₀, algebraMap F₀ F₁ y ∈ v₁.toValuationSubring) := by
  by_cases h : ∀ y : F₀, algebraMap F₀ F₁ y ∈ v₁.toValuationSubring
  · exact Or.inr h
  · left
    push Not at h
    obtain ⟨x, -, hfin⟩ := hfg₀
    have : FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀ := hfin
    have hwK : ∀ a : K₀, algebraMap F₀ F₁ (algebraMap K₀ F₀ a) ∈ v₁.toValuationSubring := by
      intro a
      rw [← IsScalarTower.algebraMap_apply K₀ F₀ F₁ a, IsScalarTower.algebraMap_apply K₀ K₁ F₁ a]
      exact v₁.algebraMap_mem' _
    obtain ⟨v₀, hv₀⟩ :=
      AlgebraicCurve.Place.exists_toValuationSubring_eq_comap_ringHom (K := K₀) x
        (algebraMap F₀ F₁) v₁.toValuationSubring hwK h
    exact ⟨v₀, hv₀.symm⟩

omit [Algebra K₀ K₁] [Algebra K₀ F₁] [IsScalarTower K₀ K₁ F₁] [IsScalarTower K₀ F₀ F₁]
  [IsAlgClosed K₀] [CharZero K₀] [IsCurveOver K₀ F₀] in

private theorem not_over_of_trivial {v₁ : Place K₁ F₁}
    (htriv : ∀ y : F₀, algebraMap F₀ F₁ y ∈ v₁.toValuationSubring) (v₀ : Place K₀ F₀) :
    v₁.toValuationSubring.comap (algebraMap F₀ F₁) ≠ v₀.toValuationSubring := by
  intro hv
  apply v₀.ne_top'
  rw [← hv]
  ext y
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact htriv y

include hfg₀ hfg₁ hgen in

private theorem eq_of_over_of_over {v₁ w₁ : Place K₁ F₁} {v₀ : Place K₀ F₀}
    (hv : v₁.toValuationSubring.comap (algebraMap F₀ F₁) = v₀.toValuationSubring)
    (hw : w₁.toValuationSubring.comap (algebraMap F₀ F₁) = v₀.toValuationSubring) :
    v₁ = w₁ := by
  obtain ⟨P', -, -, huniq⟩ :=
    AlgebraicCurve.Place.exists_comap_algebraMap_eq_of_constantFieldExtension K₀ F₀ K₁ F₁
      hfg₀ hfg₁ hgen v₀
  exact (huniq v₁ hv).trans (huniq w₁ hw).symm

include hfg₀ hfg₁ hgen in

private theorem ord_eq_of_over {v₁ : Place K₁ F₁} {v₀ : Place K₀ F₀}
    (hv : v₁.toValuationSubring.comap (algebraMap F₀ F₁) = v₀.toValuationSubring) (f : F₀) :
    v₁.ord (algebraMap F₀ F₁ f) = v₀.ord f := by
  obtain ⟨P', -, hord, huniq⟩ :=
    AlgebraicCurve.Place.exists_comap_algebraMap_eq_of_constantFieldExtension K₀ F₀ K₁ F₁
      hfg₀ hfg₁ hgen v₀
  rw [huniq v₁ hv]
  exact hord f

include hfg₀ hfg₁ hgen in

private theorem eq_iff_eq_of_over {v₁ P₁ : Place K₁ F₁} {v₀ P₀ : Place K₀ F₀}
    (hv : v₁.toValuationSubring.comap (algebraMap F₀ F₁) = v₀.toValuationSubring)
    (hP : P₁.toValuationSubring.comap (algebraMap F₀ F₁) = P₀.toValuationSubring) :
    v₁ = P₁ ↔ v₀ = P₀ := by
  constructor
  · rintro rfl
    exact Place.ext (hv.symm.trans hP)
  · rintro rfl
    exact eq_of_over_of_over hfg₀ hfg₁ hgen hv hP

include hfg₀ hfg₁ hgen in

private theorem single_sub_single_eq_of_over {v₁ P₁ Q₁ : Place K₁ F₁} {v₀ P₀ Q₀ : Place K₀ F₀}
    (hv : v₁.toValuationSubring.comap (algebraMap F₀ F₁) = v₀.toValuationSubring)
    (hP : P₁.toValuationSubring.comap (algebraMap F₀ F₁) = P₀.toValuationSubring)
    (hQ : Q₁.toValuationSubring.comap (algebraMap F₀ F₁) = Q₀.toValuationSubring) :
    (Finsupp.single P₁ 1 - Finsupp.single Q₁ 1 : Divisor K₁ F₁) v₁ =
      (Finsupp.single P₀ 1 - Finsupp.single Q₀ 1 : Divisor K₀ F₀) v₀ := by
  classical
  have hPiff : (P₁ = v₁) ↔ (P₀ = v₀) := by
    rw [eq_comm, eq_iff_eq_of_over hfg₀ hfg₁ hgen hv hP, eq_comm]
  have hQiff : (Q₁ = v₁) ↔ (Q₀ = v₀) := by
    rw [eq_comm, eq_iff_eq_of_over hfg₀ hfg₁ hgen hv hQ, eq_comm]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  by_cases hp : P₀ = v₀ <;> by_cases hq : Q₀ = v₀ <;>
    simp [hp, hq, hPiff.mpr, hQiff.mpr, mt hPiff.mp, mt hQiff.mp]

omit [Algebra K₀ K₁] [Algebra K₀ F₁] [IsScalarTower K₀ K₁ F₁] [IsScalarTower K₀ F₀ F₁]
  [IsAlgClosed K₀] [CharZero K₀] [IsCurveOver K₀ F₀] in

private theorem single_sub_single_eq_zero_of_not_over {v₁ P₁ Q₁ : Place K₁ F₁} {P₀ Q₀ : Place K₀ F₀}
    (hv : ∀ v₀ : Place K₀ F₀,
      v₁.toValuationSubring.comap (algebraMap F₀ F₁) ≠ v₀.toValuationSubring)
    (hP : P₁.toValuationSubring.comap (algebraMap F₀ F₁) = P₀.toValuationSubring)
    (hQ : Q₁.toValuationSubring.comap (algebraMap F₀ F₁) = Q₀.toValuationSubring) :
    (Finsupp.single P₁ 1 - Finsupp.single Q₁ 1 : Divisor K₁ F₁) v₁ = 0 := by
  classical
  have h1 : P₁ ≠ v₁ := fun h => hv P₀ (h ▸ hP)
  have h2 : Q₁ ≠ v₁ := fun h => hv Q₀ (h ▸ hQ)
  simp [h1, h2]

include hfg₀ hfg₁ hgen in

private theorem dvd_ascend {n : ℕ} {P₀ Q₀ : Place K₀ F₀} {P₁ Q₁ : Place K₁ F₁}
    (hP : P₁.toValuationSubring.comap (algebraMap F₀ F₁) = P₀.toValuationSubring)
    (hQ : Q₁.toValuationSubring.comap (algebraMap F₀ F₁) = Q₀.toValuationSubring)
    {f : F₀}
    (hdiv : ∀ v₀ : Place K₀ F₀,
      (n : ℤ) ∣ v₀.ord f - (Finsupp.single P₀ 1 - Finsupp.single Q₀ 1 : Divisor K₀ F₀) v₀)
    (v₁ : Place K₁ F₁) :
    (n : ℤ) ∣ v₁.ord (algebraMap F₀ F₁ f) -
      (Finsupp.single P₁ 1 - Finsupp.single Q₁ 1 : Divisor K₁ F₁) v₁ := by
  rcases over_or_trivial (K₁ := K₁) (F₁ := F₁) hfg₀ v₁ with ⟨v₀, hv⟩ | htriv
  · rw [ord_eq_of_over hfg₀ hfg₁ hgen hv, single_sub_single_eq_of_over hfg₀ hfg₁ hgen hv hP hQ]
    exact hdiv v₀
  · rw [single_sub_single_eq_zero_of_not_over (not_over_of_trivial htriv) hP hQ,
      ord_eq_zero_of_mem_of_inv_mem v₁ (htriv f) (by rw [← map_inv₀]; exact htriv f⁻¹)]
    simp

end CFE

private theorem essFiniteType_of_fg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    Algebra.EssFiniteType K F := by
  obtain ⟨x, -, hfin⟩ := hfg
  have h1 : Algebra.EssFiniteType K (IntermediateField.adjoin K ({x} : Set F)) :=
    IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x))
  have h2 : Algebra.EssFiniteType (IntermediateField.adjoin K ({x} : Set F)) F := inferInstance
  exact Algebra.EssFiniteType.comp K (IntermediateField.adjoin K ({x} : Set F)) F

open AlgebraicCurve.Place in

/-- **`n` divides the divisor `P - Q` modulo principal divisors.**  A nonzero function has order
congruent to `(P - Q) v` modulo `n` at every place `v`. -/
theorem AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single (K F : Type*) [Field K]
    [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (n : ℕ) (hn : n ≠ 0) (P Q : Place K F) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F,
      (n : ℤ) ∣ v.ord f - (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F) v := by
  classical

  obtain ⟨πP, hπP⟩ := exists_ord_eq_one P
  obtain ⟨πQ, hπQ⟩ := exists_ord_eq_one Q

  obtain ⟨K₀, F₀, _, _, _, _, _, _, _, _, algC, _, _, _, hfg₀, htop, ht⟩ :=
    AlgebraicCurve.exists_constantFieldDescent_finset K F hfg ({πP, πQ} : Finset F)
  have : CharZero K₀ := (algebraMap K₀ K).charZero

  have restrict_of_unif : ∀ (R : Place K F) (π : F), R.ord π = 1 →
      π ∈ Set.range (algebraMap F₀ F) →
      ∃ R₀ : Place K₀ F₀, R.toValuationSubring.comap (algebraMap F₀ F) = R₀.toValuationSubring := by
    intro R π hπ hmem
    rcases over_or_trivial (K₁ := K) (F₁ := F) hfg₀ R with h | htriv
    · exact h
    · exfalso
      obtain ⟨p, hp⟩ := hmem
      apply inv_not_mem_of_ord_eq_one R hπ
      rw [← hp, ← map_inv₀]
      exact htriv p⁻¹
  have hπPmem : πP ∈ Set.range (algebraMap F₀ F) := ht (by simp)
  have hπQmem : πQ ∈ Set.range (algebraMap F₀ F) := ht (by simp)
  obtain ⟨P₀, hP₀⟩ := restrict_of_unif P πP hπP hπPmem
  obtain ⟨Q₀, hQ₀⟩ := restrict_of_unif Q πQ hπQ hπQmem

  let _ : Algebra K₀ ℂ := algC
  have : Algebra.EssFiniteType K₀ F₀ := essFiniteType_of_fg hfg₀
  have : PerfectField K₀ := PerfectField.ofCharZero
  have : HasCanonicalDivisor (K := K₀) (F := F₀) :=
    AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver
  obtain ⟨Fc, _, _, _, _, _, _, _, _, hfgc, hgenc⟩ :=
    AlgebraicCurve.exists_constantFieldExtension K₀ F₀ ℂ hfg₀
  obtain ⟨Pc, hPc, -, -⟩ :=
    AlgebraicCurve.Place.exists_comap_algebraMap_eq_of_constantFieldExtension K₀ F₀ ℂ Fc
      hfg₀ hfgc hgenc P₀
  obtain ⟨Qc, hQc, -, -⟩ :=
    AlgebraicCurve.Place.exists_comap_algebraMap_eq_of_constantFieldExtension K₀ F₀ ℂ Fc
      hfg₀ hfgc hgenc Q₀

  obtain ⟨fc, hfc0, hfc⟩ :=
    AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex Fc hfgc n hn Pc Qc

  obtain ⟨f₀, hf₀0, hf₀⟩ :=
    AlgebraicCurve.Divisor.exists_natCast_dvd_ord_sub_of_constantFieldExtension K₀ F₀ ℂ Fc
      hfg₀ hfgc hgenc n hn
      (Finsupp.single P₀ 1 - Finsupp.single Q₀ 1) (Finsupp.single Pc 1 - Finsupp.single Qc 1)
      (fun v' v hv => single_sub_single_eq_of_over hfg₀ hfgc hgenc hv hPc hQc)
      (fun v' hv' => single_sub_single_eq_zero_of_not_over hv' hPc hQc)
      ⟨fc, hfc0, hfc⟩

  exact ⟨algebraMap F₀ F f₀, by simpa using hf₀0, dvd_ascend hfg₀ hfg htop hP₀ hQ₀ hf₀⟩

namespace AlgebraicCurve.Pic0

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private def nMulModPrincipal (K F : Type*) [Field K] [Field F] [Algebra K F] (n : ℕ) :
    AddSubgroup (Divisor K F) where
  carrier := {D | ∃ E : Divisor K F, D - n • E ∈ Divisor.principal (K := K) (F := F)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro D D' ⟨E, hE⟩ ⟨E', hE'⟩
    refine ⟨E + E', ?_⟩
    have h := add_mem hE hE'
    convert h using 1
    simp only [smul_add]
    abel
  neg_mem' := by
    rintro D ⟨E, hE⟩
    refine ⟨-E, ?_⟩
    have h := neg_mem hE
    convert h using 1
    simp only [smul_neg]
    abel

private theorem mem_nMulModPrincipal {n : ℕ} {D : Divisor K F} :
    D ∈ nMulModPrincipal K F n ↔ ∃ E : Divisor K F, D - n • E ∈ Divisor.principal (K := K) (F := F) :=
  Iff.rfl

private theorem degree_eq_zero_of_mem_principal [HasPrincipalDivisors K F] {D : Divisor K F}
    (hD : D ∈ Divisor.principal (K := K) (F := F)) : Divisor.degree D = 0 := by
  obtain ⟨f, hf, hDf⟩ := hD
  obtain ⟨D', hD', hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  have : D = D' := Finsupp.ext fun v => by rw [hDf v, hD' v]
  rw [this, hdeg]

private theorem single_sub_single_mem [HasPrincipalDivisors K F] {n : ℕ} (P Q : Place K F)
    (h : ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F,
      (n : ℤ) ∣ v.ord f - (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F) v) :
    (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F) ∈ nMulModPrincipal K F n := by
  obtain ⟨f, hf, hcong⟩ := h
  obtain ⟨Df, hDf, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  set A : Divisor K F := Finsupp.single P 1 - Finsupp.single Q 1 with hA
  have hdvd : ∀ v, (n : ℤ) ∣ (A - Df) v := fun v => by
    rw [Finsupp.sub_apply, hDf v, ← dvd_neg, neg_sub]
    exact hcong v
  refine ⟨Finsupp.mapRange (fun k : ℤ => k / n) (by simp) (A - Df), ⟨f, hf, fun v => ?_⟩⟩
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  rw [Int.mul_ediv_cancel' (by simpa using hdvd v), hDf v]
  ring

private theorem sub_degree_smul_single_mem {n : ℕ} (hdeg1 : ∀ v : Place K F, v.deg = 1) (P₀ : Place K F)
    (hgen : ∀ v : Place K F,
      (Finsupp.single v 1 - Finsupp.single P₀ 1 : Divisor K F) ∈ nMulModPrincipal K F n)
    (D : Divisor K F) :
    D - (Divisor.degree D) • (Finsupp.single P₀ 1 : Divisor K F) ∈ nMulModPrincipal K F n := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add v k D _ _ ih =>
    have hv : (v.deg : ℤ) = 1 := by exact_mod_cast hdeg1 v
    have key : (Finsupp.single v k + D : Divisor K F)
          - (Divisor.degree (Finsupp.single v k + D)) • (Finsupp.single P₀ 1 : Divisor K F)
        = k • ((Finsupp.single v 1 - Finsupp.single P₀ 1 : Divisor K F))
          + (D - (Divisor.degree D) • (Finsupp.single P₀ 1 : Divisor K F)) := by
      rw [map_add, Divisor.degree_single, hv, mul_one, add_smul, smul_sub,
        ← Finsupp.smul_single_one v k]
      abel
    rw [key]
    exact add_mem (AddSubgroup.zsmul_mem _ (hgen v) k) ih

private theorem exists_nsmul_eq_mk [HasPrincipalDivisors K F] {n : ℕ} (hn : n ≠ 0)
    (D : Divisor.degZero (K := K) (F := F)) (hD : (D : Divisor K F) ∈ nMulModPrincipal K F n) :
    ∃ y : Pic0 K F, n • y = Pic0.mk D := by
  obtain ⟨E, hE⟩ := hD
  have hdegE : Divisor.degree E = 0 := by
    have h0 : Divisor.degree ((D : Divisor K F) - n • E) = 0 := degree_eq_zero_of_mem_principal hE
    rw [map_sub, (Divisor.mem_degZero).mp D.2, zero_sub, neg_eq_zero, map_nsmul, nsmul_eq_mul,
      mul_eq_zero] at h0
    exact h0.resolve_left (by exact_mod_cast hn)
  refine ⟨Pic0.mk ⟨E, (Divisor.mem_degZero).mpr hdegE⟩, ?_⟩
  show n • (QuotientAddGroup.mk _ : Pic0 K F) = QuotientAddGroup.mk _
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have : ((-(n • (⟨E, (Divisor.mem_degZero).mpr hdegE⟩ : Divisor.degZero (K := K) (F := F))) + D :
      Divisor.degZero (K := K) (F := F)) : Divisor K F) = (D : Divisor K F) - n • E := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul]
    abel
  rw [this]
  exact hE

variable {A : Type*} [AddCommGroup A]

private abbrev tors (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  (Submodule.torsionBy ℤ A (m : ℤ)).toAddSubgroup

private theorem mem_tors {m : ℕ} {x : A} : x ∈ tors A m ↔ (m : ℤ) • x = 0 :=
  Submodule.mem_torsionBy_iff _ _

private theorem mem_tors_iff_nsmul {m : ℕ} {x : A} : x ∈ tors A m ↔ m • x = 0 := by
  rw [mem_tors, natCast_zsmul]

private theorem natCard_tors_one : Nat.card (tors A 1) = 1 := by
  have h : tors A 1 = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    simpa [mem_tors_iff_nsmul] using hx
  rw [h]
  exact Nat.card_unique

private theorem nsmul_mem_tors_pow {p n : ℕ} {x : A} (hx : x ∈ tors A (p ^ (n + 1))) :
    p • x ∈ tors A (p ^ n) := by
  rw [mem_tors_iff_nsmul] at hx ⊢
  rw [← mul_nsmul', ← pow_succ, hx]

private def mulP (A : Type*) [AddCommGroup A] (p n : ℕ) : tors A (p ^ (n + 1)) →+ tors A (p ^ n) where
  toFun x := ⟨p • (x : A), nsmul_mem_tors_pow x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coe_mulP_apply (p n : ℕ) (x : tors A (p ^ (n + 1))) :
    ((mulP A p n x : tors A (p ^ n)) : A) = p • (x : A) := rfl

private theorem mulP_surjective {p n : ℕ} (hdiv : ∀ x : A, ∃ y : A, p • y = x) :
    Function.Surjective (mulP A p n) := by
  intro x
  obtain ⟨y, hy⟩ := hdiv (x : A)
  have hy' : y ∈ tors A (p ^ (n + 1)) := by
    rw [mem_tors_iff_nsmul, pow_succ, mul_nsmul', hy]
    exact (mem_tors_iff_nsmul).mp x.2
  exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩

private def kerMulPEquiv (p n : ℕ) : (mulP A p n).ker ≃ tors A p where
  toFun x := ⟨((x : tors A (p ^ (n + 1))) : A), by
    have hx := x.2
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff, coe_mulP_apply] at hx
    exact (mem_tors_iff_nsmul).mpr hx⟩
  invFun y := ⟨⟨(y : A), by
      have hy := (mem_tors_iff_nsmul).mp y.2
      rw [mem_tors_iff_nsmul, pow_succ, mul_nsmul', hy, nsmul_zero]⟩, by
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff, coe_mulP_apply]
    exact (mem_tors_iff_nsmul).mp y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

private theorem natCard_tors_pow_succ {p : ℕ} (n : ℕ) (hdiv : ∀ x : A, ∃ y : A, p • y = x) :
    Nat.card (tors A (p ^ (n + 1))) = Nat.card (tors A p) * Nat.card (tors A (p ^ n)) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mulP A p n).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (mulP A p n)
      (mulP_surjective hdiv)).toEquiv,
    Nat.card_congr (kerMulPEquiv (A := A) p n), mul_comm]

private theorem natCard_tors_pow_eq {p g : ℕ} (hcard : Nat.card (tors A p) = p ^ (2 * g))
    (hdiv : ∀ x : A, ∃ y : A, p • y = x) (n : ℕ) :
    Nat.card (tors A (p ^ n)) = p ^ (2 * g * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero, pow_zero]; exact natCard_tors_one
  | succ n ih =>
      rw [natCard_tors_pow_succ n hdiv, hcard, ih, ← pow_add]
      congr 1
      ring

/-- **Divisibility of `Pic⁰`.**  A class of a divisor is `n` times a class: the divisor differs from
`n • E` by a principal divisor, which `Place.exists_natCast_dvd_ord_sub_single_sub_single` supplies
for the generators `v - P₀` of the degree-zero divisors. -/
theorem exists_nsmul_eq (K F : Type*) [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (n : ℕ) (hn : n ≠ 0) (x : Pic0 K F) :
    ∃ y : Pic0 K F, n • y = x := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rcases isEmpty_or_nonempty (Place K F) with hE | ⟨⟨P₀⟩⟩
  ·
    refine ⟨0, ?_⟩
    have hD : D = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [hD, Pic0.mk_zero, nsmul_zero]
  · refine exists_nsmul_eq_mk hn D ?_
    have hgen : ∀ v : Place K F,
        (Finsupp.single v 1 - Finsupp.single P₀ 1 : Divisor K F) ∈ nMulModPrincipal K F n :=
      fun v => single_sub_single_mem v P₀
        (AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single K F hfg n hn v P₀)
    have h := sub_degree_smul_single_mem IsCurveOver.deg_eq_one_of_isAlgClosed P₀ hgen (D : Divisor K F)
    rwa [(Divisor.mem_degZero).mp D.2, zero_smul, sub_zero] at h

/-- **The torsion-order hub.**  `#Pic⁰[pⁿ] = p ^ (2 g n)`.  One prime power is the count at the
algebraically closed field; the induction divides by `p` using divisibility of `Pic⁰`, and the kernel
of multiplication by `p` on the `p ^ (n+1)`-torsion is the `p`-torsion. -/
theorem abelJacobiCard_genus (K F : Type*) [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    (p : ℕ) [Fact p.Prime] :
    AbelJacobiCard K F p (genus K F) := by
  intro n
  have hcard : Nat.card (tors (Pic0 K F) p) = p ^ (2 * genus K F) :=
    natCard_torsion_prime_eq_pow_genus K F hfg p
  have hdiv : ∀ x : Pic0 K F, ∃ y : Pic0 K F, p • y = x :=
    exists_nsmul_eq K F hfg p (Fact.out : p.Prime).ne_zero
  exact natCard_tors_pow_eq hcard hdiv n

end AlgebraicCurve.Pic0

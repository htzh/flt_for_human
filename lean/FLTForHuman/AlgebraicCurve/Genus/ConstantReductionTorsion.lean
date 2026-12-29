/-
# Constant reduction: transcendental residues and prime-to-`ℓ` torsion injectivity

For a constant reduction `R : ConstantReduction A F Fbar` of a function field `F` over `L`:

* a transcendental residue lifts to a transcendental element (`exists_transcendental_residue`);
* the residue field is finite over the residue of a lifted transcendental element, and its
  `finrank` is bounded by the `finrank` upstairs (`finiteDimensional_and_finrank_adjoin_residue_le`);
* at a good constant reduction (`R.IsGood`), there is a transcendental element whose residue
  adjoin has the same positive `finrank` as its lift (`exists_transcendental_residue_finrank_adjoin_eq_of_isGood`);
* consequently `Pic0.pic0Map` is injective on torsion of order prime to the residue characteristic:
  if `m` is nonzero in the residue field, `m • z = 0`, and `R.pic0Map z = 0`, then `z = 0`
  (`eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed`).

The injectivity theorem is the port's form of the pin row: it carries the extra hypotheses
`[CharZero L]` and `[Ring.KrullDimLE 1 A]` required by the ported Krull-dimension-one Kummer
engine; both hold for `L = AlgebraicClosure ℚ`.

FLT provenance, pinned `aa2d8b3`:
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_ConstantReduction_exists_transcendental_residue.lean>,
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_ConstantReduction_finiteDimensional_and_finrank_adjoin_residue_le.lean>,
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_ConstantReduction_exists_transcendental_residue_finrank_adjoin_eq_of_isGood.lean>,
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_ConstantReduction_eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed.lean>.

spec-pin: Theorems/Thm_AlgebraicCurve_ConstantReduction_exists_transcendental_residue.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_ConstantReduction_exists_transcendental_residue.lean
spec-pin: Theorems/Thm_AlgebraicCurve_ConstantReduction_finiteDimensional_and_finrank_adjoin_residue_le.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_ConstantReduction_finiteDimensional_and_finrank_adjoin_residue_le.lean
spec-pin: Theorems/Thm_AlgebraicCurve_ConstantReduction_exists_transcendental_residue_finrank_adjoin_eq_of_isGood.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_ConstantReduction_exists_transcendental_residue_finrank_adjoin_eq_of_isGood.lean
-/
module

public import FLTForHuman.AlgebraicCurve.ConstantReduction
public import FLTForHuman.AlgebraicCurve.RegularProlongation
public import FLTForHuman.AlgebraicCurve.Genus.ResiduePowerKrullDim
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.Genus.ConstantFieldExtensionConsequences
public import FLTForHuman.AlgebraicCurve.Genus.Index
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

open IsLocalRing

namespace AlgebraicCurve

namespace ConstantReduction

/-! ## The first two pin helper rows (`exists_transcendental_residue'`,
`finiteDimensional_and_finrank_adjoin_residue_le'`) and their public prelude. -/

section PinHelperBinders

variable {L : Type*} [Field L] {A : ValuationSubring L}
variable {F : Type*} [Field F] [Algebra L F]
variable {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]

/-- Residue-independent integers stay independent after forgetting the residue.  This is
`RegularProlongation.linearIndependent_coe` along `R.toRegularProlongation`. -/
theorem linearIndependent_of_linearIndependent_residue' (R : ConstantReduction A F Fbar)
    {ι : Type*} (v : ι → R.integers)
    (hv : LinearIndependent (ResidueField A) (fun i => R.residue (v i))) :
    LinearIndependent L (fun i => (v i : F)) :=
  RegularProlongation.linearIndependent_coe (R := R.toRegularProlongation) (E := v) hv

end PinHelperBinders

/-- A place of a function field is not the whole field, so some element lies outside its
valuation subring. -/
theorem exists_not_mem_place {K E : Type*} [Field K] [Field E] [Algebra K E] (Q : Place K E) :
    ∃ u : E, u ∉ Q.toValuationSubring := by
  by_contra h
  exact Q.ne_top' (eq_top_iff.mpr fun x _ => by_contra fun hx => h ⟨x, hx⟩)

/-- An element outside a place's valuation subring is transcendental. -/
theorem transcendental_of_not_mem_place {K E : Type*} [Field K] [Field E] [Algebra K E]
    (Q : Place K E) {u : E} (hu : u ∉ Q.toValuationSubring) : Transcendental K u := by
  intro halg
  apply hu
  have hint : IsIntegral Q.toValuationSubring u := (halg.isIntegral).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

section PinHelperBinders

variable {L : Type*} [Field L] {A : ValuationSubring L}
variable {F : Type*} [Field F] [Algebra L F]
variable {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]

/-- The pin's helper `exists_transcendental_residue'`: a transcendental residue lifts to a
transcendental element. -/
theorem exists_transcendental_residue' (R : ConstantReduction A F Fbar) [Nonempty (Place L F)] :
    ∃ g : R.integers, Transcendental (ResidueField A) (R.residue g) ∧
      Transcendental L (g : F) := by
  obtain ⟨P⟩ := ‹Nonempty (Place L F)›
  obtain ⟨u, hu⟩ := exists_not_mem_place (R.placeMap P)
  obtain ⟨g, hg⟩ := R.residue_surjective u
  have htr : Transcendental (ResidueField A) (R.residue g) := by
    rw [hg]; exact transcendental_of_not_mem_place _ hu
  refine ⟨g, htr, ?_⟩
  have h1 : LinearIndependent (ResidueField A)
      (fun j : ℕ => R.residue (g ^ j)) := by
    simpa only [map_pow] using
      (RegularProlongation.linearIndependent_pow_iff_transcendental _).mpr htr
  have h2 := linearIndependent_of_linearIndependent_residue' R (fun j : ℕ => g ^ j) h1
  exact (RegularProlongation.linearIndependent_pow_iff_transcendental _).mp
    (by simpa using h2)

/- The pin's helper `finiteDimensional_and_finrank_adjoin_residue_le'`: the residue field is
finite over the residue of a transcendental integer, with bounded `finrank`. -/
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem finiteDimensional_and_finrank_adjoin_residue_le' (R : ConstantReduction A F Fbar)
    (f : R.integers) (hf : Transcendental (ResidueField A) (R.residue f))
    [FiniteDimensional (IntermediateField.adjoin L ({(f : F)} : Set F)) F] :
    FiniteDimensional
        (IntermediateField.adjoin (ResidueField A) ({R.residue f} : Set Fbar)) Fbar ∧
      Module.finrank
          (IntermediateField.adjoin (ResidueField A) ({R.residue f} : Set Fbar)) Fbar ≤
        Module.finrank (IntermediateField.adjoin L ({(f : F)} : Set F)) F := by
  classical
  set k := ResidueField A
  set E := IntermediateField.adjoin L ({(f : F)} : Set F) with hE
  set Ebar := IntermediateField.adjoin k ({R.residue f} : Set Fbar) with hEbar
  set n := Module.finrank E F with hn

  have hgen : LinearIndependent k
      (fun j : ℕ => (IntermediateField.AdjoinSimple.gen k (R.residue f)) ^ j) := by
    apply LinearIndependent.of_comp (Ebar.val.toLinearMap)
    have : (Ebar.val.toLinearMap : Ebar → Fbar) ∘
        (fun j : ℕ => (IntermediateField.AdjoinSimple.gen k (R.residue f)) ^ j) =
        fun j : ℕ => (R.residue f) ^ j := by
      funext j
      simp
    rw [this]
    exact (RegularProlongation.linearIndependent_pow_iff_transcendental _).mpr hf

  have key : ∀ s : Finset Fbar,
      LinearIndependent Ebar (fun i : s => (i : Fbar)) → s.card ≤ n := by
    intro s hs
    have h1 : LinearIndependent k (fun p : ℕ × s => (R.residue f) ^ p.1 * (p.2 : Fbar)) := by
      have h := linearIndependent_smul hgen hs
      convert h using 1
      funext p
      simp [Algebra.smul_def]

    choose y hy using fun i : s => R.residue_surjective (i : Fbar)
    have h2 : LinearIndependent L (fun p : ℕ × s => ((f ^ p.1 * y p.2 : R.integers) : F)) := by
      apply linearIndependent_of_linearIndependent_residue' R (fun p : ℕ × s => f ^ p.1 * y p.2)
      convert h1 using 1
      funext p
      simp [hy]

    have h3 : LinearIndependent (Algebra.adjoin L ({(f : F)} : Set F)) (fun i => (y i : F)) := by
      rw [linearIndependent_iff']
      intro t g hsum
      have hg : ∀ i, ∃ p : Polynomial L, Polynomial.aeval (f : F) p = (g i : F) := fun i => by
        have h : (g i : F) ∈ (Polynomial.aeval (R := L) (f : F)).range := by
          rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (g i).2
        exact (AlgHom.mem_range _).1 h
      choose p hp using hg
      set N := t.sup (fun i => (p i).natDegree) + 1 with hN
      have hlt : ∀ i ∈ t, (p i).natDegree < N := fun i hi =>
        Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) hi)
      have hzero := linearIndependent_iff'.mp h2 (Finset.range N ×ˢ t)
        (fun q => (p q.2).coeff q.1) ?_
      · intro i hi
        have hpi : p i = 0 := by
          ext j
          by_cases hj : j < N
          · exact hzero (j, i) (Finset.mk_mem_product (Finset.mem_range.mpr hj) hi)
          · rw [Polynomial.coeff_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le (hlt i hi) (not_lt.mp hj))
        apply Subtype.ext
        rw [← hp i, hpi, map_zero]
        rfl
      · rw [Finset.sum_product_right, ← hsum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Subalgebra.smul_def, ← hp i, Polynomial.aeval_eq_sum_range' (hlt i hi),
          Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [smul_eq_mul]
        exact (smul_mul_assoc _ _ _).symm
    have h4 : LinearIndependent E (fun i => (y i : F)) :=
      (LinearIndependent.iff_fractionRing (Algebra.adjoin L ({(f : F)} : Set F)) E).mp h3
    simpa using h4.fintype_card_le_finrank
  have hrank : Module.rank Ebar Fbar ≤ n := rank_le key
  have hfin : Module.Finite Ebar Fbar :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))
  exact ⟨hfin, Module.finrank_le_of_rank_le hrank⟩

end PinHelperBinders

/-! ## The three helper headlines (statement-frozen). -/

theorem exists_transcendental_residue
    {L : Type*} [Field L] {A : ValuationSubring L} {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) [Nonempty (Place L F)] :
    ∃ f : R.integers, Transcendental (IsLocalRing.ResidueField A) (R.residue f) ∧
      Transcendental L (f : F) :=
  exists_transcendental_residue' R

theorem finiteDimensional_and_finrank_adjoin_residue_le
    {L : Type*} [Field L] {A : ValuationSubring L} {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar)
    (f : R.integers) (hf : Transcendental (IsLocalRing.ResidueField A) (R.residue f))
    [FiniteDimensional (IntermediateField.adjoin L ({(f : F)} : Set F)) F] :
    FiniteDimensional
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue f} : Set Fbar)) Fbar ∧
      Module.finrank
          (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue f} : Set Fbar)) Fbar ≤
        Module.finrank (IntermediateField.adjoin L ({(f : F)} : Set F)) F :=
  finiteDimensional_and_finrank_adjoin_residue_le' R f hf

/-! ## The `IsGood` transversal residue helper (pin's `DeuringLift` block) -/

namespace DeuringLift

set_option linter.style.haveILetI false in
private theorem ell_eq_of_lt_degree
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : 2 * (genusFF K F : ℤ) - 2 < Divisor.degree D) :
    (ell D : ℤ) = Divisor.degree D + 1 - genusFF K F := by
  haveI : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  haveI : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional hx inferInstance
  haveI : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  haveI : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  haveI : PerfectField K := IsAlgClosed.perfectField K
  obtain ⟨hRR, hC⟩ := riemannRoch_and_constantsAreBase (K := K) (F := F)
  have hWDA : WeilDualityAdelic K F :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists hRR
      (stichtenothGenusExists_of_isCurveOver (K := K) (F := F) hC)
  have hg : genus K F = genusFF K F := genus_eq_genusFF hRR hWDA hC
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  have h0 := hRR hω 0
  have hK := hRR hω (canonicalDivisorOf hω)
  rw [sub_zero, ell_zero_eq_one_of_constantsAreBase hC, map_zero] at h0
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hC] at hK
  have hdegW : (Divisor.degree (canonicalDivisorOf hω) : ℤ) = 2 * (genus K F : ℤ) - 2 := by
    push_cast at h0 hK
    linarith
  have hdegWff : (Divisor.degree (canonicalDivisorOf hω) : ℤ) =
      2 * (genusFF K F : ℤ) - 2 := by
    rw [hdegW, hg]
  have hD' := hRR hω D
  have hneg : Divisor.degree (canonicalDivisorOf hω - D) < 0 := by
    rw [map_sub, hdegWff]
    linarith
  rw [ell_eq_zero_of_degree_neg hneg] at hD'
  push_cast at hD'
  rw [hg] at hD'
  linarith

set_option linter.style.haveILetI false in
private theorem ell_single_eq
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (P : Place K F) (n : ℕ) (hn : 2 * (genusFF K F : ℤ) - 2 < n) :
    (ell (Finsupp.single P (n : ℤ) : Divisor K F) : ℤ) = n + 1 - genusFF K F := by
  haveI : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hdeg : Divisor.degree (Finsupp.single P (n : ℤ) : Divisor K F) = n := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed P]
    simp
  rw [ell_eq_of_lt_degree x hx _ (by rw [hdeg]; exact hn), hdeg]

private theorem nonempty_place
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    Nonempty (Place K F) :=
  RegularProlongation.ResidueIntegralClosure.nonempty_place_of_transcendental (x := x) hx

private theorem infinite_place_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    Infinite (Place K F) := by
  have hC : ConstantsAreBase K F := constantsAreBase_of_isAlgClosed_of_transcendental x hx
  have hzero : ∀ a : K, ∃ v : Place K F, 1 ≤ v.ord (x - algebraMap K F a) := by
    intro a
    by_contra hno
    simp only [not_exists, not_le] at hno
    have hmem : (x - algebraMap K F a)⁻¹ ∈ LSpace (0 : Divisor K F) := by
      rw [mem_lSpace_iff_ord]
      right
      intro v
      rw [Place.ord_inv]
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero]
      have := hno v
      omega
    rw [hC] at hmem
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hmem
    rw [Algebra.linearMap_apply] at hc
    apply hx
    have hxeq : x = algebraMap K F (c⁻¹ + a) := by
      rw [map_add, map_inv₀, hc, inv_inv, sub_add_cancel]
    rw [hxeq]
    exact isAlgebraic_algebraMap _
  choose v hv using hzero
  refine Infinite.of_injective v ?_
  intro a b hab
  by_contra hne
  have h1 := hv a
  have h2 := hv b
  rw [hab] at h1
  have hdiff : (x - algebraMap K F a) - (x - algebraMap K F b) = algebraMap K F (b - a) := by
    rw [map_sub]
    ring
  have ha' : (v b).adicValuation (x - algebraMap K F a) ≤ WithZero.exp (-1) :=
    (v b).adicValuation_le_exp_iff.mpr (Or.inr (by omega))
  have hb' : (v b).adicValuation (x - algebraMap K F b) ≤ WithZero.exp (-1) :=
    (v b).adicValuation_le_exp_iff.mpr (Or.inr (by omega))
  have hsub := (Valuation.map_sub (v b).adicValuation (x - algebraMap K F a)
    (x - algebraMap K F b)).trans (max_le ha' hb')
  rw [hdiff] at hsub
  rcases (v b).adicValuation_le_exp_iff.mp hsub with h0 | h0
  · exact hne (sub_eq_zero.mp
      ((map_eq_zero_iff (algebraMap K F) (algebraMap K F).injective).mp h0)).symm
  · rw [Place.ord_algebraMap (v b) (b - a)] at h0
    omega

set_option linter.style.haveILetI false in
private theorem exists_transcendental_residue_finiteDimensional
    {L : Type*} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar)
    (x : F) (hx : Transcendental L x)
    [FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F] :
    ∃ y : Fbar, Transcendental (IsLocalRing.ResidueField A) y ∧
      FiniteDimensional
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({y} : Set Fbar)) Fbar := by
  haveI : Nonempty (Place L F) := nonempty_place x hx
  obtain ⟨f, hfres, hfL⟩ := exists_transcendental_residue R
  haveI : FiniteDimensional (IntermediateField.adjoin L ({(f : F)} : Set F)) F :=
    finiteDimensional_adjoin_of_transcendental x hfL
  exact ⟨R.residue f, hfres, (finiteDimensional_and_finrank_adjoin_residue_le R f hfres).1⟩

private theorem transcendental_of_transcendental_residue
    {L : Type*} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (x : R.integers)
    (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x)) :
    Transcendental L (x : F) := by
  intro halg
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp ((minpoly.degree_eq_one_iff).mp
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible halg.isIntegral)))
  have hcA : c ∈ A := by
    rw [← R.algebraMap_mem_iff, hc]
    exact x.2
  have hxeq : x = ⟨algebraMap L F ((⟨c, hcA⟩ : A) : L), (R.algebraMap_mem_iff _).mpr hcA⟩ :=
    Subtype.ext hc.symm
  have h3 : R.residue x =
      algebraMap (IsLocalRing.ResidueField A) Fbar (IsLocalRing.residue A ⟨c, hcA⟩) := by
    rw [hxeq]
    exact R.residue_algebraMap ⟨c, hcA⟩
  apply hx
  rw [h3]
  exact isAlgebraic_algebraMap _

set_option linter.style.haveILetI false in
private theorem finrank_adjoin_le_of_mem_lSpace_single
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (P : Place K F) (n : ℕ) {y : F}
    (hy : y ∈ LSpace (Finsupp.single P (n : ℤ) : Divisor K F)) (hyt : Transcendental K y) :
    Module.finrank (IntermediateField.adjoin K ({y} : Set F)) F ≤ n := by
  haveI : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  haveI : FiniteDimensional (IntermediateField.adjoin K ({y} : Set F)) F :=
    finiteDimensional_adjoin_of_transcendental x hyt
  have hy0 : y ≠ 0 := fun h => hyt (h ▸ isAlgebraic_zero)
  have hord : ∀ v : Place K F, -(Finsupp.single P (n : ℤ) : Divisor K F) v ≤ v.ord y :=
    (mem_lSpace_iff_ord.mp hy).resolve_left hy0
  have hD : ∀ v : Place K F,
      (Finsupp.single P (max 0 (-P.ord y)) : Divisor K F) v = max 0 (-v.ord y) := by
    intro v
    by_cases hv : v = P
    · rw [hv, Finsupp.single_eq_same]
    · have h1 := hord v
      rw [Finsupp.single_eq_of_ne hv, neg_zero] at h1
      rw [Finsupp.single_eq_of_ne hv]
      omega
  have hdeg := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental y hyt _ hD
  rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed P] at hdeg
  have hP := hord P
  rw [Finsupp.single_eq_same] at hP
  push_cast at hdeg
  omega

set_option linter.style.haveILetI false in
private theorem finrank_adjoin_eq_of_mem_of_notMem
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (P : Place K F) (n : ℕ) (hn : 1 ≤ n) {y : F}
    (hy : y ∈ LSpace (Finsupp.single P (n : ℤ) : Divisor K F))
    (hy' : y ∉ LSpace (Finsupp.single P ((n : ℤ) - 1) : Divisor K F)) :
    Transcendental K y ∧ Module.finrank (IntermediateField.adjoin K ({y} : Set F)) F = n := by
  haveI : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy' (Submodule.zero_mem _)
  have hord : ∀ v : Place K F, -(Finsupp.single P (n : ℤ) : Divisor K F) v ≤ v.ord y :=
    (mem_lSpace_iff_ord.mp hy).resolve_left hy0
  have hoff : ∀ v : Place K F, v ≠ P → 0 ≤ v.ord y := by
    intro v hv
    have h := hord v
    rwa [Finsupp.single_eq_of_ne hv, neg_zero] at h
  have hatP := hord P
  rw [Finsupp.single_eq_same] at hatP
  have hP : P.ord y = -n := by
    by_contra hne
    apply hy'
    rw [mem_lSpace_iff_ord]
    right
    intro v
    by_cases hv : v = P
    · rw [hv, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hv, neg_zero]
      exact hoff v hv
  have hyt : Transcendental K y := P.transcendental_of_ord_ne_zero (by rw [hP]; omega)
  refine ⟨hyt, ?_⟩
  haveI : FiniteDimensional (IntermediateField.adjoin K ({y} : Set F)) F :=
    finiteDimensional_adjoin_of_transcendental x hyt
  have hD : ∀ v : Place K F, (Finsupp.single P (n : ℤ) : Divisor K F) v = max 0 (-v.ord y) := by
    intro v
    by_cases hv : v = P
    · rw [hv, Finsupp.single_eq_same, hP]
      omega
    · rw [Finsupp.single_eq_of_ne hv]
      have := hoff v hv
      omega
  have hdeg := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental y hyt _ hD
  rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed P] at hdeg
  push_cast at hdeg
  omega

private theorem residue_mem_lSpace_mapDomain
    {L : Type*} [Field L] {A : ValuationSubring L}
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) [HasPrincipalDivisors L F]
    {D : Divisor L F} (f : R.integers) (hf : (f : F) ∈ LSpace D) :
    R.residue f ∈ LSpace (Finsupp.mapDomain R.placeMap D) := by
  by_cases hres : R.residue f = 0
  · rw [hres]
    exact Submodule.zero_mem _
  have hf0 : (f : F) ≠ 0 := by
    intro h
    apply hres
    rw [show f = 0 from Subtype.ext h, map_zero]
  obtain ⟨Df, hDf, -⟩ := HasPrincipalDivisors.exists_divisor (K := L) (f : F) hf0
  have hord := (mem_lSpace_iff_ord.mp hf).resolve_left hf0
  have hnn : ∀ v : Place L F, 0 ≤ (D + Df) v := by
    intro v
    rw [Finsupp.add_apply, hDf v]
    linarith [hord v]
  have hmap : ∀ Q : Place (IsLocalRing.ResidueField A) Fbar,
      0 ≤ Finsupp.mapDomain R.placeMap (D + Df) Q := by
    intro Q
    classical
    simp only [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · exact hnn v
    · exact le_rfl
  rw [mem_lSpace_iff_ord]
  right
  intro Q
  have h1 := R.mapDomain_placeMap f hres Df hDf Q
  have h2 := hmap Q
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, h1] at h2
  linarith

private theorem one_le_ord_of_mem_maximalIdeal
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {g : v.toValuationSubring}
    (hg : g ∈ maximalIdeal v.toValuationSubring) (hg0 : (g : F) ≠ 0) : 1 ≤ v.ord (g : F) := by
  have hnotunit : ¬ IsUnit g := by
    rw [IsLocalRing.mem_maximalIdeal] at hg
    exact mem_nonunits_iff.mp hg
  have hne : v.adicValuation (g : F) ≠ 1 := fun h =>
    hnotunit ((v.adicValuation_coe_eq_one_iff g).mp h)
  have hle := v.adicValuation_le_one_of_mem g.2
  have hnn : 0 ≤ v.ord (g : F) := (v.adicValuation_le_one_iff.mp hle).resolve_left hg0
  have hne0 : v.ord (g : F) ≠ 0 := by
    intro h0
    apply hne
    rw [v.adicValuation_eq_exp_neg_ord hg0, h0, neg_zero, WithZero.exp_zero]
  omega

private theorem exists_sub_smul_mem_lSpace_sub_single
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    {D : Divisor K F} {Q : Place K F} (hQ : D Q = 0) {u : F} (hu : u ∈ LSpace D)
    (huQ : Q.ord u = 0) (hu0 : u ≠ 0) {f : F} (hf : f ∈ LSpace D) :
    ∃ c : K, f - c • u ∈ LSpace (D - Finsupp.single Q 1) := by
  classical
  have hdeg : Q.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed Q
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [hf0, zero_smul, sub_zero]; exact Submodule.zero_mem _⟩
  have hfQ : 0 ≤ Q.ord f := by
    have := (mem_lSpace_iff_ord.mp hf).resolve_left hf0 Q
    rwa [hQ, neg_zero] at this
  have hfmem : f ∈ Q.toValuationSubring := Place.mem_of_ord_nonneg Q hf0 hfQ
  have humem : u ∈ Q.toValuationSubring := Place.mem_of_ord_nonneg Q hu0 huQ.ge
  obtain ⟨cf, hcf⟩ := Place.exists_sub_algebraMap_mem_maximalIdeal (w := Q) ⟨f, hfmem⟩
  obtain ⟨cu, hcu⟩ := Place.exists_sub_algebraMap_mem_maximalIdeal (w := Q) ⟨u, humem⟩
  have hcu0 : cu ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hcu
    have h1 := one_le_ord_of_mem_maximalIdeal Q hcu hu0
    change 1 ≤ Q.ord u at h1
    omega
  refine ⟨cf / cu, ?_⟩

  set g : Q.toValuationSubring :=
    (⟨f, hfmem⟩ - algebraMap K Q.toValuationSubring cf) -
      algebraMap K Q.toValuationSubring (cf / cu) * (⟨u, humem⟩ - algebraMap K Q.toValuationSubring cu)
    with hg_def
  have hgmem : g ∈ maximalIdeal Q.toValuationSubring :=
    Ideal.sub_mem _ hcf (Ideal.mul_mem_left _ _ hcu)
  have hgF : (g : F) = f - (cf / cu) • u := by
    rw [hg_def]
    push_cast
    simp only [Place.coe_algebraMap, Algebra.smul_def]
    rw [mul_sub, ← map_mul, div_mul_cancel₀ cf hcu0]
    ring
  have hsubmem : f - (cf / cu) • u ∈ LSpace D :=
    Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hu)
  rw [mem_lSpace_iff_ord]
  by_cases h0 : f - (cf / cu) • u = 0
  · exact Or.inl h0
  right
  intro v
  by_cases hv : v = Q
  · have h1 : 1 ≤ Q.ord (g : F) := one_le_ord_of_mem_maximalIdeal Q hgmem (by rw [hgF]; exact h0)
    rw [hgF] at h1
    rw [hv, Finsupp.sub_apply, Finsupp.single_eq_same, hQ]
    omega
  · have h1 := (mem_lSpace_iff_ord.mp hsubmem).resolve_left h0 v
    rw [Finsupp.sub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hv), sub_zero]
    exact h1

set_option linter.style.haveILetI false in
private theorem ell_eq_ell_sub_single_add_one
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    (D : Divisor K F) [FiniteDimensional K (LSpace D)] {Q : Place K F} (hQ : D Q = 0) {u : F}
    (hu : u ∈ LSpace D) (huQ : Q.ord u = 0) (hu0 : u ≠ 0) :
    ell D = ell (D - Finsupp.single Q 1) + 1 := by
  have hle : D - Finsupp.single Q 1 ≤ D := sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
  have hle' : LSpace (D - Finsupp.single Q 1) ≤ LSpace D := lSpace_mono hle
  haveI : FiniteDimensional K (LSpace (D - Finsupp.single Q 1)) :=
    Submodule.finiteDimensional_of_le hle'
  have hu' : u ∉ LSpace (D - Finsupp.single Q 1) := by
    intro h
    have := (mem_lSpace_iff_ord.mp h).resolve_left hu0 Q
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, hQ, huQ] at this
    omega
  have hlt : LSpace (D - Finsupp.single Q 1) < LSpace D :=
    SetLike.lt_iff_le_and_exists.mpr ⟨hle', u, hu, hu'⟩
  have h1 : ell (D - Finsupp.single Q 1) < ell D := Submodule.finrank_lt_finrank_of_lt hlt
  have hsup : LSpace D ≤ (K ∙ u) ⊔ LSpace (D - Finsupp.single Q 1) := by
    intro f hf
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_lSpace_sub_single hQ hu huQ hu0 hf
    have hf' : f = c • u + (f - c • u) := by abel
    rw [hf']
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)) hc
  have h2 : ell D ≤ ell (D - Finsupp.single Q 1) + 1 := by
    calc ell D ≤ Module.finrank K ↥((K ∙ u) ⊔ LSpace (D - Finsupp.single Q 1)) :=
          Submodule.finrank_mono hsup
      _ ≤ Module.finrank K ↥(K ∙ u) + ell (D - Finsupp.single Q 1) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ = ell (D - Finsupp.single Q 1) + 1 := by rw [finrank_span_singleton hu0, add_comm]
  omega

private theorem placeMap_surjective_of_hasPrincipalDivisors
    {L : Type*} [Field L] {A : ValuationSubring L}
    {F : Type*} [Field F] [Algebra L F] [HasPrincipalDivisors L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) : Function.Surjective R.placeMap := by
  intro w
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  have hπ0 : (π : Fbar) ≠ 0 := by
    simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  obtain ⟨u, hu⟩ := R.residue_surjective (π : Fbar)
  have hres : R.residue u ≠ 0 := by rw [hu]; exact hπ0
  have hu0 : (u : F) ≠ 0 := by
    intro h
    apply hres
    rw [show u = 0 from Subtype.ext h, map_zero]
  obtain ⟨E, hE, -⟩ := HasPrincipalDivisors.exists_divisor (K := L) (u : F) hu0
  have hmap := R.mapDomain_placeMap u hres E hE w
  by_contra hw
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa [Set.mem_range] using hw), hu,
    w.ord_coe_irreducible hπ] at hmap
  exact zero_ne_one hmap

set_option linter.style.haveILetI false in
private theorem exists_fin_of_ell_aux
    {L : Type*} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
    {F : Type*} [Field F] [Algebra L F] [IsCurveOver L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    [Infinite (Place (IsLocalRing.ResidueField A) Fbar)]
    (R : ConstantReduction A F Fbar) (m : ℕ) :
    ∀ D : Divisor L F, FiniteDimensional L (LSpace D) → ell D = m →
      ∃ s : Fin m → R.integers, (∀ i, (s i : F) ∈ LSpace D) ∧
        LinearIndependent (IsLocalRing.ResidueField A) (fun i => R.residue (s i)) := by
  classical
  induction m with
  | zero =>
    intro D _ _
    exact ⟨fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    intro D hFD hD

    have hne : LSpace D ≠ ⊥ := by
      intro hbot
      have h0 : ell D = 0 := by
        unfold ell
        rw [hbot, finrank_bot]
      omega
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c, hc, hres⟩ := R.exists_smul_mem f hf0
    set u : R.integers := ⟨c • f, hc⟩ with hu_def
    have huD : (u : F) ∈ LSpace D := (LSpace D).smul_mem c hf
    have hu0 : (u : F) ≠ 0 := by
      intro h
      apply hres
      rw [show u = 0 from Subtype.ext h, map_zero]

    obtain ⟨E, hE, -⟩ := HasPrincipalDivisors.exists_divisor (K := L) (u : F) hu0
    have hmap := R.mapDomain_placeMap u hres E hE

    obtain ⟨w, hw⟩ :=
      Infinite.exists_notMem_finset (E.support.image R.placeMap ∪ D.support.image R.placeMap)
    obtain ⟨Q, rfl⟩ := placeMap_surjective_of_hasPrincipalDivisors R w
    rw [Finset.mem_union, not_or] at hw
    have hQE : Q ∉ E.support := fun h => hw.1 (Finset.mem_image_of_mem _ h)
    have hQD : Q ∉ D.support := fun h => hw.2 (Finset.mem_image_of_mem _ h)
    have hDQ : D Q = 0 := Finsupp.notMem_support_iff.mp hQD
    have huQ : Q.ord (u : F) = 0 := by
      rw [← hE Q]
      exact Finsupp.notMem_support_iff.mp hQE
    have hres_ord : (R.placeMap Q).ord (R.residue u) = 0 := by
      rw [← hmap]
      exact Finsupp.notMem_support_iff.mp fun h => hw.1 (Finsupp.mapDomain_support h)
    have hrD : Finsupp.mapDomain R.placeMap D (R.placeMap Q) = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hw.2 (Finsupp.mapDomain_support h)

    have hell : ell (D - Finsupp.single Q 1) = m := by
      have := ell_eq_ell_sub_single_add_one D hDQ huD huQ hu0
      omega
    have hle : D - Finsupp.single Q 1 ≤ D := sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
    haveI : FiniteDimensional L (LSpace (D - Finsupp.single Q 1)) :=
      Submodule.finiteDimensional_of_le (lSpace_mono hle)
    obtain ⟨s, hs1, hs2⟩ := ih (D - Finsupp.single Q 1) inferInstance hell
    refine ⟨Fin.cons u s, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using huD
      · intro j
        simpa using lSpace_mono hle (hs1 j)
    · have hcomp : (fun i => R.residue ((Fin.cons u s : Fin (m + 1) → R.integers) i)) =
          Fin.cons (R.residue u) (fun j => R.residue (s j)) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [hcomp, linearIndependent_finCons]
      refine ⟨hs2, fun hmem => ?_⟩
      have hspan : Submodule.span (IsLocalRing.ResidueField A) (Set.range fun j => R.residue (s j)) ≤
          LSpace (Finsupp.mapDomain R.placeMap (D - Finsupp.single Q 1)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact residue_mem_lSpace_mapDomain R (s j) (hs1 j)
      have h2 := hspan hmem
      rcases (mem_lSpace_iff_ord.mp h2) with h2 | h2
      · exact hres h2
      · have h3 := h2 (R.placeMap Q)
        rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.sub_apply, hrD,
          Finsupp.single_eq_same, hres_ord] at h3
        omega

private theorem exists_fin_of_ell
    {L : Type*} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
    {F : Type*} [Field F] [Algebra L F] [IsCurveOver L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    [Infinite (Place (IsLocalRing.ResidueField A) Fbar)]
    (R : ConstantReduction A F Fbar) (D : Divisor L F) [FiniteDimensional L (LSpace D)] :
    ∃ s : Fin (ell D) → R.integers, (∀ i, (s i : F) ∈ LSpace D) ∧
      LinearIndependent (IsLocalRing.ResidueField A) (fun i => R.residue (s i)) :=
  exists_fin_of_ell_aux R (ell D) D inferInstance rfl

set_option linter.style.haveILetI false in
private theorem exists_of_forall_divisor
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    (F : Type*) [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (Fbar : Type*) [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (hR : R.IsGood)
    (hcontent : ∀ [IsCurveOver L F] [Infinite (Place (IsLocalRing.ResidueField A) Fbar)]
      (D : Divisor L F) [FiniteDimensional L (LSpace D)],
      ∃ s : Fin (ell D) → R.integers, (∀ i, (s i : F) ∈ LSpace D) ∧
        LinearIndependent (IsLocalRing.ResidueField A) (fun i => R.residue (s i))) :
    ∃ x : R.integers, Transcendental (IsLocalRing.ResidueField A) (R.residue x) ∧
      0 < Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar ∧
      Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
        Module.finrank
          (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar := by
  obtain ⟨x₀, hx₀, hx₀fd⟩ := hF
  haveI := hx₀fd
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  obtain ⟨y₀, hy₀, hy₀fd⟩ := exists_transcendental_residue_finiteDimensional R x₀ hx₀
  haveI := hy₀fd
  haveI : IsCurveOver L F := isCurveOver_of_isAlgClosed_of_transcendental x₀ hx₀
  haveI : Infinite (Place (IsLocalRing.ResidueField A) Fbar) :=
    infinite_place_of_transcendental y₀ hy₀
  obtain ⟨P⟩ := nonempty_place x₀ hx₀
  have hgbar : genusFF (IsLocalRing.ResidueField A) Fbar = genusFF L F := hR
  set g : ℕ := genusFF L F with hg
  set n : ℕ := 2 * g + 1 with hn
  set Pb : Place (IsLocalRing.ResidueField A) Fbar := R.placeMap P with hPb
  have hellD : (ell (Finsupp.single P (n : ℤ) : Divisor L F) : ℤ) = n + 1 - g :=
    ell_single_eq x₀ hx₀ P n (by omega)
  have hellDb' :
      (ell (Finsupp.single Pb ((n : ℤ) - 1) : Divisor (IsLocalRing.ResidueField A) Fbar) : ℤ)
        = n - g := by
    have h := ell_single_eq y₀ hy₀ Pb (2 * g) (by rw [hgbar]; omega)
    rw [hgbar] at h
    have hcast : ((n : ℤ) - 1) = ((2 * g : ℕ) : ℤ) := by omega
    rw [hcast, h]
    omega
  have hposD : 0 < ell (Finsupp.single P (n : ℤ) : Divisor L F) := by omega
  haveI : FiniteDimensional L (LSpace (Finsupp.single P (n : ℤ) : Divisor L F)) :=
    Module.finite_of_finrank_pos hposD
  obtain ⟨s, hsD, hsli⟩ := hcontent (Finsupp.single P (n : ℤ))
  have hsDb : ∀ i, R.residue (s i) ∈
      LSpace (Finsupp.single Pb (n : ℤ) : Divisor (IsLocalRing.ResidueField A) Fbar) := by
    intro i
    have h := residue_mem_lSpace_mapDomain R (s i) (hsD i)
    rwa [Finsupp.mapDomain_single] at h
  have hex : ∃ i, R.residue (s i) ∉
      LSpace (Finsupp.single Pb ((n : ℤ) - 1) : Divisor (IsLocalRing.ResidueField A) Fbar) := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hposDb :
        0 < ell (Finsupp.single Pb ((n : ℤ) - 1) : Divisor (IsLocalRing.ResidueField A) Fbar) := by
      omega
    haveI : FiniteDimensional (IsLocalRing.ResidueField A)
        (LSpace (Finsupp.single Pb ((n : ℤ) - 1) : Divisor (IsLocalRing.ResidueField A) Fbar)) :=
      Module.finite_of_finrank_pos hposDb
    have hli' : LinearIndependent (IsLocalRing.ResidueField A) (fun i => (⟨R.residue (s i), hall i⟩ :
        LSpace (Finsupp.single Pb ((n : ℤ) - 1) : Divisor (IsLocalRing.ResidueField A) Fbar))) :=
      LinearIndependent.of_comp (LSpace _).subtype hsli
    have hcard : Fintype.card (Fin (ell (Finsupp.single P (n : ℤ) : Divisor L F))) ≤
        ell (Finsupp.single Pb ((n : ℤ) - 1) : Divisor (IsLocalRing.ResidueField A) Fbar) :=
      hli'.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨htr, hfb⟩ := finrank_adjoin_eq_of_mem_of_notMem y₀ hy₀ Pb n (by omega) (hsDb i) hi
  have htrL : Transcendental L (s i : F) := transcendental_of_transcendental_residue R (s i) htr
  haveI : FiniteDimensional (IntermediateField.adjoin L ({(s i : F)} : Set F)) F :=
    finiteDimensional_adjoin_of_transcendental x₀ htrL
  have hle : Module.finrank (IntermediateField.adjoin L ({(s i : F)} : Set F)) F ≤ n :=
    finrank_adjoin_le_of_mem_lSpace_single x₀ hx₀ P n (hsD i) htrL
  have hge := (finiteDimensional_and_finrank_adjoin_residue_le R (s i) htr).2
  rw [hfb] at hge
  refine ⟨s i, htr, ?_, ?_⟩
  · rw [hfb]
    omega
  · rw [hfb]
    omega

end DeuringLift

theorem exists_transcendental_residue_finrank_adjoin_eq_of_isGood
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    (F : Type*) [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (Fbar : Type*) [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (hR : R.IsGood) :
    ∃ x : R.integers, Transcendental (IsLocalRing.ResidueField A) (R.residue x) ∧
      0 < Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar ∧
      Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
        Module.finrank
          (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar :=
  DeuringLift.exists_of_forall_divisor A F hF Fbar R hR fun D => DeuringLift.exists_fin_of_ell R D

/-! ## Prime-to-`ℓ` torsion injectivity (pin's `TorsionInjectsUnderGoodReduction` block) -/

namespace TorsionInjectsUnderGoodReduction

open IsLocalRing

section Classes

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F]

private theorem mk_nsmul (n : ℕ) (D : Divisor.degZero (K := K) (F := F)) :
    Pic0.mk (n • D) = n • Pic0.mk D := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, Pic0.mk_add, ih]

private theorem mk_eq_zero_iff (D : Divisor.degZero (K := K) (F := F)) :
    Pic0.mk D = 0 ↔ (D : Divisor K F) ∈ Divisor.principal (K := K) (F := F) :=
  (QuotientAddGroup.eq_zero_iff D).trans AddSubgroup.mem_addSubgroupOf

private theorem nsmul_apply (n : ℕ) (D : Divisor K F) (v : Place K F) :
    (n • D) v = (n : ℤ) * D v := by
  rw [Finsupp.smul_apply, nsmul_eq_mul]

end Classes

set_option linter.style.haveILetI false in
private theorem eq_zero_of_prime
    {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (A : ValuationSubring L) [Ring.KrullDimLE 1 A]
    (F : Type*) [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (Fbar : Type*) [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (hR : R.IsGood)
    {q : ℕ} [hq : Fact q.Prime] (hqk : (q : IsLocalRing.ResidueField A) ≠ 0)
    (xr : R.integers) (hxr : Transcendental (IsLocalRing.ResidueField A) (R.residue xr))
    [FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField A)
      ({R.residue xr} : Set Fbar)) Fbar]
    (z : Pic0 L F) (hz : q • z = 0) (h0 : R.pic0Map z = 0) : z = 0 := by
  classical
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  have hqpos : 0 < q := hq.out.pos
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective z

  have hqD : ((q • D : Divisor.degZero (K := L) (F := F)) : Divisor L F) ∈
      Divisor.principal (K := L) (F := F) := by
    rw [← mk_eq_zero_iff, mk_nsmul]; exact hz
  rw [AddSubmonoidClass.coe_nsmul] at hqD
  obtain ⟨u, hu0, huD⟩ := hqD

  have hD0 : Finsupp.mapDomain R.placeMap (D : Divisor L F) ∈
      Divisor.principal (K := IsLocalRing.ResidueField A) (F := Fbar) := by
    have h := h0
    rw [R.pic0Map_mk, mk_eq_zero_iff, R.coe_degZeroMap] at h
    exact h
  obtain ⟨wbar, hwbar0, hwD⟩ := hD0

  obtain ⟨c, hcu, hres⟩ := R.exists_smul_mem u hu0
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hres
    have : (⟨(0 : L) • u, hcu⟩ : R.integers) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  set u₁ : R.integers := ⟨c • u, hcu⟩ with hu₁
  have hu₁D : ∀ P : Place L F, (q : ℤ) * (D : Divisor L F) P = P.ord (u₁ : F) := fun P => by
    rw [← nsmul_apply, huD P]
    exact (ConstantReduction.ord_smul P hc0 u).symm
  have hdvd : ∀ P : Place L F, (q : ℤ) ∣ P.ord (u₁ : F) := fun P =>
    ⟨(D : Divisor L F) P, (hu₁D P).symm⟩

  have hred : ∀ Q : Place (IsLocalRing.ResidueField A) Fbar,
      Q.ord (R.residue u₁) = (q : ℤ) * Q.ord wbar := fun Q => by
    have h := R.mapDomain_placeMap u₁ hres (q • (D : Divisor L F))
      (fun P => by rw [nsmul_apply, hu₁D P]) Q
    rw [Finsupp.mapDomain_smul, nsmul_apply, hwD Q] at h
    exact h.symm
  have hres0 : R.residue u₁ ≠ 0 := hres
  set r : Fbar := R.residue u₁ * (wbar ^ q)⁻¹ with hr
  have hr0 : r ≠ 0 := mul_ne_zero hres0 (inv_ne_zero (pow_ne_zero _ hwbar0))
  have hrord : ∀ Q : Place (IsLocalRing.ResidueField A) Fbar, Q.ord r = 0 := fun Q => by
    rw [hr, Q.ord_mul hres0 (inv_ne_zero (pow_ne_zero _ hwbar0)), Q.ord_inv,
      Place.ord_pow, hred Q]
    ring
  obtain ⟨a, ha⟩ := Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed
    (R.residue xr) hxr hrord
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hqpos
  set w : Fbar := algebraMap (IsLocalRing.ResidueField A) Fbar b * wbar with hw
  have hwq : w ^ q = R.residue u₁ := by
    rw [hw, mul_pow, ← map_pow, hb, ha, hr, inv_mul_cancel_right₀ (pow_ne_zero _ hwbar0)]
  have hw0 : w ≠ 0 := by
    intro h
    apply hres0
    rw [← hwq, h, zero_pow hq.out.ne_zero]

  obtain ⟨x, hx, hxpos, hxdeg⟩ :=
    exists_transcendental_residue_finrank_adjoin_eq_of_isGood A F hF Fbar R hR
  obtain ⟨h, hh⟩ : ∃ h : F, h ^ q = (u₁ : F) :=
    RegularProlongation.exists_pow_eq_of_residue_eq_pow_of_finrank_eq_of_krullDimLE_one
      A hF R.toRegularProlongation ((R.isGood_iff).mp hR) ⟨x, hx, hxpos, hxdeg⟩
      hqk u₁ hdvd w hw0 hwq

  have hh0 : h ≠ 0 := by
    rintro rfl
    apply hres0
    have : (u₁ : F) = 0 := by rw [← hh, zero_pow hq.out.ne_zero]
    have h' : u₁ = 0 := Subtype.ext this
    rw [h', map_zero]
  rw [mk_eq_zero_iff]
  refine ⟨h, hh0, fun P => ?_⟩
  have h1 := hu₁D P
  rw [← hh, Place.ord_pow] at h1
  exact mul_left_cancel₀ hqZ h1

set_option linter.style.haveILetI false in
private theorem eq_zero_of_nsmul_eq_zero
    {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (A : ValuationSubring L) [Ring.KrullDimLE 1 A]
    (F : Type*) [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (Fbar : Type*) [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (hR : R.IsGood)
    (xr : R.integers) (hxr : Transcendental (IsLocalRing.ResidueField A) (R.residue xr))
    [FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField A)
      ({R.residue xr} : Set Fbar)) Fbar] :
    ∀ (n : ℕ), (n : IsLocalRing.ResidueField A) ≠ 0 → ∀ z : Pic0 L F,
      n • z = 0 → R.pic0Map z = 0 → z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn z hz h0
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · exact absurd Nat.cast_zero hn
      · simpa using hz
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      obtain ⟨n', rfl⟩ := hqn
      haveI : Fact q.Prime := ⟨hq⟩
      have hcast : (q : IsLocalRing.ResidueField A) * n' ≠ 0 := by exact_mod_cast hn
      have hqk : (q : IsLocalRing.ResidueField A) ≠ 0 := left_ne_zero_of_mul hcast
      have hn'k : (n' : IsLocalRing.ResidueField A) ≠ 0 := right_ne_zero_of_mul hcast
      have hn'lt : n' < q * n' := by
        have : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; exact hn'k Nat.cast_zero)
        nlinarith [hq.two_le]

      have hz' : q • (n' • z) = 0 := by rwa [← mul_smul]
      have h0' : R.pic0Map (n' • z) = 0 := by rw [map_nsmul, h0, smul_zero]
      have hz'' : n' • z = 0 :=
        eq_zero_of_prime A F hF Fbar R hR hqk xr hxr (n' • z) hz' h0'
      exact ih n' hn'lt hn'k z hz'' h0

end TorsionInjectsUnderGoodReduction

set_option linter.style.haveILetI false in
theorem eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed
    {L : Type*} [Field L] [IsAlgClosed L] [CharZero L] (A : ValuationSubring L)
    [Ring.KrullDimLE 1 A]
    (F : Type*) [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (Fbar : Type*) [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (hR : R.IsGood)
    (m : ℕ) (hm : (m : IsLocalRing.ResidueField A) ≠ 0)
    (z : Pic0 L F) (hmz : m • z = 0) (hz : R.pic0Map z = 0) :
    z = 0 := by
  rcases isEmpty_or_nonempty (Place L F) with hE | ⟨⟨P⟩⟩
  · obtain ⟨D, rfl⟩ := Pic0.mk_surjective z
    have hD0 : (D : Divisor L F) = 0 := Subsingleton.elim _ _
    rw [show D = 0 from Subtype.ext hD0]
    rfl
  haveI : Nonempty (Place L F) := ⟨P⟩
  have hF' := hF
  obtain ⟨x₀, -, hfd₀⟩ := hF'
  haveI := hfd₀
  obtain ⟨xr, hxr, hxrL⟩ := exists_transcendental_residue R
  haveI : FiniteDimensional (IntermediateField.adjoin L ({(xr : F)} : Set F)) F :=
    finiteDimensional_adjoin_of_transcendental x₀ hxrL
  obtain ⟨hfin, -⟩ := finiteDimensional_and_finrank_adjoin_residue_le R xr hxr
  haveI := hfin
  exact TorsionInjectsUnderGoodReduction.eq_zero_of_nsmul_eq_zero A F hF Fbar R hR
    xr hxr m hm z hmz hz

end ConstantReduction

end AlgebraicCurve

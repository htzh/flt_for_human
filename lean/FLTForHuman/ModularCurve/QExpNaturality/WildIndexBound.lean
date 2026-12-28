/-
  The wild `ℓ = 2, 3` Riemann--Hurwitz index bound
  `ModularCurve.two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five.lean`
  and
  `P2M/Sol/S_ModularCurve_two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five.lean>

  Reuses the landed Wave 7a wild census (`CensusCharTwo`, `CensusCharThree`), the
  char-2/3 Galois closures (`IsGaloisOrdCharTwo`, `IsGaloisOrdCharThree`) and the
  ported `Place`/differential genus machinery; the pin's `set_option` caps and linter
  suppressions are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five.lean
  spec-pin: P2M/Sol/S_ModularCurve_two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five.lean
-/
import FLTForHuman.ModularCurve.QExpNaturality.CensusCharTwo
import FLTForHuman.ModularCurve.QExpNaturality.CensusCharThree
import FLTForHuman.ModularCurve.QExpNaturality.IsGaloisOrdCharTwo
import FLTForHuman.ModularCurve.QExpNaturality.IsGaloisOrdCharThree
import FLTForHuman.AlgebraicCurve.Genus.HurwitzBound
import FLTForHuman.AlgebraicCurve.Differential.Different
import FLTForHuman.AlgebraicCurve.Differential.Coefficient
import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality
import FLTForHuman.AlgebraicCurve.Place.LaurentSeriesModel
import FLTForHuman.ModularCurve.X1.GenusBound
import FLTForHuman.ModularCurve.X1.FunctionFieldResidue
import FLTForHuman.ModularCurve.XH.TranscendentalFinrank
import FLTForHuman.ModularCurve.XH.PrincipalClosure
import FLTForHuman.ModularCurve.Defs.QExpandCharP
import FLTForHuman.ModularCurve.Defs.QAdicPlaceMod
import FLTForHuman.ModularCurve.Defs.QAdicPlace
import FLTForHuman.ModularCurve.Frobenius.QExpModL
import FLTForHuman.ModularCurve.Reduction.JHGalois
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open AlgebraicCurve ModularCurve KaehlerDifferential IsDedekindDomain WithZero
open scoped MatrixGroups

namespace IgusaWildGammaH

universe u

section Engine

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_of_ord_nonneg (w : Place K F) {f : F} (hf : f ≠ 0) (h : 0 ≤ w.ord f) :
    f ∈ w.toValuationSubring := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  obtain ⟨u, hu⟩ := w.exists_unit_mul_zpow hf hπ
  rw [hu, show w.ord f = (((w.ord f).toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm,
    zpow_natCast]
  exact mul_mem (u : w.toValuationSubring).2 (pow_mem (π : w.toValuationSubring).2 _)

theorem mem_of_ord_sub_pos (w : Place K F) {f : F} {c : K}
    (h : 0 < w.ord (f - algebraMap K F c)) : f ∈ w.toValuationSubring := by
  have hne : f - algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at h
    exact lt_irrefl _ h
  have := add_mem (mem_of_ord_nonneg w hne h.le) (w.algebraMap_mem' c)
  rwa [sub_add_cancel] at this

theorem ord_eq_one_of_valuation_eq (w : Place K F) {v' : Valuation F ℤᵐ⁰}
    (hv' : v'.valuationSubring = w.toValuationSubring) {x : F} (hx : v' x = exp (-1 : ℤ)) :
    w.ord x = 1 := by
  have hE := w.isEquiv_adicValuation_of_valuationSubring_eq hv'
  have hx0 : v' x ≠ 0 := by rw [hx]; exact exp_ne_zero
  have hu0 : w.adicValuation x ≠ 0 := (hE.eq_zero).ne.mp hx0
  have hlt : w.adicValuation x < 1 := by
    refine hE.lt_one_iff_lt_one.mp ?_
    rw [hx, ← exp_zero]
    exact exp_lt_exp.mpr (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := w.heightOneSpectrum.valuation_exists_uniformizer F
  change w.adicValuation ϖ = exp (-1 : ℤ) at hϖ
  have hϖ0 : w.adicValuation ϖ ≠ 0 := by rw [hϖ]; exact exp_ne_zero
  have hϖlt : v' ϖ < 1 := by
    refine hE.lt_one_iff_lt_one.mpr ?_
    rw [hϖ, ← exp_zero]
    exact exp_lt_exp.mpr (by norm_num)
  have hϖ0' : v' ϖ ≠ 0 := (hE.eq_zero).ne.mpr hϖ0
  have hϖle : v' ϖ ≤ v' x := by
    rw [hx, ← log_le_iff_le_exp hϖ0']
    have hlog : log (v' ϖ) < 0 := (log_lt_iff_lt_exp hϖ0').mpr (by rw [exp_zero]; exact hϖlt)
    omega
  have hge : exp (-1 : ℤ) ≤ w.adicValuation x := by
    rw [← hϖ]
    exact (hE ϖ x).mp hϖle
  have hle' : log (w.adicValuation x) ≤ -1 := by
    have hlog : log (w.adicValuation x) < 0 :=
      (log_lt_iff_lt_exp hu0).mpr (by rw [exp_zero]; exact hlt)
    omega
  have hge' : -1 ≤ log (w.adicValuation x) := (le_log_iff_exp_le hu0).mpr hge
  simp only [Place.ord]
  omega

scoped instance instIsPrincipalIdealRingAdjoinSingleton (t : F) :
    IsPrincipalIdealRing (Algebra.adjoin K ({t} : Set F)) := by
  have hmem : ∀ p : Polynomial K, Polynomial.aeval t p ∈ Algebra.adjoin K ({t} : Set F) := by
    intro p
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  refine IsPrincipalIdealRing.of_surjective
    ((Polynomial.aeval t).codRestrict (Algebra.adjoin K ({t} : Set F)) hmem) ?_
  rintro ⟨a, ha⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial K, Polynomial.aeval t p = a := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    exact (AlgHom.mem_range _).mp ha
  exact ⟨p, Subtype.ext hp⟩

def linGen (t : F) (c : K) : Algebra.adjoin K ({t} : Set F) :=
  ⟨t, Algebra.self_mem_adjoin_singleton K t⟩ - algebraMap K _ c

@[scoped simp] theorem coe_linGen (t : F) (c : K) :
    ((linGen t c : Algebra.adjoin K ({t} : Set F)) : F) = t - algebraMap K F c := by
  simp [linGen]

section Transcendental

variable (t : F) (htr : Transcendental K t)

include htr in
theorem linGen_ne_zero (c : K) : linGen t c ≠ 0 := by
  intro h
  have h' := congrArg (fun a : Algebra.adjoin K ({t} : Set F) => (a : F)) h
  simp only [coe_linGen, ZeroMemClass.coe_zero, sub_eq_zero] at h'
  exact htr (by rw [h']; exact isAlgebraic_algebraMap c)

def polyEquiv : Polynomial K ≃ₐ[K] Algebra.adjoin K ({t} : Set F) :=
  (AlgEquiv.ofInjective (Polynomial.aeval t) (transcendental_iff_injective.mp htr)).trans
    (Subalgebra.equivOfEq _ _ (by rw [Algebra.adjoin_singleton_eq_range_aeval]))

theorem polyEquiv_X_sub_C (c : K) :
    polyEquiv t htr (Polynomial.X - Polynomial.C c) = linGen t c := by
  apply Subtype.ext
  rw [coe_linGen]
  simp [polyEquiv, Subalgebra.equivOfEq_apply, AlgEquiv.ofInjective_apply]

include htr in

theorem prime_linGen (c : K) : Prime (linGen t c) := by
  rw [← polyEquiv_X_sub_C t htr c, MulEquiv.prime_iff]
  exact Polynomial.prime_X_sub_C c

def linPrime (c : K) : HeightOneSpectrum (Algebra.adjoin K ({t} : Set F)) :=
  ⟨Ideal.span {linGen t c}, (Ideal.span_singleton_prime (linGen_ne_zero t htr c)).mpr
    (prime_linGen t htr c), by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact linGen_ne_zero t htr c⟩

open scoped IntermediateField.algebraAdjoinAdjoin

def basePlace (c : K) : Place K (IntermediateField.adjoin K ({t} : Set F)) :=
  Place.ofHeightOneSpectrum (K := K) (linPrime t htr c)

theorem algebraMap_linGen (c : K) :
    algebraMap (Algebra.adjoin K ({t} : Set F)) (IntermediateField.adjoin K ({t} : Set F))
        (linGen t c) =
      IntermediateField.AdjoinSimple.gen K t - algebraMap K _ c := by
  apply Subtype.ext
  rw [IntermediateField.algebraAdjoinAdjoin.coe_algebraMap, coe_linGen]
  simp

theorem ord_basePlace (c : K) :
    (basePlace t htr c).ord (IntermediateField.AdjoinSimple.gen K t - algebraMap K _ c) = 1 := by
  rw [← algebraMap_linGen]
  refine ord_eq_one_of_valuation_eq (basePlace t htr c)
    (v' := (linPrime t htr c).valuation (IntermediateField.adjoin K ({t} : Set F))) rfl ?_
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact (linPrime t htr c).intValuation_singleton (linGen_ne_zero t htr c) rfl

theorem forall_algebraMap_mem (v : Place K (IntermediateField.adjoin K ({t} : Set F)))
    (ht : IntermediateField.AdjoinSimple.gen K t ∈ v.toValuationSubring)
    (r : Algebra.adjoin K ({t} : Set F)) :
    algebraMap (Algebra.adjoin K ({t} : Set F)) (IntermediateField.adjoin K ({t} : Set F)) r ∈
      v.toValuationSubring := by
  obtain ⟨x, hx⟩ := r
  show (⟨x, IntermediateField.algebra_adjoin_le_adjoin K _ hx⟩ :
      IntermediateField.adjoin K ({t} : Set F)) ∈ v.toValuationSubring
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    have hy' : y = t := Set.mem_singleton_iff.mp hy
    subst hy'
    exact ht
  | algebraMap a => exact v.algebraMap_mem' a
  | add y z hy hz ihy ihz => exact add_mem ihy ihz
  | mul y z hy hz ihy ihz => exact mul_mem ihy ihz

include htr in

theorem eq_basePlace_of_ord_pos (v : Place K (IntermediateField.adjoin K ({t} : Set F))) (c : K)
    (hv : 0 < v.ord (IntermediateField.AdjoinSimple.gen K t - algebraMap K _ c)) :
    v = basePlace t htr c := by
  have ht : IntermediateField.AdjoinSimple.gen K t ∈ v.toValuationSubring := mem_of_ord_sub_pos v hv
  have hw := forall_algebraMap_mem t v ht
  have hmem : linGen t c ∈ Place.center (Algebra.adjoin K ({t} : Set F)) v hw := by
    rw [Place.mem_center_iff_ord_pos v hw (linGen_ne_zero t htr c), algebraMap_linGen]
    exact hv
  have hcenter : Place.center (Algebra.adjoin K ({t} : Set F)) v hw = Ideal.span {linGen t c} := by
    have : (Ideal.span {linGen t c}).IsPrime := (linPrime t htr c).isPrime
    have hmax : (Ideal.span {linGen t c}).IsMaximal :=
      IsPrime.to_maximal_ideal (linPrime t htr c).ne_bot
    exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).symm
  have hc : Place.centerHeightOneSpectrum (Algebra.adjoin K ({t} : Set F)) v hw =
      linPrime t htr c := HeightOneSpectrum.ext hcenter
  apply Place.ext
  rw [v.toValuationSubring_eq_of_forall_mem hw, hc,
    HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  rfl

include htr in

theorem ord_restrict_gen_eq_one [Algebra.IsIntegral (IntermediateField.adjoin K ({t} : Set F)) F]
    (w : Place K F) (hw : 0 < w.ord t) :
    (w.restrict (IntermediateField.adjoin K ({t} : Set F))).ord
      (IntermediateField.AdjoinSimple.gen K t) = 1 := by
  have hgen : algebraMap (IntermediateField.adjoin K ({t} : Set F)) F
      (IntermediateField.AdjoinSimple.gen K t) = t := IntermediateField.AdjoinSimple.algebraMap_gen K t
  have h := Place.ord_restrict (F := IntermediateField.adjoin K ({t} : Set F)) w
    (IntermediateField.AdjoinSimple.gen K t)
  rw [hgen] at h
  have hpos : 0 < (w.restrict (IntermediateField.adjoin K ({t} : Set F))).ord
      (IntermediateField.AdjoinSimple.gen K t) := by
    rw [h] at hw
    exact (pos_iff_pos_of_mul_pos hw).mp
      (by exact_mod_cast w.ramificationIndex_pos (F := IntermediateField.adjoin K ({t} : Set F)))
  have heq := eq_basePlace_of_ord_pos t htr (w.restrict (IntermediateField.adjoin K ({t} : Set F))) 0
    (by rw [map_zero, sub_zero]; exact hpos)
  have h1 := ord_basePlace t htr 0
  rw [map_zero, sub_zero, ← heq] at h1
  exact h1

end Transcendental

end Engine

section Numerics

open Finset

private theorem sum_ite_const_eq_mul_card {ι : Type*} (S : Finset ι) (p : ι → Prop)
    [DecidablePred p] (c : ℤ) :
    (∑ P ∈ S, if p P then c else 0) = c * ((S.filter p).card : ℤ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

def wZeroTwo (e : ℤ) : ℤ :=
  (if e = 1 then 1 else 0) + (if e = 3 then 1 else 0) + (if e = 4 then 2 else 0) +
    (if e = 6 then 2 else 0) + (if e = 12 then 4 else 0)

def wOneTwo (e : ℤ) : ℤ :=
  (if e = 1 then 1 else 0) + (if e = 3 then 3 else 0) + (if e = 4 then 2 else 0) +
    (if e = 6 then 4 else 0) + (if e = 12 then 6 else 0)

theorem pointwise_char2 (e d : ℤ)
    (h : (e = 12 ∧ 14 ≤ d) ∨ (e = 6 ∧ 6 ≤ d) ∨ (e = 4 ∧ 4 ≤ d) ∨ (e = 3 ∧ 2 ≤ d) ∨
      (e = 1 ∧ 0 ≤ d)) :
    2 * e ≤ d + wZeroTwo e + wOneTwo e := by
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ <;>
    simp only [wZeroTwo, wOneTwo] <;> norm_num <;> omega

theorem assemble_char2 {ι : Type*} (S : Finset ι) (e d : ι → ℤ) (μ c₀ c₁ : ℤ)
    (htable : ∀ P ∈ S,
      (e P = 12 ∧ 14 ≤ d P) ∨ (e P = 6 ∧ 6 ≤ d P) ∨ (e P = 4 ∧ 4 ≤ d P) ∨
        (e P = 3 ∧ 2 ≤ d P) ∨ (e P = 1 ∧ 0 ≤ d P))
    (hdeg : ∑ P ∈ S, e P = μ)
    (hc₀ : ((S.filter fun P => e P = 1).card : ℤ) + ((S.filter fun P => e P = 3).card : ℤ) +
        2 * ((S.filter fun P => e P = 4).card : ℤ) + 2 * ((S.filter fun P => e P = 6).card : ℤ) +
        4 * ((S.filter fun P => e P = 12).card : ℤ) = c₀)
    (hc₁ : ((S.filter fun P => e P = 1).card : ℤ) + 3 * ((S.filter fun P => e P = 3).card : ℤ) +
        2 * ((S.filter fun P => e P = 4).card : ℤ) + 4 * ((S.filter fun P => e P = 6).card : ℤ) +
        6 * ((S.filter fun P => e P = 12).card : ℤ) = c₁) :
    2 * μ ≤ ∑ P ∈ S, d P + c₀ + c₁ := by
  classical

  have hw₀ : ∑ P ∈ S, wZeroTwo (e P) = c₀ := by
    rw [← hc₀]
    simp only [wZeroTwo, Finset.sum_add_distrib, sum_ite_const_eq_mul_card]
    ring
  have hw₁ : ∑ P ∈ S, wOneTwo (e P) = c₁ := by
    rw [← hc₁]
    simp only [wOneTwo, Finset.sum_add_distrib, sum_ite_const_eq_mul_card]
    ring

  have hsum : ∑ P ∈ S, 2 * e P ≤ ∑ P ∈ S, (d P + wZeroTwo (e P) + wOneTwo (e P)) :=
    Finset.sum_le_sum fun P hP => pointwise_char2 (e P) (d P) (htable P hP)
  rw [← Finset.mul_sum, hdeg, Finset.sum_add_distrib, Finset.sum_add_distrib, hw₀, hw₁] at hsum
  exact hsum

def wZeroThree (e : ℤ) : ℤ :=
  (if e = 1 then 1 else 0) + (if e = 2 then 2 else 0) + (if e = 3 then 1 else 0) +
    (if e = 6 then 2 else 0)

def wOneThree (e : ℤ) : ℤ :=
  (if e = 1 then 1 else 0) + (if e = 2 then 1 else 0) + (if e = 3 then 2 else 0) +
    (if e = 6 then 3 else 0)

theorem pointwise_char3 (e d : ℤ)
    (h : (e = 6 ∧ 7 ≤ d) ∨ (e = 3 ∧ 3 ≤ d) ∨ (e = 2 ∧ 1 ≤ d) ∨ (e = 1 ∧ 0 ≤ d)) :
    2 * e ≤ d + wZeroThree e + wOneThree e := by
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ <;>
    simp only [wZeroThree, wOneThree] <;> norm_num <;> omega

theorem assemble_char3 {ι : Type*} (S : Finset ι) (e d : ι → ℤ) (μ c₀ c₁ : ℤ)
    (htable : ∀ P ∈ S,
      (e P = 6 ∧ 7 ≤ d P) ∨ (e P = 3 ∧ 3 ≤ d P) ∨ (e P = 2 ∧ 1 ≤ d P) ∨ (e P = 1 ∧ 0 ≤ d P))
    (hdeg : ∑ P ∈ S, e P = μ)
    (hc₀ : ((S.filter fun P => e P = 1).card : ℤ) + 2 * ((S.filter fun P => e P = 2).card : ℤ) +
        ((S.filter fun P => e P = 3).card : ℤ) + 2 * ((S.filter fun P => e P = 6).card : ℤ) = c₀)
    (hc₁ : ((S.filter fun P => e P = 1).card : ℤ) + ((S.filter fun P => e P = 2).card : ℤ) +
        2 * ((S.filter fun P => e P = 3).card : ℤ) + 3 * ((S.filter fun P => e P = 6).card : ℤ) =
        c₁) :
    2 * μ ≤ ∑ P ∈ S, d P + c₀ + c₁ := by
  classical
  have hw₀ : ∑ P ∈ S, wZeroThree (e P) = c₀ := by
    rw [← hc₀]
    simp only [wZeroThree, Finset.sum_add_distrib, sum_ite_const_eq_mul_card]
    ring
  have hw₁ : ∑ P ∈ S, wOneThree (e P) = c₁ := by
    rw [← hc₁]
    simp only [wOneThree, Finset.sum_add_distrib, sum_ite_const_eq_mul_card]
    ring
  have hsum : ∑ P ∈ S, 2 * e P ≤ ∑ P ∈ S, (d P + wZeroThree (e P) + wOneThree (e P)) :=
    Finset.sum_le_sum fun P hP => pointwise_char3 (e P) (d P) (htable P hP)
  rw [← Finset.mul_sum, hdeg, Finset.sum_add_distrib, Finset.sum_add_distrib, hw₀, hw₁] at hsum
  exact hsum

end Numerics

section Along

variable {K F M : Type*} [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M]
  (ι : F →ₐ[K] M) (y : F)

def adjoinEquivAlong :
    IntermediateField.adjoin K ({y} : Set F) ≃ₐ[K] IntermediateField.adjoin K ({ι y} : Set M) :=
  (IntermediateField.equivMap (IntermediateField.adjoin K ({y} : Set F)) ι).trans
    (IntermediateField.equivOfEq (by rw [IntermediateField.adjoin_map, Set.image_singleton]))

theorem coe_adjoinEquivAlong (r : IntermediateField.adjoin K ({y} : Set F)) :
    ((adjoinEquivAlong ι y r : IntermediateField.adjoin K ({ι y} : Set M)) : M) = ι r := rfl

theorem finiteAlong_of_finiteDimensional_adjoin
    [h : FiniteDimensional (IntermediateField.adjoin K ({ι y} : Set M)) M] :
    FiniteAlong K ι := by
  let := algebraAlong ι
  set R' := IntermediateField.adjoin K ({ι y} : Set M)
  obtain ⟨S, hS⟩ := h.fg_top
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  rintro b -
  have hb : b ∈ Submodule.span R' (S : Set M) := by rw [hS]; exact Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem b hb => exact Submodule.subset_span hb
  | zero => exact zero_mem _
  | add b b' _ _ ih ih' => exact add_mem ih ih'
  | smul r' b _ ih =>
    have hc : (r' : M) = ι ((adjoinEquivAlong ι y).symm r' : IntermediateField.adjoin K ({y} : Set F)) := by
      rw [← coe_adjoinEquivAlong ι y, AlgEquiv.apply_symm_apply]
    have hr : r' • b =
        (((adjoinEquivAlong ι y).symm r' : IntermediateField.adjoin K ({y} : Set F)) : F) • b := by
      change (r' : M) * b = ι _ * b
      rw [hc]
    rw [hr]
    exact Submodule.smul_mem _ _ ih

theorem separableAlong_of_isSeparable_adjoin
    [Algebra.IsSeparable (IntermediateField.adjoin K ({ι y} : Set M)) M] :
    SeparableAlong K ι := by
  let := algebraAlong ι
  set R := IntermediateField.adjoin K ({y} : Set F)
  set R' := IntermediateField.adjoin K ({ι y} : Set M)
  refine ⟨fun b => ?_⟩
  have hs : (minpoly R' b).Separable := Algebra.IsSeparable.isSeparable R' b
  set e := adjoinEquivAlong ι y

  set φ : R' →+* F := (algebraMap R F).comp (e.symm : R' →+* R) with hφ
  have hcomp : (algebraMap F M).comp φ = algebraMap R' M := by
    ext r'
    change ι (algebraMap R F (e.symm r')) = (r' : M)
    rw [show algebraMap R F (e.symm r') = ((e.symm r' : R) : F) from rfl, ← coe_adjoinEquivAlong ι y,
      AlgEquiv.apply_symm_apply]
  have hq : ((minpoly R' b).map φ).Separable := hs.map
  have hqb : Polynomial.aeval b ((minpoly R' b).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval R' b
  exact hq.of_dvd (minpoly.dvd F b hqb)

theorem isIntegral_of_finiteAlong (hfin : FiniteAlong K ι) : ι.toRingHom.IsIntegral := by
  let := algebraAlong ι
  have : Module.Finite F M := hfin
  intro m
  exact Algebra.IsIntegral.isIntegral (R := F) m

end Along

section FiniteTransport

variable {K F M : Type*} [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M]
  (ι : F →ₐ[K] M) (y : F)

theorem finiteDimensional_adjoin_of_algHom
    [h : FiniteDimensional (IntermediateField.adjoin K ({ι y} : Set M)) M] :
    FiniteDimensional (IntermediateField.adjoin K ({y} : Set F)) F := by
  set R := IntermediateField.adjoin K ({y} : Set F) with hR
  set R' := IntermediateField.adjoin K ({ι y} : Set M) with hR'
  set e := adjoinEquivAlong ι y with he
  let alg : Algebra R M := ((algebraMap R' M).comp (e : R →+* R')).toAlgebra
  have hsmul : ∀ (r : R) (m : M), r • m = ((e r : R') : M) * m := fun r m => rfl

  have hMfin : Module.Finite R M := by
    obtain ⟨T, hT⟩ := h.fg_top
    refine ⟨⟨T, ?_⟩⟩
    rw [eq_top_iff]
    rintro b -
    have hb : b ∈ Submodule.span R' (T : Set M) := by rw [hT]; exact Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span hb
    | zero => exact zero_mem _
    | add b b' _ _ ih ih' => exact add_mem ih ih'
    | smul r' b _ ih =>
      have hr : r' • b = (e.symm r') • b := by
        rw [hsmul, AlgEquiv.apply_symm_apply]
        rfl
      rw [hr]
      exact Submodule.smul_mem _ _ ih
  have : IsNoetherian R M := IsNoetherian.iff_fg.mpr hMfin

  let f : F →ₗ[R] M :=
    { toFun := ι
      map_add' := fun a b => map_add ι a b
      map_smul' := fun r a => by
        rw [RingHom.id_apply, hsmul, Algebra.smul_def, map_mul]
        congr 1 }
  exact Module.Finite.of_injective f (by exact ι.toRingHom.injective)

end FiniteTransport

section Hilbert

variable {K : Type*} [Field K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra K F]

theorem sub_one_add_pow_sub_one_le_ordDiff_of_galoisModel
    (p : ℕ) [Fact p.Prime] [CharP K p] (x : F) (htr : Transcendental K x)
    {m : ℕ} (a : ℕ) (ha : p ^ a ∣ m)
    {L : Type*} [Field L] [Algebra K L] (ι : F →ₐ[K] L)
    [hfin : FiniteDimensional (IntermediateField.adjoin K ({ι x} : Set L)) L]
    [hgal : IsGalois (IntermediateField.adjoin K ({ι x} : Set L)) L]
    (hdvd : ∀ P : Place K L, 0 < P.ord (ι x) → P.ord (ι x) ∣ m)
    (Q : Place K F) (hQ : Q.ord x = m) (hm : 0 < m) :
    (m : ℤ) - 1 + ((p : ℤ) ^ a - 1) ≤ Q.ordDiff (D K F x) := by
  classical
  set xL : L := ι x with hxL
  set EE : IntermediateField K L := IntermediateField.adjoin K ({xL} : Set L) with hEE

  have hfinA : FiniteAlong K ι := finiteAlong_of_finiteDimensional_adjoin ι x
  have hsepA : SeparableAlong K ι := separableAlong_of_isSeparable_adjoin ι x
  have hι : ι.toRingHom.IsIntegral := isIntegral_of_finiteAlong ι hfinA

  obtain ⟨Q', hQ'⟩ := Place.restrictAlong_surjective ι hι hfinA hsepA Q
  simp only at hQ'
  have hordQ' : Q'.ord xL = (Place.ramificationIndexAlong ι Q' : ℤ) * m := by
    rw [hxL, Place.ord_restrictAlong ι hι Q' x, hQ', hQ]
  have hepos : 0 < Place.ramificationIndexAlong ι Q' := by
    let := algebraAlong ι
    have := isScalarTower_along ι
    have := isIntegral_along ι hι
    exact Place.ramificationIndex_pos (F := F) Q'
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : 0 < Q'.ord xL := by rw [hordQ']; positivity
  have he1 : Place.ramificationIndexAlong ι Q' = 1 := by
    have hd := hdvd Q' hpos
    rw [hordQ'] at hd
    obtain ⟨k, hk⟩ := hd
    have hk1 : (Place.ramificationIndexAlong ι Q' : ℤ) * k = 1 := by
      have : (m : ℤ) * ((Place.ramificationIndexAlong ι Q' : ℤ) * k) = m * 1 := by
        rw [mul_one]; linarith [hk]
      exact mul_left_cancel₀ hm'.ne' this
    have := Int.eq_one_of_mul_eq_one_right (by exact_mod_cast hepos.le) hk1
    exact_mod_cast this
  have hordm : Q'.ord xL = m := by rw [hordQ', he1]; simp

  have htrL : Transcendental K xL := fun halg =>
    htr ((isAlgebraic_algHom_iff ι ι.toRingHom.injective).mp halg)
  have hx1 : (Q'.restrict EE).ord (IntermediateField.AdjoinSimple.gen K xL) = 1 :=
    ord_restrict_gen_eq_one xL htrL Q' hpos

  have hgen : algebraMap EE L (IntermediateField.AdjoinSimple.gen K xL) = xL :=
    IntermediateField.AdjoinSimple.algebraMap_gen K xL
  have : FiniteDimensional (IntermediateField.adjoin K
      ({algebraMap EE L (IntermediateField.AdjoinSimple.gen K xL)} : Set L)) L := by
    rw [hgen]; exact hfin
  have hH := AlgebraicCurve.Place.sub_one_add_pow_sub_one_le_ordDiff_D_of_isGalois
    (K := K) (E := EE) (M := L) p (IntermediateField.AdjoinSimple.gen K xL) Q' hx1 a
    (by rw [hgen, hordm]; exact_mod_cast ha)
  rw [hgen, hordm] at hH

  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F :=
    finiteDimensional_adjoin_of_algHom ι x
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have hDxL : D K L xL ≠ 0 := D_ne_zero_of_transcendental K xL htrL
  have hpull : pullbackDiff ι (D K F x) = D K L xL := by rw [pullbackDiff_D]
  have hDx : D K F x ≠ 0 := by
    intro h0
    apply hDxL
    rw [← hpull, h0, map_zero]
  have hkey := Place.ordDiff_pullbackDiff_of_natCast_ramificationIndexAlong_ne_zero
    (K := K) x xL ι hι Q' hDx (by rw [he1, Nat.cast_one]; exact one_ne_zero)
  rw [hpull, he1, hQ'] at hkey
  simp only [Nat.cast_one, one_mul, sub_self, add_zero] at hkey
  rw [← hkey]
  exact hH

end Hilbert

section WildDedekind

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]

open KaehlerDifferential in

theorem natCast_le_ordDiff_D_of_natCast_eq_zero (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {f : F} {e : ℕ} (hfe : v.ord f = e) (he : (e : K) = 0)
    (hD : D K F f ≠ 0) :
    (e : ℤ) ≤ v.ordDiff (D K F f) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _

  set t : F := v.uniformizer_alt with ht_def
  have ht : v.ord t = 1 := Place.ord_uniformizer_alt v (Place.exists_ord_eq_one v)
  have ht0 : t ≠ 0 := fun h => by rw [h, Place.ord_zero] at ht; exact zero_ne_one ht
  have hte0 : t ^ e ≠ 0 := pow_ne_zero e ht0
  have hf0 : f ≠ 0 := fun h => hD (by rw [h, map_zero])

  set u : F := f * (t ^ e)⁻¹ with hu_def
  have hu0 : u ≠ 0 := mul_ne_zero hf0 (inv_ne_zero hte0)
  have hordu : v.ord u = 0 := by
    rw [hu_def, v.ord_mul hf0 (inv_ne_zero hte0), v.ord_inv, ← zpow_natCast, v.ord_zpow, ht, hfe]
    ring
  have hfu : f = u * t ^ e := by rw [hu_def, inv_mul_cancel_right₀ hte0]

  have heF : (e : F) = 0 := by
    rw [← map_natCast (algebraMap K F) e, he, map_zero]

  have hDte : D K F (t ^ e) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, heF, zero_smul]

  set c : F := Place.diffCoeff t (D K F u) with hc_def
  have hDu : D K F u = c • D K F t :=
    (Place.diffCoeff_smul_D_of_ord_eq_one (K := K) x v ht (D K F u)).symm
  have hc : 0 ≤ v.ord c :=
    Place.ord_diffCoeff_D_nonneg_of_perfectField (K := K) x v ht (le_of_eq hordu.symm)

  have hDf : D K F f = (t ^ e * c) • D K F t := by
    rw [hfu, Derivation.leibniz, hDte, smul_zero, zero_add, hDu, smul_smul]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD
    rw [hDf, h0, mul_zero, zero_smul]

  rw [Place.ordDiff_def, ← ht_def, hDf, Place.diffCoeff_smul_D_eq_of_ord_eq_one (K := K) x v ht,
    v.ord_mul hte0 hc0, ← zpow_natCast, v.ord_zpow, ht, mul_one]
  linarith

open KaehlerDifferential in

theorem ord_sub_one_le_ordDiff_D (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {f : F} (hD : D K F f ≠ 0) :
    v.ord f - 1 ≤ v.ordDiff (D K F f) :=
  Place.ord_sub_one_le_ordDiff_D_of_perfectField (K := K) x v hD

end WildDedekind

section ModularField

variable (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

set_option quotPrecheck false in
set_option hygiene false in

local notation "FB" => (qExpFunctionFieldC K (CohCarrier.GammaH M H))

set_option quotPrecheck false in
set_option hygiene false in

local notation "DC₀" => Nat.card (DoubleCoset.Quotient
  (CohCarrier.GammaH M H : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
  (Subgroup.zpowers (ModularGroup.S * ModularGroup.T) : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))

set_option quotPrecheck false in
set_option hygiene false in

local notation "DC₁" => Nat.card (DoubleCoset.Quotient
  (CohCarrier.GammaH M H : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
  (Subgroup.zpowers ModularGroup.S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))

set_option quotPrecheck false in
set_option hygiene false in

local notation "μμ" => ((CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index : ℤ)

variable {K M H}

omit [IsAlgClosed K] [NeZero M] in

theorem transcendental_of_coe_eq (x : FB) (hx : (x : LaurentSeries K) = jqModC K) :
    Transcendental K x := by
  have h : Transcendental K (algebraMap FB (LaurentSeries K) x) := by
    rw [IntermediateField.algebraMap_apply, hx]
    exact ModularCurve.transcendental_jqModC K
  exact (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective _ _)).mp h

omit [IsAlgClosed K] [NeZero M] in

theorem isSeparable_adjoin_of_coe_eq_jqModC [PerfectField K] (x : FB)
    (hx : (x : LaurentSeries K) = jqModC K)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set FB)) FB] :
    Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set FB)) FB := by
  have hF : jqModC K ∈ FB := hx ▸ x.2
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set FB)) FB :=
    Algebra.IsAlgebraic.of_finite _ _
  set v : Place K FB := qInftyPlaceMod K hF with hv
  have hx0 : x ≠ 0 := by
    intro h
    have := congrArg (fun z : FB => (z : LaurentSeries K)) h
    simp only [hx, ZeroMemClass.coe_zero] at this
    exact jqModC_ne_zero_def K this
  have hord : v.ord x⁻¹ = 1 := by
    rw [hv, ord_qInftyPlaceMod, qSeriesBar]
    have : ((x⁻¹ : FB) : LaurentSeries K) = (jqModC K)⁻¹ := by
      rw [← hx]; simp
    rw [this, order_inv_of_ne_zero_bar (jqModC_ne_zero_def K), order_jqModC_def]
    norm_num
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x⁻¹} : Set FB)) FB :=
    Place.isSeparable_adjoin_of_ord_eq_one x v hord
  have heq : IntermediateField.adjoin K ({x⁻¹} : Set FB) = IntermediateField.adjoin K ({x} : Set FB) := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self K x)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹)
      rwa [inv_inv] at this
  rw [heq] at hsep
  exact hsep


theorem main_char_two [CharP K 2] (hM : ¬ 2 ∣ M) (x : FB)
    (hx : (x : LaurentSeries K) = jqModC K) (S : Finset (Place K FB))
    (hS : ∀ Q, Q ∈ S ↔ 0 < Q.ord x) :
    2 * μμ ≤ ∑ Q ∈ S, Q.ordDiff (D K FB x) + DC₀ + DC₁ := by
  classical

  obtain ⟨L, _instF, _instA, ι, hfin, hgal, hdvd⟩ :=
    ModularCurve.exists_isGalois_ord_dvd_twelve_qExpFunctionFieldC_gammaH_of_char_two M H hM K x hx
  have := hfin
  have := hgal
  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set FB)) FB :=
    finiteDimensional_adjoin_of_algHom ι x
  have htr : Transcendental K x := transcendental_of_coe_eq x hx
  have := isSeparable_adjoin_of_coe_eq_jqModC x hx
  have hD : D K FB x ≠ 0 := D_ne_zero_of_transcendental K x htr

  obtain ⟨hcen, hdeg, hc₀, hc₁⟩ :=
    ModularCurve.ord_census_qExpFunctionFieldC_gammaH_of_char_two M H hM K x hx S hS
  have h2 : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
  have h4 : ((4 : ℕ) : K) = 0 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul, h2, mul_zero]
  have h6 : ((6 : ℕ) : K) = 0 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, Nat.cast_mul, h2, mul_zero]
  refine assemble_char2 S (fun Q => Q.ord x) (fun Q => Q.ordDiff (D K FB x)) μμ DC₀ DC₁
    ?_ hdeg ?_ ?_
  ·
    intro Q hQ
    have hded := Place.ord_sub_one_le_ordDiff_D_of_perfectField (K := K) x Q hD
    rcases hcen Q hQ with h1 | h3 | h4' | h6' | h12
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨h4', ?_⟩))
      exact_mod_cast natCast_le_ordDiff_D_of_natCast_eq_zero (K := K) x Q (e := 4)
        (by exact_mod_cast h4') h4 hD
    · refine Or.inr (Or.inl ⟨h6', ?_⟩)
      exact_mod_cast natCast_le_ordDiff_D_of_natCast_eq_zero (K := K) x Q (e := 6)
        (by exact_mod_cast h6') h6 hD
    · refine Or.inl ⟨h12, ?_⟩
      have h := sub_one_add_pow_sub_one_le_ordDiff_of_galoisModel (K := K) 2 x htr (m := 12) 2
        (by norm_num) ι hdvd Q (by exact_mod_cast h12) (by norm_num)
      norm_num at h
      exact h
  · exact_mod_cast hc₀
  · exact_mod_cast hc₁


theorem main_char_three [CharP K 3] (hM : ¬ 3 ∣ M) (x : FB)
    (hx : (x : LaurentSeries K) = jqModC K) (S : Finset (Place K FB))
    (hS : ∀ Q, Q ∈ S ↔ 0 < Q.ord x) :
    2 * μμ ≤ ∑ Q ∈ S, Q.ordDiff (D K FB x) + DC₀ + DC₁ := by
  classical
  obtain ⟨L, _instF, _instA, ι, hfin, hgal, hdvd⟩ :=
    ModularCurve.exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three M H hM K x hx
  have := hfin
  have := hgal
  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set FB)) FB :=
    finiteDimensional_adjoin_of_algHom ι x
  have htr : Transcendental K x := transcendental_of_coe_eq x hx
  have := isSeparable_adjoin_of_coe_eq_jqModC x hx
  have hD : D K FB x ≠ 0 := D_ne_zero_of_transcendental K x htr
  obtain ⟨hcen, hdeg, hc₀, hc₁⟩ :=
    ModularCurve.ord_census_qExpFunctionFieldC_gammaH_of_char_three M H hM K x hx S hS
  have h3 : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
  refine assemble_char3 S (fun Q => Q.ord x) (fun Q => Q.ordDiff (D K FB x)) μμ DC₀ DC₁
    ?_ hdeg ?_ ?_
  · intro Q hQ
    have hded := Place.ord_sub_one_le_ordDiff_D_of_perfectField (K := K) x Q hD
    rcases hcen Q hQ with h1 | h2 | h3' | h6'
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, by linarith⟩))
    · refine Or.inr (Or.inl ⟨h3', ?_⟩)
      exact_mod_cast natCast_le_ordDiff_D_of_natCast_eq_zero (K := K) x Q (e := 3)
        (by exact_mod_cast h3') h3 hD
    · refine Or.inl ⟨h6', ?_⟩
      have h := sub_one_add_pow_sub_one_le_ordDiff_of_galoisModel (K := K) 3 x htr (m := 6) 1
        (by norm_num) ι hdvd Q (by exact_mod_cast h6') (by norm_num)
      norm_num at h
      exact h
  · exact_mod_cast hc₀
  · exact_mod_cast hc₁


theorem main {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] (hℓ : ℓ < 5) (hℓM : ¬ ℓ ∣ M) (x : FB)
    (hx : (x : LaurentSeries K) = jqModC K) (S : Finset (Place K FB))
    (hS : ∀ Q, Q ∈ S ↔ 0 < Q.ord x) :
    2 * μμ ≤ ∑ Q ∈ S, Q.ordDiff (D K FB x) + DC₀ + DC₁ := by
  have hp : ℓ.Prime := Fact.out
  have h2 : 2 ≤ ℓ := hp.two_le
  have hℓ23 : ℓ = 2 ∨ ℓ = 3 := by
    interval_cases ℓ
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp (by norm_num)
  rcases hℓ23 with rfl | rfl
  · exact main_char_two hℓM x hx S hS
  · exact main_char_three hℓM x hx S hS

end ModularField

end IgusaWildGammaH

namespace ModularCurve

open IgusaWildGammaH in
theorem two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ < 5)
    (hℓM : ¬ ℓ ∣ M) (K : Type*) [Field K] [IsAlgClosed K] [CharP K ℓ]
    (x : ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hx : (x : LaurentSeries K) = ModularCurve.jqModC K)
    (S : Finset (AlgebraicCurve.Place K (ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H))))
    (hS : ∀ Q, Q ∈ S ↔ 0 < Q.ord x) :
    2 * ((CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index : ℤ) ≤
      ∑ Q ∈ S, Q.ordDiff (KaehlerDifferential.D K
          (ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H)) x) +
        Nat.card (DoubleCoset.Quotient
          (CohCarrier.GammaH M H : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
          (Subgroup.zpowers (ModularGroup.S * ModularGroup.T) :
            Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) +
        Nat.card (DoubleCoset.Quotient
          (CohCarrier.GammaH M H : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
          (Subgroup.zpowers ModularGroup.S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) :=
  IgusaWildGammaH.main hℓ hℓM x hx S hS

end ModularCurve

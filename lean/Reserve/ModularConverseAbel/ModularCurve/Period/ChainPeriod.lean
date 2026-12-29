/-
  A chain of periods representing the period-plus-Petersson functional.

  Let `Γ ≤ SL(2, ℤ)` have finite index and contain `-1`, `k ∈ S₂(Γ)` a weight-two cusp
  form, and `F : ℍ → ℂ` meromorphic with multiplier
  `exp (2πi Re (periodOf Γ γ k))` under `Γ` and a nonzero limit at every cusp.  Then there
  is a finitely supported integer `ℤ`-chain `Z : (ℍ × ℍ) →₀ ℤ` on `ℍ × ℍ` such that
  the boundary of `Z` at every `τ ∈ ℍ` is the orbifold-weighted divisor `2 ord_τ(F) /
  card (stabilizer Γ τ)`, and the period combination
  `∑ e, Z e · periodAlongOf Γ e.1 e.2` equals `-I · ∫ petersson 2 k g` for every
  `g ∈ S₂(Γ)`.

  The proof is the pin's: take orbit representatives `S` of the nonzero divisor points
  (`OrbitReps`), obtain the period-plus-Petersson membership `Λ` from
  `MultiplierPeriod` and the membership `Λ = ∑ c γ · periodOf γ` from the span
  description of `periodLatticeOf`, and build `Z` by adjoining the `Γ`-translates of the
  `S`-terms `(I, s)` weighted by the integrally divided orders
  `m s = 2 n s / card (stabilizer Γ s)` to the zero-boundary chain `c`.  The degree-zero
  identity (`DegreeZero`) makes `∑ m s = 0`, which kills the `I`-boundary terms and
  identifies the remaining boundary with the divisor of `F`.  The finite-stabiliser
  instance is the tree's scoped `ModularCurve.DivisorFunctionOf.finite_stabilizer`, and
  the remaining helpers (`Rel`, `sum_chain`, the boundary sum lemmas) are private.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.MultiplierPeriod
public import Reserve.ModularConverseAbel.ModularCurve.Period.MeromorphicOrder
public import Reserve.ModularConverseAbel.ModularCurve.Period.EllipticOrder
public import Reserve.ModularConverseAbel.ModularCurve.Period.OrbitReps
public import Reserve.ModularConverseAbel.ModularCurve.Period.DegreeZero

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane MeasureTheory Filter Topology
open scoped MatrixGroups
open scoped ModularCurve.DivisorFunctionOf

namespace ModularCurve

private theorem card_stabilizer_pos {Γ : Subgroup SL(2, ℤ)} (τ : ℍ) :
    0 < Nat.card (MulAction.stabilizer Γ τ) :=
  Nat.card_pos

private theorem card_stabilizer_smul {Γ : Subgroup SL(2, ℤ)} (γ : Γ) (τ : ℍ) :
    Nat.card (MulAction.stabilizer Γ ((γ : SL(2, ℤ)) • τ)) =
      Nat.card (MulAction.stabilizer Γ τ) := by
  have h : ((γ : SL(2, ℤ)) • τ) = γ • τ := rfl
  rw [h, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Nat.card_congr
    ((MulAction.stabilizer Γ τ).equivMapOfInjective
      (MulEquiv.toMonoidHom (MulAut.conj γ)) (MulAut.conj γ).injective).toEquiv.symm

private def Rel (Γ : Subgroup SL(2, ℤ)) (a τ : ℍ) : Prop :=
  ∃ γ : Γ, (γ : SL(2, ℤ)) • a = τ

private theorem rel_smul_left_iff {Γ : Subgroup SL(2, ℤ)} (γ₀ : Γ) (a τ : ℍ) :
    Rel Γ ((γ₀ : SL(2, ℤ)) • a) τ ↔ Rel Γ a τ := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ * γ₀, ?_⟩
    rw [← hγ, Subgroup.coe_mul, mul_smul]
  · rintro ⟨γ, hγ⟩
    refine ⟨γ * γ₀⁻¹, ?_⟩
    rw [← hγ, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]

private theorem rel_trans_symm {Γ : Subgroup SL(2, ℤ)} {a b τ : ℍ}
    (ha : Rel Γ a τ) (hb : Rel Γ b τ) : Rel Γ a b := by
  obtain ⟨γ, hγ⟩ := ha
  obtain ⟨δ, hδ⟩ := hb
  refine ⟨δ⁻¹ * γ, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hγ, ← hδ, inv_smul_smul]

section SumLemmas

variable {A : Type*} [AddCommGroup A]

private theorem sum_chain {Γ : Subgroup SL(2, ℤ)} (S : Finset ℍ) (m : ℍ → ℤ) (c : Γ →₀ ℤ)
    (φ : ℍ × ℍ → ℤ → A) (h0 : ∀ e, φ e 0 = 0) (hadd : ∀ e a b, φ e (a + b) = φ e a + φ e b) :
    ((∑ s ∈ S, Finsupp.single (UpperHalfPlane.I, s) (m s)) +
        c.sum (fun γ a =>
          Finsupp.single (UpperHalfPlane.I, (γ : SL(2, ℤ)) • UpperHalfPlane.I) a)).sum φ
      = ∑ s ∈ S, φ (UpperHalfPlane.I, s) (m s) +
        c.sum (fun γ a => φ (UpperHalfPlane.I, (γ : SL(2, ℤ)) • UpperHalfPlane.I) a) := by
  rw [Finsupp.sum_add_index' (fun e => h0 e) (fun e a b => hadd e a b)]
  congr 1
  · rw [← Finsupp.sum_finsetSum_index (fun e => h0 e) (fun e a b => hadd e a b)]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Finsupp.sum_single_index (h0 _)
  · rw [Finsupp.sum_sum_index (fun e => h0 e) (fun e a b => hadd e a b)]
    refine Finsupp.sum_congr fun γ _ => ?_
    exact Finsupp.sum_single_index (h0 _)

end SumLemmas

section Boundary

open Classical in
private theorem sum_ite_rel_eq_of_rel {Γ : Subgroup SL(2, ℤ)} (S : Finset ℍ) (m : ℍ → ℤ)
    (hinj : ∀ s ∈ S, ∀ t ∈ S,
      (∃ γ : Γ, (γ : SL(2, ℤ)) • s = t) → s = t)
    {s₀ : ℍ} (hs₀ : s₀ ∈ S) {τ : ℍ} (hτ : Rel Γ s₀ τ) :
    (∑ s ∈ S, if ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ then m s else 0)
      = m s₀ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : S.filter (fun s => ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ) = {s₀} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hrel⟩
      exact hinj s hs s₀ hs₀ (rel_trans_symm hrel hτ)
    · rintro rfl
      exact ⟨hs₀, hτ⟩
  rw [this, Finset.sum_singleton]

open Classical in
private theorem sum_ite_rel_eq_zero {Γ : Subgroup SL(2, ℤ)} (S : Finset ℍ) (m : ℍ → ℤ) {τ : ℍ}
    (hτ : ∀ s ∈ S, ¬ ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ) :
    (∑ s ∈ S, if ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ then m s else 0)
      = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [ite_eq_right (hτ s hs)]

end Boundary


open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Topology
open Classical in

theorem exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (F : ℍ → ℂ) (k : CuspForm (Γ) 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    ∃ Z : (ℍ × ℍ) →₀ ℤ,
      (∀ τ : ℍ, ∃ n : ℤ,
        meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
          2 * n = (Nat.card (MulAction.stabilizer (Γ) τ) : ℤ) *
            Z.sum (fun e m =>
              (if ∃ γ : Γ, (γ : SL(2, ℤ)) • e.2 = τ then m else 0) -
              (if ∃ γ : Γ, (γ : SL(2, ℤ)) • e.1 = τ then m else 0))) ∧
      ∀ g : CuspForm (Γ) 2,
        (Z.sum fun e m => m • ModularCurve.periodAlongOf Γ e.1 e.2) g +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
            (Γ), UpperHalfPlane.petersson 2 k g τ) = 0 :=
by
  classical
  choose n hn using
    ModularCurve.exists_meromorphicOrderAt_eq_coe_of_tendsto_atImInfty F hF hcusp
  obtain ⟨hinv, hdvd⟩ :=
    ModularCurve.meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf
      Γ hneg F k hF hχ
  obtain ⟨S, hinj, hcov⟩ :=
    ModularCurve.exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex Γ F k hF hχ hcusp
  have hdeg := ModularCurve.sum_meromorphicOrderAt_div_card_stabilizer_eq_zero_of_multiplier_eq_exp_periodOf
    Γ hneg F k hF hχ hcusp S n (fun s _ => hn s) hinj hcov
  obtain ⟨Λ, hΛ, hrec⟩ :=
    ModularCurve.exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp
      Γ hneg F k hF hχ hcusp S n (fun s _ => hn s) hinj hcov
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hΛ
  have hcp : (c.sum fun γ a => a • ModularCurve.periodAlongOf Γ UpperHalfPlane.I
      ((γ : SL(2, ℤ)) • UpperHalfPlane.I)) = Λ := hc
  have hcard : ∀ τ : ℍ,
      (Nat.card (MulAction.stabilizer (Γ) τ) : ℂ) ≠ 0 := fun τ => by
    exact_mod_cast (card_stabilizer_pos τ).ne'
  obtain ⟨m, hm⟩ : ∃ m : ℍ → ℤ, ∀ s,
      (Nat.card (MulAction.stabilizer (Γ) s) : ℤ) * m s = 2 * n s :=
    ⟨fun s => 2 * n s / (Nat.card (MulAction.stabilizer (Γ) s) : ℤ),
      fun s => Int.mul_ediv_cancel' (hdvd s (n s) (hn s))⟩
  have hm_cast : ∀ s, (m s : ℂ) = 2 * (n s : ℂ) /
      (Nat.card (MulAction.stabilizer (Γ) s) : ℂ) := fun s => by
    rw [eq_div_iff (hcard s)]
    have := congrArg (fun z : ℤ => (z : ℂ)) (hm s)
    push_cast at this
    linear_combination this
  have hsum_m : ∑ s ∈ S, m s = 0 := by
    have h : ((∑ s ∈ S, m s : ℤ) : ℂ) = 2 * ∑ s ∈ S, (n s : ℂ) /
        (Nat.card (MulAction.stabilizer (Γ) s) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hm_cast s]
      ring
    rw [hdeg, mul_zero] at h
    exact_mod_cast h
  refine ⟨(∑ s ∈ S, Finsupp.single (UpperHalfPlane.I, s) (m s)) +
      c.sum (fun γ a =>
        Finsupp.single (UpperHalfPlane.I, (γ : SL(2, ℤ)) • UpperHalfPlane.I) a),
    fun τ => ⟨n τ, hn τ, ?_⟩, fun g => ?_⟩
  · rw [sum_chain S m c _ (fun e => by simp) (fun e a b => by split_ifs <;> ring)]
    dsimp only
    have hc0 : (c.sum fun γ a =>
        ((if ∃ γ' : Γ,
            (γ' : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • UpperHalfPlane.I) = τ then a else 0) -
         (if ∃ γ' : Γ,
            (γ' : SL(2, ℤ)) • UpperHalfPlane.I = τ then a else 0))) = 0 := by
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hPQ : (∃ γ' : Γ,
            (γ' : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • UpperHalfPlane.I) = τ) ↔
          ∃ γ' : Γ, (γ' : SL(2, ℤ)) • UpperHalfPlane.I = τ :=
        rel_smul_left_iff γ UpperHalfPlane.I τ
      by_cases hI : ∃ γ' : Γ, (γ' : SL(2, ℤ)) • UpperHalfPlane.I = τ
      · rw [ite_eq_left (hPQ.mpr hI), ite_eq_left hI, sub_self]
      · rw [ite_eq_right (mt hPQ.mp hI), ite_eq_right hI, sub_self]
    have hIsum : (∑ s ∈ S, if ∃ γ' : Γ,
        (γ' : SL(2, ℤ)) • UpperHalfPlane.I = τ then m s else 0) = 0 := by
      by_cases hI : ∃ γ' : Γ, (γ' : SL(2, ℤ)) • UpperHalfPlane.I = τ
      · simp only [ite_eq_left hI]
        exact hsum_m
      · simp only [ite_eq_right hI, Finset.sum_const_zero]
    rw [hc0, add_zero, Finset.sum_sub_distrib, hIsum, sub_zero]
    by_cases hτS : ∃ s ∈ S, ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ
    · obtain ⟨s₀, hs₀, hrel⟩ := hτS
      rw [sum_ite_rel_eq_of_rel S m hinj hs₀ hrel]
      obtain ⟨γ, rfl⟩ := hrel
      have h := hinv γ s₀
      rw [hn, hn] at h
      rw [WithTop.coe_inj.mp h, card_stabilizer_smul γ s₀, hm s₀]
    · have hτ0 : ∀ s ∈ S, ¬ ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ :=
        fun s hs h => hτS ⟨s, hs, h⟩
      have h0 : meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = 0 := by
        by_contra h
        exact hτS (hcov τ h)
      rw [hn τ] at h0
      rw [sum_ite_rel_eq_zero S m hτ0, WithTop.coe_eq_zero.mp h0, mul_zero, mul_zero]
  · rw [sum_chain S m c _ (fun e => by simp) (fun e a b => by rw [add_smul])]
    dsimp only
    have hS : (∑ s ∈ S, m s • ModularCurve.periodAlongOf Γ UpperHalfPlane.I s) g =
        ∑ s ∈ S, (2 * (n s : ℂ) /
          (Nat.card (MulAction.stabilizer (Γ) s) : ℂ)) *
            ModularCurve.periodAlongOf Γ UpperHalfPlane.I s g := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.smul_apply, zsmul_eq_mul, hm_cast]
    rw [hcp, LinearMap.add_apply, hS]
    linear_combination hrec g

end ModularCurve
end

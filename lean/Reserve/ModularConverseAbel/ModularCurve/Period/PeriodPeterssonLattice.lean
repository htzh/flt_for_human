/-
  The period-plus-Petersson functional of a meromorphic function with a period multiplier
  lies in the period lattice.

  Let `Γ ≤ SL(2, ℤ)` have finite index and contain `-1`, `c : ℍ →₀ ℤ` a finitely supported
  integer divisor, `k ∈ S₂(Γ)` a weight-two cusp form, and `F : ℍ → ℂ` meromorphic with
  multiplier `exp (2πi Re (periodOf Γ γ k))` under `Γ`, nonzero cusp limits, and orders
  matching `c`: `2 ord_τ(F) = card (stabilizer Γ τ) · ∑_{τ' ~ τ} c τ'`.  Then the
  functional `g ↦ ∑ τ, c τ · periodAlongOf Γ I τ g + I · ∫ petersson 2 k g` lies in
  `periodLatticeOf Γ`.

  The proof is the pin's: `ChainPeriod` produces a chain `Z` whose boundary at every `τ`
  is the orbifold-weighted divisor of `F` and whose period sum plus Petersson integral
  vanishes; comparing the order data identifies the boundary of the cone `cone c` with
  that of `Z`, the degree-zero lemma for `c` makes the difference `cone c - Z` a closed
  chain, and `PeriodLatticeBoundary` places its period combination in `periodLatticeOf Γ`.

  The shared orbit-indicator engine (`orbInd`, `ite_eq_mul_orbInd`, `qo`,
  `orbInd_eq_one_iff`, `orbInd_eq_ite`, `reps`) is not copied: it is promoted public from
  `PeriodLatticeBoundary.lean` (private → public, no marker needed).  The chain-boundary
  calculus (`bdry`, `ocount`, `cone`, the `reps` summation lemmas and `deg_eq_zero`) is
  the row's own and private here, so the checker diffs only the headline.  The
  finite-stabiliser instance is the tree's scoped
  `ModularCurve.DivisorFunctionOf.finite_stabilizer`.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp.lean
  spec-pin: P2M/Sol/S_ModularCurve_periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.ChainPeriod
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBoundary

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Topology
open scoped ModularCurve.DivisorFunctionOf

namespace ModularCurve
namespace PeriodExpAbelNecessityOf

open ModularCurve.ClosedChainLatticeOf

open Classical

variable {Γ : Subgroup SL(2, ℤ)}

private theorem qo_out (s : Quotient (MulAction.orbitRel Γ ℍ)) : qo Γ s.out = s :=
  Quotient.out_eq s

private theorem sum_reps_orbInd {S : Finset ℍ} {x : ℍ} (hx : x ∈ S) :
    ∑ r ∈ reps Γ S, orbInd Γ r x = 1 := by
  unfold reps
  rw [Finset.sum_image]
  · simp_rw [orbInd_eq_ite, qo_out]
    rw [Finset.sum_ite_eq' (S.image (qo Γ)) (qo Γ x) (fun _ => (1 : ℤ))]
    rw [ite_eq_left (Finset.mem_image_of_mem _ hx)]
  · intro a _ b _ hab
    rw [← qo_out (Γ := Γ) a, ← qo_out (Γ := Γ) b, hab]

private def bdry (Γ : Subgroup SL(2, ℤ)) (Z : (ℍ × ℍ) →₀ ℤ) (τ : ℍ) : ℤ :=
  Z.sum fun e m => m * orbInd Γ τ e.2 - m * orbInd Γ τ e.1

private def ocount (Γ : Subgroup SL(2, ℤ)) (c : ℍ →₀ ℤ) (τ : ℍ) : ℤ :=
  c.sum fun x m => m * orbInd Γ τ x

private theorem bdry_eq (Z : (ℍ × ℍ) →₀ ℤ) (τ : ℍ) :
    Z.sum (fun e m =>
      (if ∃ γ : Γ, (γ : SL(2, ℤ)) • e.2 = τ then m else 0) -
      (if ∃ γ : Γ, (γ : SL(2, ℤ)) • e.1 = τ then m else 0)) = bdry Γ Z τ := by
  unfold bdry
  refine Finsupp.sum_congr fun e _ => ?_
  rw [ite_eq_mul_orbInd, ite_eq_mul_orbInd]

private theorem ocount_eq (c : ℍ →₀ ℤ) (τ : ℍ) :
    c.sum (fun x m => if ∃ γ : Γ, (γ : SL(2, ℤ)) • x = τ then m else 0) =
      ocount Γ c τ := by
  unfold ocount
  exact Finsupp.sum_congr fun x _ => ite_eq_mul_orbInd _ _ _

private def cone (c : ℍ →₀ ℤ) : (ℍ × ℍ) →₀ ℤ :=
  Finsupp.mapDomain (fun τ => (UpperHalfPlane.I, τ)) c

private theorem cone_sum_periodAlong (Γ : Subgroup SL(2, ℤ)) (c : ℍ →₀ ℤ) :
    ((cone c).sum fun e m => m • ModularCurve.periodAlongOf Γ e.1 e.2) =
      c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ := by
  unfold cone
  exact Finsupp.sum_mapDomain_index (h := fun (e : ℍ × ℍ) (m : ℤ) =>
    m • ModularCurve.periodAlongOf Γ e.1 e.2) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)

private theorem bdry_add (Z W : (ℍ × ℍ) →₀ ℤ) (τ : ℍ) :
    bdry Γ (Z + W) τ = bdry Γ Z τ + bdry Γ W τ := by
  unfold bdry
  rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]

private theorem bdry_neg (Z : (ℍ × ℍ) →₀ ℤ) (τ : ℍ) : bdry Γ (-Z) τ = -bdry Γ Z τ := by
  unfold bdry
  rw [Finsupp.sum_neg_index (fun _ => by ring)]
  simp only [neg_mul, Finsupp.sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => by ring

private theorem bdry_sub (Z W : (ℍ × ℍ) →₀ ℤ) (τ : ℍ) :
    bdry Γ (Z - W) τ = bdry Γ Z τ - bdry Γ W τ := by
  rw [sub_eq_add_neg, bdry_add, bdry_neg, ← sub_eq_add_neg]

private theorem bdry_cone (c : ℍ →₀ ℤ) (τ : ℍ) :
    bdry Γ (cone c) τ = ocount Γ c τ - (c.sum fun _ m => m) * orbInd Γ τ UpperHalfPlane.I := by
  unfold bdry cone ocount
  rw [Finsupp.sum_mapDomain_index (fun _ => by ring) (fun _ _ _ => by ring)]
  simp only [Finsupp.sum, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem sum_periodAlong_sub (Γ : Subgroup SL(2, ℤ)) (Z W : (ℍ × ℍ) →₀ ℤ) :
    ((Z - W).sum fun e m => m • ModularCurve.periodAlongOf Γ e.1 e.2) =
      (Z.sum fun e m => m • ModularCurve.periodAlongOf Γ e.1 e.2) -
        W.sum fun e m => m • ModularCurve.periodAlongOf Γ e.1 e.2 := by
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)]

private theorem sum_reps_ocount {S : Finset ℍ} (c : ℍ →₀ ℤ) (hS : c.support ⊆ S) :
    ∑ r ∈ reps Γ S, ocount Γ c r = c.sum fun _ m => m := by
  unfold ocount
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.mul_sum, sum_reps_orbInd (hS hx), mul_one]

private theorem sum_reps_bdry {S : Finset ℍ} (Z : (ℍ × ℍ) →₀ ℤ)
    (h1 : Z.support.image Prod.fst ⊆ S) (h2 : Z.support.image Prod.snd ⊆ S) :
    ∑ r ∈ reps Γ S, bdry Γ Z r = 0 := by
  unfold bdry
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_reps_orbInd (h2 (Finset.mem_image_of_mem _ he)),
    sum_reps_orbInd (h1 (Finset.mem_image_of_mem _ he)), sub_self]

private theorem deg_eq_zero (c : ℍ →₀ ℤ) (Z : (ℍ × ℍ) →₀ ℤ)
    (h : ∀ τ : ℍ, ocount Γ c τ = bdry Γ Z τ) : (c.sum fun _ m => m) = 0 := by
  classical
  set S : Finset ℍ := c.support ∪ (Z.support.image Prod.fst ∪ Z.support.image Prod.snd)
  rw [← sum_reps_ocount (Γ := Γ) (S := S) c Finset.subset_union_left]
  simp_rw [h]
  exact sum_reps_bdry Z (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)

end PeriodExpAbelNecessityOf
end ModularCurve

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Topology
open Classical
open ModularCurve.PeriodExpAbelNecessityOf

theorem ModularCurve.periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (c : UpperHalfPlane →₀ ℤ)
    (F : ℍ → ℂ) (k : CuspForm Γ 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, ∃ n : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
        2 * n = (Nat.card (MulAction.stabilizer Γ τ) : ℤ) *
          c.sum (fun τ' m =>
            if ∃ γ : Γ, (γ : SL(2, ℤ)) • τ' = τ then m else 0)) :
    ∃ Λ ∈ ModularCurve.periodLatticeOf Γ, ∀ g : CuspForm Γ 2,
      (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) g +
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
          UpperHalfPlane.petersson 2 ⇑k ⇑g τ) = Λ g := by
  obtain ⟨Z, hZb, hZ⟩ :=
    ModularCurve.exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp
      Γ hneg F k hF hχ hcusp
  have hcount : ∀ τ : ℍ, ocount Γ c τ = bdry Γ Z τ := by
    intro τ
    obtain ⟨n, hn, hcn⟩ := hord τ
    obtain ⟨n', hn', hZn⟩ := hZb τ
    rw [ocount_eq] at hcn
    rw [bdry_eq] at hZn
    have hnn : n = n' := by
      have := hn.symm.trans hn'
      exact_mod_cast this
    subst hnn
    have hfin : Finite (MulAction.stabilizer Γ τ) := inferInstance
    have hpos : (Nat.card (MulAction.stabilizer Γ τ) : ℤ) ≠ 0 := by
      have : 0 < Nat.card (MulAction.stabilizer Γ τ) := Nat.card_pos
      exact_mod_cast this.ne'
    exact mul_left_cancel₀ hpos (hcn.symm.trans hZn)
  have hdeg : (c.sum fun _ m => m) = 0 :=
    ModularCurve.PeriodExpAbelNecessityOf.deg_eq_zero c Z hcount
  have hclosed : ∀ τ : ℍ, bdry Γ (cone c - Z) τ = 0 := by
    intro τ
    rw [bdry_sub, bdry_cone, hdeg, zero_mul, sub_zero, hcount, sub_self]
  have hmem := ModularCurve.sum_periodAlongOf_mem_periodLatticeOf_of_boundary_eq_zero
    Γ (cone c - Z) (fun τ => by rw [bdry_eq]; exact hclosed τ)
  refine ⟨_, hmem, fun g => ?_⟩
  rw [sum_periodAlong_sub, cone_sum_periodAlong, LinearMap.sub_apply]
  have := hZ g
  linear_combination this

end

/-
  Lifting integral matrices to `SL₂(ℤ)` modulo `N`, isolated in the algebraic layer.

  `exists_coprime_lift` lifts a pair of residues modulo `N` to coprime integers,
  `exists_sl2_int_lift` lifts a determinant-one `2 × 2` matrix over `ZMod N` to
  one over `ℤ`, and `sl2_surj` is the resulting surjectivity of the reduction map
  `SL₂(ℤ) → SL₂(ℤ/N)`.  The proof uses only integer gcd/Bézout arithmetic and
  `ZMod`, and imports nothing from `ModularCurve`; it is the arithmetic engine
  behind both the Borel-quotient bijection and the index computation.

  Moved verbatim from `ModularCurve/Gamma0Index.lean` (the FLT pin's
  `P2M/Sol/S_ModularCurve_Gamma0_index.lean`, promoted from the pin's private
  helpers).  `exists_sl2_int_lift` was already public there; `exists_coprime_lift`
  and `sl2_surj` are promoted here and re-exported under the old `ModularCurve`
  namespace by the compatibility module.
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

open scoped MatrixGroups

namespace Modular.Algebra

section ArithmeticLemmas

private lemma natCast_dvd_int {p : ℕ} {z : ℤ} : (p : ℤ) ∣ z ↔ p ∣ z.natAbs :=
  Int.natCast_dvd

private def primeSel (c d : ℤ) : ℕ :=
  ∏ p ∈ c.natAbs.primeFactors, if p ∣ d.natAbs then 1 else p

private lemma dvd_primeSel {c d : ℤ} {p : ℕ} (hc : c ≠ 0) (hp : p.Prime)
    (hpc : (p : ℤ) ∣ c) (hpd : ¬(p : ℤ) ∣ d) : p ∣ primeSel c d := by
  have hmem : p ∈ c.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, natCast_dvd_int.mp hpc, Int.natAbs_ne_zero.mpr hc⟩
  have h := Finset.dvd_prod_of_mem (fun q : ℕ => if q ∣ d.natAbs then 1 else q) hmem
  simp only [ite_eq_right (fun hcontra => hpd (natCast_dvd_int.mpr hcontra))] at h
  exact h

private lemma not_dvd_primeSel {c d : ℤ} {p : ℕ} (hp : p.Prime) (hpd : (p : ℤ) ∣ d) :
    ¬p ∣ primeSel c d := by
  intro hdvd
  obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.mp hdvd
  by_cases hqd : q ∣ d.natAbs
  · rw [ite_eq_left hqd] at hpq
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpq)
  · rw [ite_eq_right hqd] at hpq
    have hq' : q.Prime := (Nat.mem_primeFactors.mp hq).1
    exact hqd (((Nat.prime_dvd_prime_iff_eq hp hq').mp hpq) ▸ natCast_dvd_int.mp hpd)

theorem exists_coprime_lift (N : ℕ) [NeZero N] {c₀ d₀ : ℤ}
    (H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c₀ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ)) :
    ∃ γ δ : ℤ, Int.gcd γ δ = 1 ∧
      (γ : ZMod N) = (c₀ : ZMod N) ∧ (δ : ZMod N) = (d₀ : ZMod N) := by
  set γ : ℤ := if c₀ = 0 then (N : ℤ) else c₀ with hγ_def
  have hγ0 : γ ≠ 0 := by
    rw [hγ_def]; split
    · exact_mod_cast NeZero.ne N
    · assumption
  have hγc : (γ : ZMod N) = (c₀ : ZMod N) := by
    rw [hγ_def]; split
    · next h => simp [h]
    · rfl
  have Hγ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ γ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ) := by
    intro p pp hpγ hpd
    refine H p pp ?_ hpd
    rw [hγ_def] at hpγ
    by_cases h : c₀ = 0
    · simp [h]
    · rwa [ite_eq_right h] at hpγ
  refine ⟨γ, d₀ + (primeSel γ d₀ : ℤ) * (N : ℤ), ?_, hγc, ?_⟩
  · by_contra hne
    obtain ⟨p, pp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : (p : ℤ) ∣ γ :=
      natCast_dvd_int.mpr (hpdvd.trans (Nat.gcd_dvd_left _ _))
    have h2 : (p : ℤ) ∣ d₀ + (primeSel γ d₀ : ℤ) * (N : ℤ) :=
      natCast_dvd_int.mpr (hpdvd.trans (Nat.gcd_dvd_right _ _))
    by_cases hpd : (p : ℤ) ∣ d₀
    · have h3 : (p : ℤ) ∣ (primeSel γ d₀ : ℤ) * (N : ℤ) := by
        have := h2.sub hpd; rwa [add_sub_cancel_left] at this
      have h3' : p ∣ primeSel γ d₀ * N := by
        have : (p : ℤ) ∣ ((primeSel γ d₀ * N : ℕ) : ℤ) := by push_cast; exact h3
        exact_mod_cast this
      rcases (pp.prime.dvd_mul.mp h3') with h4 | h4
      · exact not_dvd_primeSel pp hpd h4
      · exact Hγ p pp h1 hpd (by exact_mod_cast h4)
    · have h3 : (p : ℤ) ∣ (primeSel γ d₀ : ℤ) :=
        natCast_dvd_int.mpr (dvd_primeSel hγ0 pp h1 hpd)
      refine hpd ?_
      have := h2.sub (h3.mul_right (N : ℤ)); rwa [add_sub_cancel_right] at this
  · push_cast; simp

private def residueSel (m b d : ℤ) : ℕ :=
  ∏ p ∈ d.natAbs.primeFactors, if (p : ℤ) ∣ m ∨ (p : ℤ) ∣ b then 1 else p

private lemma dvd_residueSel {m b c : ℤ} {p : ℕ} (hc : c ≠ 0) (hp : p.Prime)
    (hpc : (p : ℤ) ∣ c) (hpm : ¬(p : ℤ) ∣ m) (hpb : ¬(p : ℤ) ∣ b) :
    p ∣ residueSel m b c := by
  have hmem : p ∈ c.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, natCast_dvd_int.mp hpc, Int.natAbs_ne_zero.mpr hc⟩
  have h := Finset.dvd_prod_of_mem
    (fun q : ℕ => if (q : ℤ) ∣ m ∨ (q : ℤ) ∣ b then 1 else q) hmem
  simpa [residueSel, hpm, hpb] using h

private lemma not_dvd_residueSel {m b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hcond : (p : ℤ) ∣ m ∨ (p : ℤ) ∣ b) :
    ¬p ∣ residueSel m b c := by
  intro hdvd
  obtain ⟨q, hq, hpq⟩ :=
    (Nat.Prime.prime hp).dvd_finsetProd_iff
      (fun q : ℕ => if (q : ℤ) ∣ m ∨ (q : ℤ) ∣ b then 1 else q) |>.mp hdvd
  have hq' : q.Prime := (Nat.mem_primeFactors.mp hq).1
  by_cases hqcond : (q : ℤ) ∣ m ∨ (q : ℤ) ∣ b
  · rw [ite_eq_left hqcond] at hpq
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpq)
  · rw [ite_eq_right hqcond] at hpq
    have hqeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    exact hqcond (hqeq ▸ hcond)

/-- In a residue class modulo `m` one can choose an integer coprime to `d`, provided
no prime divides all three of `b`, `d`, and `m`.  This is the arithmetic step that
turns a primitive Hermite triple into a unimodular row. -/
theorem exists_coprime_residue {m : ℕ} [NeZero m] {b d : ℤ}
    (H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → (p : ℤ) ∣ d → ¬(p : ℤ) ∣ (m : ℤ))
    (hd : d ≠ 0) :
    ∃ y : ℤ, (y : ZMod m) = (-b : ZMod m) ∧ Int.gcd y d = 1 := by
  set t : ℤ := (residueSel (m : ℤ) b d : ℤ) with ht_def
  refine ⟨-b + (m : ℤ) * t, ?_, ?_⟩
  · push_cast
    simp [t]
  · by_contra hne
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hne
    have hpy : (p : ℤ) ∣ (-b + (m : ℤ) * t) :=
      natCast_dvd_int.mpr (hpdiv.trans (Nat.gcd_dvd_left _ _))
    have hpd : (p : ℤ) ∣ d :=
      natCast_dvd_int.mpr (hpdiv.trans (Nat.gcd_dvd_right _ _))
    have hpdabs : p ∣ d.natAbs := natCast_dvd_int.mp hpd
    by_cases hpm : (p : ℤ) ∣ (m : ℤ)
    · have hpb : (p : ℤ) ∣ b := by
        have hmt : (p : ℤ) ∣ (m : ℤ) * t := hpm.mul_right t
        have hb : b = (m : ℤ) * t - (-b + (m : ℤ) * t) := by ring
        rw [hb]
        exact hmt.sub hpy
      exact H p hp hpb hpd hpm
    · by_cases hpb : (p : ℤ) ∣ b
      · have hpt : ¬p ∣ residueSel (m : ℤ) b d :=
          not_dvd_residueSel hp (Or.inr hpb)
        have hptZ : ¬(p : ℤ) ∣ t := fun h => hpt (natCast_dvd_int.mp h)
        have hmt : (p : ℤ) ∣ (m : ℤ) * t := by
          have hmul : (m : ℤ) * t = (-b + (m : ℤ) * t) + b := by ring
          rw [hmul]
          exact hpy.add hpb
        have hmtNat : p ∣ ((m : ℤ) * t).natAbs := natCast_dvd_int.mp hmt
        rw [Int.natAbs_mul] at hmtNat
        rcases hp.prime.dvd_mul.mp hmtNat with hqm | hqt
        · exact hpm (natCast_dvd_int.mpr (by simpa using hqm))
        · exact hptZ (natCast_dvd_int.mpr (by simpa using hqt))
      · have hpt : p ∣ residueSel (m : ℤ) b d :=
          dvd_residueSel (m := (m : ℤ)) (b := b) (c := d) hd hp hpd hpm hpb
        have hptZ : (p : ℤ) ∣ t := natCast_dvd_int.mpr hpt
        have hmt : (p : ℤ) ∣ (m : ℤ) * t := hptZ.mul_left (m : ℤ)
        have hb : b = (m : ℤ) * t - (-b + (m : ℤ) * t) := by ring
        exact hpb (by rw [hb]; exact hmt.sub hpy)

theorem exists_sl2_int_lift {N : ℕ} [NeZero N] {a b c d : ZMod N}
    (h : a * d - b * c = 1) :
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      (α : ZMod N) = a ∧ (β : ZMod N) = b ∧ (γ : ZMod N) = c ∧ (δ : ZMod N) = d := by
  set a₀ : ℤ := ZMod.cast a with ha₀
  set b₀ : ℤ := ZMod.cast b with hb₀
  set c₀ : ℤ := ZMod.cast c with hc₀
  set d₀ : ℤ := ZMod.cast d with hd₀
  have hcasta : ((a₀ : ℤ) : ZMod N) = a := ZMod.intCast_zmod_cast a
  have hcastb : ((b₀ : ℤ) : ZMod N) = b := ZMod.intCast_zmod_cast b
  have hcastc : ((c₀ : ℤ) : ZMod N) = c := ZMod.intCast_zmod_cast c
  have hcastd : ((d₀ : ℤ) : ZMod N) = d := ZMod.intCast_zmod_cast d
  have hdvd : (N : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcasta, hcastb, hcastc, hcastd]
    rw [sub_eq_zero]; exact h
  have H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c₀ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ) := by
    intro p pp hpc hpd hpN
    have hone : (p : ℤ) ∣ 1 := by
      have h1 : (p : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := hpN.trans hdvd
      have h2 : (p : ℤ) ∣ a₀ * d₀ := hpd.mul_left a₀
      have h3 : (p : ℤ) ∣ b₀ * c₀ := hpc.mul_left b₀
      have key : (1 : ℤ) = a₀ * d₀ - b₀ * c₀ - (a₀ * d₀ - b₀ * c₀ - 1) := by ring
      rw [key]; exact (h2.sub h3).sub h1
    exact pp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hone))
  obtain ⟨γ, δ, hγδ, hγ, hδ⟩ := exists_coprime_lift N H
  rw [hcastc] at hγ; rw [hcastd] at hδ
  set α₀ : ℤ := Int.gcdB γ δ with hα₀
  set β₀ : ℤ := -Int.gcdA γ δ with hβ₀
  have hdet₀ : α₀ * δ - β₀ * γ = 1 := by
    have hbez := Int.gcd_eq_gcd_ab γ δ
    rw [hγδ] at hbez; push_cast at hbez
    rw [hα₀, hβ₀]; linear_combination -hbez
  have hdet₀' : (α₀ : ZMod N) * d - (β₀ : ZMod N) * c = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hdet₀
    push_cast at this; rwa [hγ, hδ] at this
  set lam : ZMod N := b * (α₀ : ZMod N) - a * (β₀ : ZMod N) with hlam
  set l : ℤ := ZMod.cast lam with hl
  have hcastl : ((l : ℤ) : ZMod N) = lam := ZMod.intCast_zmod_cast lam
  refine ⟨α₀ + l * γ, β₀ + l * δ, γ, δ, ?_, ?_, ?_, hγ, hδ⟩
  · linear_combination hdet₀
  · push_cast; rw [hcastl, hγ, hlam]
    linear_combination (-(α₀ : ZMod N)) * h + a * hdet₀'
  · push_cast; rw [hcastl, hδ, hlam]
    linear_combination (-(β₀ : ZMod N)) * h + b * hdet₀'

theorem sl2_surj (N : ℕ) [NeZero N] :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) := by
  intro M
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hM := M.prop; rwa [Matrix.det_fin_two] at hM
  obtain ⟨α, β, γ, δ, h1, ha, hb, hc, hd⟩ := exists_sl2_int_lift hdet
  refine ⟨⟨!![α, β; γ, δ], by rw [Matrix.det_fin_two_of]; exact h1⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
      using ‹_›

end ArithmeticLemmas

end Modular.Algebra

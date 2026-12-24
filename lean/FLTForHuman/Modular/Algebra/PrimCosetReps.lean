/-
  Primitive representatives of `Γ₀(N)`-cosets and their projective-line index set.

  `primCosetReps N` is the finite set of Hermite triples `(a, b, d)` with
  `a * d = N`, `b < d` and `gcd a (gcd b d) = 1`.  This module contains the pure
  finite-combinatorics part only: the Finset, its membership characterization,
  its Dedekind-ψ count by `divisorsAntidiagonal`, and the resulting equivalence
  with `ProjectiveLine (ZMod N)`.

  The `cosetConj`/`cosetTwoVarPoly` definitions stay in
  `ModularCurve/Defs/PrimCosetReps.lean` because they depend on `PhiGen` and
  `LaurentSeries`; that module imports this one and re-exports these names under
  the historical `ModularCurve` namespace.

  Nothing here imports `ModularCurve`, so the finite index-set algebra can be
  iterated on without rebuilding the geometric/function-field tree.
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import FLTForHuman.Modular.Algebra.ProjectiveLine
import FLTForHuman.Modular.Algebra.ProjectiveLineCount
import FLTForHuman.NumberTheory.DedekindPsi

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Matrix CongruenceSubgroup Finset
open scoped MatrixGroups

namespace Modular.Algebra

/-- The primitive representatives of the cyclic `N`-isogenies attached to
`Γ₀(N)`: the triples `(a, b, d)` with `a * d = N`, `b < d` and
`gcd a (gcd b d) = 1`. The matrix `[[a, b], [0, d]]` has determinant `N`, so it is
not itself an element of `SL₂(ℤ)`; see the module docstring for the sense in which
these represent `Γ₀(N)`-cosets. -/
def primCosetReps (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.filter
    (fun t => t.1 * t.2.2 = N ∧ t.2.1 < t.2.2 ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1))

theorem mem_primCosetReps {N a b d : ℕ} (hN : N ≠ 0) :
    (a, b, d) ∈ primCosetReps N ↔ a * d = N ∧ b < d ∧ Nat.gcd a (Nat.gcd b d) = 1 := by
  simp only [primCosetReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, had, hbd, hgcd⟩
    exact ⟨had, hbd, hgcd⟩
  · rintro ⟨had, hbd, hgcd⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hN (by simpa using had.symm)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hN (by simpa using had.symm)
    have haN : a ≤ N := had ▸ Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hd0)
    have hdN : d ≤ N := had ▸ Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero ha0)
    exact ⟨⟨by omega, by omega, by omega⟩, had, hbd, hgcd⟩


namespace PrimCosetCount

/-- Local name for the shared Dedekind-`ψ` fibre value (`NumberTheory.dedekindPsiFibre`). -/
private def h (x : ℕ × ℕ) : ℕ := dedekindPsiFibre x

private theorem gcd_rotate (a b d : ℕ) : Nat.gcd a (Nat.gcd b d) = Nat.gcd (Nat.gcd a d) b := by
  rw [Nat.gcd_comm b d, ← Nat.gcd_assoc]

private theorem card_primCosetReps_eq_sum (N : ℕ) (hN : N ≠ 0) :
    (primCosetReps N).card = ∑ x ∈ N.divisorsAntidiagonal, h x := by
  classical
  have hσ : (primCosetReps N).card =
      (N.divisorsAntidiagonal.sigma (fun x => (range x.2).filter (fun b => Nat.Coprime (Nat.gcd x.1 x.2) b))).card := by
    refine Finset.card_nbij' (fun t => ⟨(t.1, t.2.2), t.2.1⟩) (fun s => (s.1.1, s.2, s.1.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, d⟩ ht
      rw [Finset.mem_coe, mem_primCosetReps hN] at ht
      obtain ⟨had, hbd, hgcd⟩ := ht
      rw [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨had, hN⟩, hbd, by rw [Nat.Coprime, ← gcd_rotate]; exact hgcd⟩
    · rintro ⟨⟨a, d⟩, b⟩ hs
      rw [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_range] at hs
      obtain ⟨⟨had, -⟩, hbd, hcop⟩ := hs
      rw [Finset.mem_coe, mem_primCosetReps hN]
      exact ⟨had, hbd, by rw [gcd_rotate]; exact hcop⟩
    · rintro ⟨a, b, d⟩ _
      rfl
    · rintro ⟨⟨a, d⟩, b⟩ _
      rfl
  rw [hσ, Finset.card_sigma]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact card_fibre x.1 x.2

private theorem sum_divisorsAntidiagonal_mul_of_coprime {f : ℕ × ℕ → ℕ}
    (hf : ∀ a₁ d₁ a₂ d₂ : ℕ, Nat.Coprime (a₁ * d₁) (a₂ * d₂) →
      f (a₁ * a₂, d₁ * d₂) = f (a₁, d₁) * f (a₂, d₂))
    {m n : ℕ} (hmn : Nat.Coprime m n) :
    ∑ x ∈ (m * n).divisorsAntidiagonal, f x =
      (∑ x ∈ m.divisorsAntidiagonal, f x) * (∑ x ∈ n.divisorsAntidiagonal, f x) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => (p.1.1 * p.2.1, p.1.2 * p.2.2))
    (fun z => ((Nat.gcd z.1 m, Nat.gcd z.2 m), (Nat.gcd z.1 n, Nat.gcd z.2 n))) ?_ ?_ ?_ ?_ ?_
  ·
    rintro ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩⟩ hp
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨h₁, hm0⟩, ⟨h₂, hn0⟩⟩ := hp
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by rw [← h₁, ← h₂]; ring, Nat.mul_ne_zero hm0 hn0⟩
  ·
    rintro ⟨z₁, z₂⟩ hz
    rw [Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hz, hmn0⟩ := hz
    have hm0 : m ≠ 0 := fun h0 => hmn0 (by rw [h0, zero_mul])
    have hn0 : n ≠ 0 := fun h0 => hmn0 (by rw [h0, mul_zero])
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨?_, hm0⟩, ⟨?_, hn0⟩⟩
    · exact Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hmn hz
    · exact Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hmn.symm (by rw [hz, mul_comm])
  ·
    rintro ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩⟩ hp
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨h₁, hm0⟩, ⟨h₂, hn0⟩⟩ := hp

    have ha₂m : Nat.Coprime a₂ m := Nat.Coprime.coprime_dvd_left (Dvd.intro _ h₂) hmn.symm
    have hd₂m : Nat.Coprime d₂ m := Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ h₂) hmn.symm
    have ha₁n : Nat.Coprime a₁ n := Nat.Coprime.coprime_dvd_left (Dvd.intro _ h₁) hmn
    have hd₁n : Nat.Coprime d₁ n := Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ h₁) hmn
    dsimp only
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel a₁ ha₂m, Nat.gcd_eq_left (Dvd.intro _ h₁)]
    · rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel d₁ hd₂m, Nat.gcd_eq_left (Dvd.intro_left _ h₁)]
    · rw [Nat.Coprime.gcd_mul_left_cancel a₂ ha₁n, Nat.gcd_eq_left (Dvd.intro _ h₂)]
    · rw [Nat.Coprime.gcd_mul_left_cancel d₂ hd₁n, Nat.gcd_eq_left (Dvd.intro_left _ h₂)]
  ·
    rintro ⟨z₁, z₂⟩ hz
    rw [Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hz, hmn0⟩ := hz
    dsimp only
    simp only [Prod.mk.injEq]
    constructor
    · rw [← Nat.Coprime.gcd_mul z₁ hmn, Nat.gcd_eq_left (Dvd.intro _ hz)]
    · rw [← Nat.Coprime.gcd_mul z₂ hmn, Nat.gcd_eq_left (Dvd.intro_left _ hz)]
  ·
    rintro ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩⟩ hp
    rw [Finset.mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨h₁, hm0⟩, ⟨h₂, hn0⟩⟩ := hp
    simp only
    rw [hf a₁ d₁ a₂ d₂ (by rw [h₁, h₂]; exact hmn)]

private theorem h_mul (a₁ d₁ a₂ d₂ : ℕ) (hcop : Nat.Coprime (a₁ * d₁) (a₂ * d₂)) :
    h (a₁ * a₂, d₁ * d₂) = h (a₁, d₁) * h (a₂, d₂) := by
  have ha₁a₂ : Nat.Coprime a₁ a₂ :=
    (Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hcop).coprime_dvd_right (Dvd.intro _ rfl)
  have ha₁d₂ : Nat.Coprime a₁ d₂ :=
    (Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hcop).coprime_dvd_right (Dvd.intro_left _ rfl)
  have hd₁a₂ : Nat.Coprime d₁ a₂ :=
    (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hcop).coprime_dvd_right (Dvd.intro _ rfl)
  have hd₁d₂ : Nat.Coprime d₁ d₂ :=
    (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hcop).coprime_dvd_right (Dvd.intro_left _ rfl)

  have hg : Nat.gcd (a₁ * a₂) (d₁ * d₂) = Nat.gcd a₁ d₁ * Nat.gcd a₂ d₂ := by
    rw [Nat.Coprime.gcd_mul _ hd₁d₂]
    rw [Nat.gcd_comm (a₁ * a₂) d₁, Nat.gcd_comm (a₁ * a₂) d₂,
      Nat.Coprime.gcd_mul _ ha₁a₂, Nat.Coprime.gcd_mul _ ha₁a₂,
      Nat.Coprime.gcd_eq_one hd₁a₂, (Nat.Coprime.gcd_eq_one ha₁d₂.symm), mul_one, one_mul,
      Nat.gcd_comm d₁ a₁, Nat.gcd_comm d₂ a₂]
  have hg₁ : Nat.gcd a₁ d₁ ∣ d₁ := Nat.gcd_dvd_right _ _
  have hg₂ : Nat.gcd a₂ d₂ ∣ d₂ := Nat.gcd_dvd_right _ _
  have hcopg : Nat.Coprime (Nat.gcd a₁ d₁) (Nat.gcd a₂ d₂) :=
    (hd₁d₂.coprime_dvd_left hg₁).coprime_dvd_right hg₂
  simp only [h, dedekindPsiFibre]
  rw [hg, Nat.totient_mul hcopg, ← Nat.div_mul_div_comm hg₁ hg₂]
  ring

private def G : ArithmeticFunction ℕ :=
  ⟨fun n => ∑ x ∈ n.divisorsAntidiagonal, h x, by simp⟩

private theorem G_apply (n : ℕ) : G n = ∑ x ∈ n.divisorsAntidiagonal, h x := rfl

private theorem isMultiplicative_G : G.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [G_apply]
    simp [h, dedekindPsiFibre, Nat.divisorsAntidiagonal_one]
  · intro m n hmn
    rw [G_apply, G_apply, G_apply]
    exact sum_divisorsAntidiagonal_mul_of_coprime h_mul hmn

private theorem h_prime_pow {p : ℕ} (hp : p.Prime) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    h (p ^ i, p ^ j) + p ^ (j - 1) = p ^ j := by
  simp only [h, dedekindPsiFibre]
  rcases le_or_gt i j with hij | hij
  ·
    rw [Nat.gcd_eq_left (Nat.pow_dvd_pow p hij), Nat.pow_div hij hp.pos, Nat.totient_prime_pow hp hi]
    have : p ^ (j - i) * (p ^ (i - 1) * (p - 1)) + p ^ (j - 1) = p ^ j := by
      have e1 : p ^ (j - i) * p ^ (i - 1) = p ^ (j - 1) := by
        rw [← _root_.pow_add]; congr 1; omega
      have hp1 : 1 ≤ p := hp.one_le
      calc p ^ (j - i) * (p ^ (i - 1) * (p - 1)) + p ^ (j - 1)
          = p ^ (j - 1) * (p - 1) + p ^ (j - 1) := by rw [← mul_assoc, e1]
        _ = p ^ (j - 1) * (p - 1 + 1) := by ring
        _ = p ^ (j - 1) * p := by rw [Nat.sub_add_cancel hp1]
        _ = p ^ j := by rw [← pow_succ]; congr 1; omega
    exact this
  ·
    rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p hij.le), Nat.div_self (pow_pos hp.pos j),
      Nat.totient_prime_pow hp hj, one_mul]
    have hp1 : 1 ≤ p := hp.one_le
    calc p ^ (j - 1) * (p - 1) + p ^ (j - 1) = p ^ (j - 1) * (p - 1 + 1) := by ring
      _ = p ^ (j - 1) * p := by rw [Nat.sub_add_cancel hp1]
      _ = p ^ j := by rw [← pow_succ]; congr 1; omega

private theorem h_one_left (d : ℕ) : h (1, d) = d := by
  simp [h, dedekindPsiFibre]

private theorem h_one_right (a : ℕ) : h (a, 1) = 1 := by
  simp [h, dedekindPsiFibre]

private theorem sum_h_prime_pow_partial {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∀ J : ℕ, 1 ≤ J → J ≤ k → ∑ j ∈ range J, h (p ^ (k - j), p ^ j) = p ^ (J - 1) := by
  intro J hJ1 hJk
  induction J with
  | zero => omega
  | succ J ih =>
    rcases Nat.eq_zero_or_pos J with rfl | hJpos
    · simp [h_one_right]
    · rw [Finset.sum_range_succ, ih hJpos (by omega)]
      have := h_prime_pow hp (k - J) J (by omega) hJpos

      have e : J + 1 - 1 = J := by omega
      rw [e]
      omega

private theorem G_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 0 < k) :
    G (p ^ k) = p ^ k + p ^ (k - 1) := by
  rw [G_apply, Nat.sum_divisorsAntidiagonal' (fun a d => h (a, d)), Nat.sum_divisors_prime_pow hp]

  have hterm : ∀ j ∈ range (k + 1), h (p ^ k / p ^ j, p ^ j) = h (p ^ (k - j), p ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.pow_div (by omega) hp.pos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, sum_h_prime_pow_partial hp k k hk le_rfl,
    Nat.sub_self, pow_zero, h_one_left, add_comm]

private theorem G_eq_Psi : G = Psi := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers G isMultiplicative_G
    Psi isMultiplicative_Psi]
  intro p i hp
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, isMultiplicative_G.map_one, isMultiplicative_Psi.map_one]
  · rw [G_prime_pow hp i hi, Psi_apply, _root_.dedekindPsi_prime_pow p i hp hi.ne']

end PrimCosetCount


/-- `(primCosetReps N).card = ψ(N)`: the number of primitive coset
representatives equals the Dedekind psi function. -/
theorem card_primCosetReps_eq_dedekindPsi (N : ℕ) (hN : N ≠ 0) :
    (primCosetReps N).card = dedekindPsi N := by
  rw [PrimCosetCount.card_primCosetReps_eq_sum N hN, ← PrimCosetCount.G_apply,
    PrimCosetCount.G_eq_Psi]
  exact Psi_apply N



/-- The finite type underlying the Finset of primitive coset representatives. -/
abbrev PrimCosetRep (N : ℕ) : Type := ↥(primCosetReps N)

/-- The two count formulas identify the finite index sets: the primitive
coset representatives and the projective line over `ℤ/N` have the same
cardinality, `ψ(N)`.  Transporting along this equality gives a (noncomputable)
equivalence, which is the public index-set bijection used by the counting and
function-field layers.

A concrete formula `(a, b, d) ↦ ⟦(-b, a)⟧` is *not* well-defined on all triples:
for example `(3, 0, 2)` at `N = 6` maps to `(0, 3)`, which is not a unimodular
row modulo `6`.  A constructive description of the bijection is recorded as a
follow-up in `topics/modular/TOPIC-modular-algebra.md`. -/
noncomputable def primCosetRepsEquivProjectiveLine (N : ℕ) [NeZero N] :
    PrimCosetRep N ≃ ProjectiveLine (ZMod N) := by
  classical
  haveI : Fintype (ProjectiveLine (ZMod N)) := Fintype.ofFinite _
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact (card_primCosetReps_eq_dedekindPsi N (NeZero.ne N)).trans
    (card_projectiveLine_zmod N (NeZero.ne N)).symm

@[simp]
theorem card_primCosetReps_eq_card_projectiveLine (N : ℕ) [NeZero N] :
    Nat.card (PrimCosetRep N) = Nat.card (ProjectiveLine (ZMod N)) :=
  Nat.card_congr (primCosetRepsEquivProjectiveLine N)


end Modular.Algebra

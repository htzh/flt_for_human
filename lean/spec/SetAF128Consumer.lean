/-
SET-AF128's consumer zone: the set's rows composed across modules.  Not wired (no statement wire); it
is elaborated by hand:

  cd lean && lake env lean spec/SetAF128Consumer.lean     -- exit 0, no output

Zone 1 — the Tate canonical model, from its two modules: the universal Tate curve satisfies its own
Weierstrass equation (`ModularCurve.tateUniv_equation`), and the Tate point of a non-toric `q`-parameter
satisfies the equation of the base-changed curve (`ModularCurve.nonToricPoint_equation`), stated
together for one non-toric point.  The first is the `ModularCurve` module's content, the second its
consequence for a point; deleting `TateCurve/Equation.lean` breaks the second's proof chain, so the
zone spans the order's two modules.

Zone 2 — the Fricke integrality at one form: order C's row 3 (a power of `N` clears the denominators of
the Fricke slash's `q`-expansion) and row 4 (one non-zero integer does the same) at the *same* form and
the same slash, giving the pair of statements the Eichler–Shimura integrality step consumes — the
power-of-`N` form and the single-multiplier form, which neither row states jointly.
-/
import FLTForHuman.ModularCurve.TateCanonicalModel
import FLTForHuman.ModularCurve.QExpansionIntegrality

set_option autoImplicit false

open MeasureTheory
open scoped NNReal ENNReal ModularForm MatrixGroups

noncomputable section

namespace SetAF128Consumer

/-- Zone 1: the universal Tate curve's equation and its non-toric point's equation, at one point. -/
example (K : Type*) [Field K] [CharZero K] (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j)
    (hjp : j < p) :
    ModularCurve.tateUnivCurve.toAffine.Equation ModularCurve.tateUnivX ModularCurve.tateUnivY ∧
      (ModularCurve.tateBase K p).toAffine.Equation (ModularCurve.nonToricPoint K p c j).1
        (ModularCurve.nonToricPoint K p c j).2 :=
  ⟨ModularCurve.tateUniv_equation,
    ModularCurve.nonToricPoint_equation K p c j hj hjp⟩

/-- Zone 2: the Fricke slash's `q`-expansion at one form — a power of `N` clears the denominators,
and so does a single non-zero integer. -/
example (N : ℕ) [NeZero N] {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) (a : ℕ)
    (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a *
      (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff n))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    ∃ b D : ℕ, D ≠ 0 ∧
      (∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ b *
        (UpperHalfPlane.qExpansion 1 ((⇑f : UpperHalfPlane → ℂ) ∣[k] W)).coeff n)) ∧
      (∀ n : ℕ, IsIntegral ℤ ((D : ℂ) *
        (UpperHalfPlane.qExpansion 1 ((⇑f : UpperHalfPlane → ℂ) ∣[k] W)).coeff n)) := by
  obtain ⟨b, hb⟩ :=
    ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff N f a hf W hW
  obtain ⟨D, hD0, hD⟩ :=
    ModularCurve.exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff N f a hf W hW
  exact ⟨b, D, hD0, hb, hD⟩

end SetAF128Consumer

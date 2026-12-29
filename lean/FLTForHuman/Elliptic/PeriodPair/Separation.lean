/-
  `℘` separates points of `ℂ / Λ` up to sign.

  The pin statement
  (`P2M/Sol/S_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean`,
  43 lines, one declaration) is proved exactly as the pin proves it: the uniformization
  `isUniformization_toPoint` gives additivity of `toPoint` and the kernel identity
  `toPoint z = 0 ↔ z ∈ L.lattice`; on the two points `a`, `b` (both outside the
  lattice) the ODE `derivWeierstrassP_sq` turns `℘ a = ℘ b` into
  `℘' a = ± ℘' b`, and `toPoint` at a non-lattice point is
  `.some (℘ z) (℘' z / 2)`, so the two points agree up to sign.  Nothing new is
  proved: the whole content is the port's `PeriodPair.isUniformization_toPoint`
  (`Elliptic/PeriodPair/Uniformization.lean`) and
  `PeriodPair.discriminant_ne_zero` (`Elliptic/PeriodPair/Discriminant.lean`).

  The headline's statement is taken verbatim from the wrapper
  `Theorems/Thm_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean`
  (https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean),
  which is the `S_` file's `solution` at the pin's name.  The pin's
  `attribute [-simp] PeriodPair.weierstrassCurve_a₆ …` wall is `p2m` plumbing and is
  not transcribed (work order §5).

  **Wiring.**

  spec-pin: Theorems/Thm_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean
  spec-pin: P2M/Sol/S_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean
-/
module

public import FLTForHuman.Elliptic.PeriodPair.Discriminant
public import FLTForHuman.Elliptic.PeriodPair.Uniformization

@[expose] public section

noncomputable section

open scoped PeriodPair UpperHalfPlane

namespace PeriodPair

/-- If two points outside the period lattice have the same `℘`-value, they differ by a
lattice period or by a sign.  Statement verbatim from
`Theorems/Thm_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean`. -/
theorem sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq (L : PeriodPair) {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice) (h : L.weierstrassP a = L.weierstrassP b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have hΔ : L.DiscriminantNeZero := PeriodPair.discriminant_ne_zero L
  obtain ⟨hadd, -, hker⟩ := PeriodPair.isUniformization_toPoint L hΔ

  have hsq : L.derivWeierstrassP a ^ 2 = L.derivWeierstrassP b ^ 2 := by
    rw [L.derivWeierstrassP_sq a ha, L.derivWeierstrassP_sq b hb, h]

  have hneg : ∀ z : ℂ, L.toPoint hΔ (-z) = -L.toPoint hΔ z := by
    intro z
    have h0 := hadd z (-z)
    rw [add_neg_cancel, toPoint_zero] at h0
    exact (neg_eq_of_add_eq_zero_right h0.symm).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hd | hd
  · left
    apply hker
    have hab : L.toPoint hΔ a = L.toPoint hΔ b := by
      rw [L.toPoint_of_notMem hΔ ha, L.toPoint_of_notMem hΔ hb]
      congr 1
      simp [hd]
    rw [sub_eq_add_neg, hadd, hneg, hab, add_neg_cancel]
  · right
    apply hker
    have hab : L.toPoint hΔ a = -L.toPoint hΔ b := by
      rw [L.toPoint_of_notMem hΔ ha, L.toPoint_of_notMem hΔ hb,
        WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      simp [hd, neg_div]
    rw [hadd, hab, neg_add_cancel]

end PeriodPair

end

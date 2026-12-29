/-
  A primitive-`M`-root torsion basis on the Tate curve `tateBase K M`: a
  toric point `A` fixed by the unit twist `qTwist ζ`, a non-toric point `B`,
  both of order `M` and independent over `ℤ / M`, with the twist of `B` equal
  to `A + B`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean`.
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean

  The shared transport/relations/localization prelude lives in
  `TateCurve/PrimitiveRootPrelude.lean`; the pin's single-power `cX` is the
  degree-one case of the prelude's `cX`. The point-addition steps are supplied
  by the ported `ModularCurve.toricPoint_add_nonToricPoint_of_charZero` and the
  ported `qTwist_nonToricPoint_of_pow_eq_one` / `equation_tateBase_nonToricPoint`
  results.

  spec-pin: Theorems/Thm_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean
-/
module

public import FLTForHuman.ModularCurve.TateCurve.PrimitiveRootPrelude
public import FLTForHuman.ModularCurve.TateCurve.NonToricPointAdd
public import FLTForHuman.ModularCurve.TateSlots.CoefficientFormulas
public import FLTForHuman.ModularCurve.TateSlots.SlotCoeff
public import FLTForHuman.ModularCurve.Defs.KatzLevelPCusps
public import FLTForHuman.ModularCurve.Defs.Twist

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open ModularCurve.PrimitiveRoot
open scoped ModularCurve.PrimitiveRoot

namespace ModularCurve

universe u

section Coeff

private theorem coeff_zero_toricPoint_fst (K : Type*) [Field K] (p : ℕ) (a : K) :
    (toricPoint K p a).1.coeff 0 = a / (1 - a) ^ 2 :=
  toricPoint_fst_coeff_zero K p a

private theorem coeff_toricPoint_of_not_dvd (K : Type*) [Field K] (p : ℕ) (a : K) {k : ℤ}
    (hk : ¬ (p : ℤ) ∣ k) :
    (toricPoint K p a).1.coeff k = 0 ∧ (toricPoint K p a).2.coeff k = 0 := by
  rw [toricPoint_fst, toricPoint_snd]
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hk0 : k < 0
  · rw [ite_eq_left hk0, ite_eq_left hk0]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hk0, ite_eq_right hk0, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hkabs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (not_lt.mp hk0)
    have hm0 : k.natAbs ≠ 0 := by
      intro h; apply hk; rw [← hkabs, h]; exact dvd_zero _
    have hpm : ¬ p ∣ k.natAbs := by
      intro h; apply hk; rw [← hkabs]; exact Int.natCast_dvd_natCast.mpr h
    have hsum : ∀ (g : ℕ → K),
        (∑ d ∈ k.natAbs.divisors, if p ∣ d then g d else 0) = 0 := by
      intro g
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [ite_eq_right]
      intro hpd
      exact hpm (dvd_trans hpd (Nat.dvd_of_mem_divisors hd))
    rw [ite_eq_right hm0, ite_eq_right hm0, hsum, hsum]
    simp [hpm]

variable {K : Type*} [CommRing K] (p : ℕ) (c : Kˣ) (j : ℕ)

private theorem coeff_zero_nonToricPoint_fst (hj : 0 < j) (hjp : j < p) :
    (nonToricPoint K p c j).1.coeff 0 = 0 := by
  rw [nonToricPoint_fst]
  rw [PowerSeries.coeff_coe, ite_eq_right (lt_irrefl 0), Int.natAbs_zero,
    coeff_slotSubst_tateUnivX p c j hj hjp 0]
  simp

private theorem coeff_one_nonToricPoint_fst (hj : 0 < j) (hjp : j < p) :
    (nonToricPoint K p c j).1.coeff 1 =
      (if j = 1 then (c : K) else 0) + (if j + 1 = p then ((c⁻¹ : Kˣ) : K) else 0) := by
  rw [nonToricPoint_fst]
  rw [PowerSeries.coeff_coe, ite_eq_right (by norm_num), show (1 : ℤ).natAbs = 1 from rfl,
    coeff_slotSubst_tateUnivX p c j hj hjp 1]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.divisors_zero,
    Finset.sum_empty, Nat.divisors_one, Finset.sum_singleton, zero_add]
  have h1 : ¬ (1 = p * 1 + j * 1) := by omega
  have h2 : ¬ (1 = p * 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  by_cases hj1 : j = 1
  · subst hj1
    by_cases hp : 1 + 1 = p
    · rw [ite_eq_left (dvd_refl 1), ite_eq_left (by omega : 1 + 1 * 1 = p * 1), ite_eq_left rfl,
        ite_eq_left hp]
      simp
    · rw [ite_eq_left (dvd_refl 1), ite_eq_right (by omega : ¬ 1 + 1 * 1 = p * 1),
        ite_eq_left rfl, ite_eq_right hp]
      simp
  · have hnd : ¬ j ∣ 1 := fun h => hj1 (Nat.dvd_one.mp h)
    by_cases hp : j + 1 = p
    · rw [ite_eq_right hnd, ite_eq_left (by omega : 1 + j * 1 = p * 1), ite_eq_right hj1,
        ite_eq_left hp]
      simp
    · rw [ite_eq_right hnd, ite_eq_right (by omega : ¬ 1 + j * 1 = p * 1), ite_eq_right hj1,
        ite_eq_right hp]
      simp

private theorem coeff_one_nonToricPoint_snd (hj : 0 < j) (hjp : j < p) :
    (nonToricPoint K p c j).2.coeff 1 = -(if j + 1 = p then ((c⁻¹ : Kˣ) : K) else 0) := by
  rw [nonToricPoint_snd]
  rw [PowerSeries.coeff_coe, ite_eq_right (by norm_num), show (1 : ℤ).natAbs = 1 from rfl,
    coeff_slotSubst_tateUnivY p c j hj hjp 1]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.divisors_zero,
    Finset.sum_empty, Nat.divisors_one, Finset.sum_singleton, zero_add]
  have h1 : ¬ (1 = p * 1 + j * 1) := by omega
  have h2 : ¬ (1 = p * 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  have hhead : (if j ∣ 1 then (((1 / j).choose 2 : ℕ) : K) * (c : K) ^ (1 / j) else 0) = 0 := by
    split_ifs with h
    · have hj1 : j = 1 := Nat.dvd_one.mp h
      subst hj1
      simp
    · rfl
  rw [hhead]
  by_cases hp : j + 1 = p
  · rw [ite_eq_left (by omega : 1 + j * 1 = p * 1), ite_eq_left hp]
    simp
  · rw [ite_eq_right (by omega : ¬ 1 + j * 1 = p * 1), ite_eq_right hp]
    simp

end Coeff

section Descent

variable (K : Type u) [Field K] {ζ : K} (M : ℕ) [NeZero M]

private theorem coeffMap_nonToricPoint_one (M : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {j : ℕ}
    (hj : 0 < j) (hjM : j < M) :
    coeffMap f (nonToricPoint R M 1 j).1 = (nonToricPoint S M 1 j).1 ∧
    coeffMap f (nonToricPoint R M 1 j).2 = (nonToricPoint S M 1 j).2 := by
  have h1 : Units.map (f : R →* S) 1 = 1 := map_one _
  exact ⟨by rw [CuspTransfer.coeffMap_nonToricPoint_fst f M 1 j hj hjM, h1],
    by rw [CuspTransfer.coeffMap_nonToricPoint_snd f M 1 j hj hjM, h1]⟩

private theorem relations_R_toric (hM : 2 ≤ M) (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    (tateBase (Rz K ζ) M).toAffine.Equation (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).1
        (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).2 ∧
    chordRel (tateBase (Rz K ζ) M)
        (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).1 (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).2
        (nonToricPoint (Rz K ζ) M 1 1).1 (nonToricPoint (Rz K ζ) M 1 1).2
        (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).1
        (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).2 := by
  classical
  let ι : Rz K ζ →+* Fz K ζ := algebraMap (Rz K ζ) (Fz K ζ)
  let ιL : LaurentSeries (Rz K ζ) →+* LaurentSeries (Fz K ζ) := coeffMap ι
  have hιinj : Function.Injective ι := IsFractionRing.injective (Rz K ζ) (Fz K ζ)
  have hιLinj : Function.Injective ιL := coeffMap_injective (f := ι) hιinj
  have hW : (tateBase (Rz K ζ) M).map ιL = tateBase (Fz K ζ) M :=
    CuspTransfer.tateBase_map_coeffMap ι M
  set c : (Rz K ζ)ˣ := cX K hζ0 1 with hcdef
  set c' : (Fz K ζ)ˣ := Units.map (ι : Rz K ζ →* Fz K ζ) c with hc'def
  have h1c : IsUnit (1 - (c : Rz K ζ)) := by
    rw [hcdef]; exact isUnit_one_sub_cX K hζ0 (n := 1) (by rwa [pow_one])
  have hc1 : (c : Rz K ζ) ≠ 1 := by
    rw [hcdef]; exact cX_ne_one K hζ0 (n := 1) (by rwa [pow_one])
  have hc'1 : (c' : Fz K ζ) ≠ 1 := by
    intro h; apply hc1
    rw [hc'def, Units.coe_map, MonoidHom.coe_coe] at h
    exact hιinj (h.trans (map_one ι).symm)
  have h1M : 1 < M := by omega

  have hxA : ιL (tateToricPoint (Rz K ζ) M c).1 = (toricPoint (Fz K ζ) M (c' : Fz K ζ)).1 := by
    rw [coeffMap_tateToricPoint_fst ι M c h1c, tateToricPoint_eq_toricPoint]
  have hyA : ιL (tateToricPoint (Rz K ζ) M c).2 = (toricPoint (Fz K ζ) M (c' : Fz K ζ)).2 := by
    rw [coeffMap_tateToricPoint_snd ι M c h1c, tateToricPoint_eq_toricPoint]
  have hxN : ∀ u : (Rz K ζ)ˣ, ιL (nonToricPoint (Rz K ζ) M u 1).1
      = (nonToricPoint (Fz K ζ) M (Units.map (ι : Rz K ζ →* Fz K ζ) u) 1).1 := fun u =>
    CuspTransfer.coeffMap_nonToricPoint_fst ι M u 1 one_pos h1M
  have hyN : ∀ u : (Rz K ζ)ˣ, ιL (nonToricPoint (Rz K ζ) M u 1).2
      = (nonToricPoint (Fz K ζ) M (Units.map (ι : Rz K ζ →* Fz K ζ) u) 1).2 := fun u =>
    CuspTransfer.coeffMap_nonToricPoint_snd ι M u 1 one_pos h1M
  have hmap1 : Units.map (ι : Rz K ζ →* Fz K ζ) 1 = 1 := map_one _
  have hmapc : Units.map (ι : Rz K ζ →* Fz K ζ) (cX K hζ0 1 * 1) = c' * 1 := by
    rw [map_mul, hmap1, hc'def]

  obtain ⟨hAF, hBF, hCF, hsum⟩ :=
    (ModularCurve.toricPoint_add_nonToricPoint_of_charZero (Fz K ζ) M).1 c' 1 1 hc'1 one_pos h1M
  refine ⟨?_, ?_⟩
  ·
    have h : ((tateBase (Rz K ζ) M).map ιL).toAffine.Equation
        (ιL (tateToricPoint (Rz K ζ) M c).1) (ιL (tateToricPoint (Rz K ζ) M c).2) := by
      rw [hW, hxA, hyA]; exact hAF.left
    exact (map_equation _ hιLinj _ _).mp h
  ·
    have hc'0 : (c' : Fz K ζ) ≠ 0 := c'.ne_zero
    have hxneF : (toricPoint (Fz K ζ) M (c' : Fz K ζ)).1 ≠ (nonToricPoint (Fz K ζ) M 1 1).1 := by
      intro h
      have h0 := congrArg (fun s : LaurentSeries (Fz K ζ) => s.coeff 0) h
      simp only [coeff_zero_toricPoint_fst,
        coeff_zero_nonToricPoint_fst M 1 1 one_pos h1M] at h0
      have h1 : (1 - (c' : Fz K ζ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hc'1))
      exact hc'0 ((div_eq_zero_iff.mp h0).resolve_right h1)
    have h : chordRel ((tateBase (Rz K ζ) M).map ιL) (ιL (tateToricPoint (Rz K ζ) M c).1)
        (ιL (tateToricPoint (Rz K ζ) M c).2) (ιL (nonToricPoint (Rz K ζ) M 1 1).1)
        (ιL (nonToricPoint (Rz K ζ) M 1 1).2) (ιL (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).1)
        (ιL (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).2) := by
      rw [hW, hxA, hyA, hxN, hyN, hxN, hyN, hmap1, hmapc]
      exact chordRel_of_add_eq hsum hxneF
    exact chordRel_of_map ιL _ hιLinj h

private theorem relations_R_line {k : ℕ} (hk : 1 ≤ k) (hkM : 1 + k < M) :
    (2 ≤ k → chordRel (tateBase (Rz K ζ) M)
        (nonToricPoint (Rz K ζ) M 1 1).1 (nonToricPoint (Rz K ζ) M 1 1).2
        (nonToricPoint (Rz K ζ) M 1 k).1 (nonToricPoint (Rz K ζ) M 1 k).2
        (nonToricPoint (Rz K ζ) M 1 (1 + k)).1 (nonToricPoint (Rz K ζ) M 1 (1 + k)).2) ∧
    (k = 1 → dblRel (tateBase (Rz K ζ) M)
        (nonToricPoint (Rz K ζ) M 1 1).1 (nonToricPoint (Rz K ζ) M 1 1).2
        (nonToricPoint (Rz K ζ) M 1 (1 + k)).1 (nonToricPoint (Rz K ζ) M 1 (1 + k)).2) := by
  classical
  let ι : Rz K ζ →+* Fz K ζ := algebraMap (Rz K ζ) (Fz K ζ)
  let ιL : LaurentSeries (Rz K ζ) →+* LaurentSeries (Fz K ζ) := coeffMap ι
  have hιinj : Function.Injective ι := IsFractionRing.injective (Rz K ζ) (Fz K ζ)
  have hιLinj : Function.Injective ιL := coeffMap_injective (f := ι) hιinj
  have hW : (tateBase (Rz K ζ) M).map ιL = tateBase (Fz K ζ) M :=
    CuspTransfer.tateBase_map_coeffMap ι M
  have hxN : ∀ {j : ℕ}, 0 < j → j < M → ιL (nonToricPoint (Rz K ζ) M 1 j).1
      = (nonToricPoint (Fz K ζ) M 1 j).1 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M ι (R := Rz K ζ) (S := Fz K ζ) hj hjM).1
  have hyN : ∀ {j : ℕ}, 0 < j → j < M → ιL (nonToricPoint (Rz K ζ) M 1 j).2
      = (nonToricPoint (Fz K ζ) M 1 j).2 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M ι (R := Rz K ζ) (S := Fz K ζ) hj hjM).2
  have h1M : 1 < M := by omega
  have hkM' : k < M := by omega

  obtain ⟨hBF, hBkF, hCF, hsum⟩ :=
    (ModularCurve.toricPoint_add_nonToricPoint_of_charZero (Fz K ζ) M).2.1 1 1 1 k one_pos
      (by omega) hkM
  rw [show ((1 : (Fz K ζ)ˣ) * 1) = 1 from mul_one 1] at hCF
  have hsum' : (Point.some (nonToricPoint (Fz K ζ) M 1 1).1 (nonToricPoint (Fz K ζ) M 1 1).2 hBF :
      (tateBase (Fz K ζ) M).toAffine.Point)
      + Point.some (nonToricPoint (Fz K ζ) M 1 k).1 (nonToricPoint (Fz K ζ) M 1 k).2 hBkF
      = Point.some (nonToricPoint (Fz K ζ) M 1 (1 + k)).1 (nonToricPoint (Fz K ζ) M 1 (1 + k)).2
        hCF := by
    rw [hsum]; exact point_some_congr (by rw [mul_one]) (by rw [mul_one]) _ _
  refine ⟨fun hk2 => ?_, fun hk1 => ?_⟩
  ·
    have hxneF : (nonToricPoint (Fz K ζ) M 1 1).1 ≠ (nonToricPoint (Fz K ζ) M 1 k).1 := by
      intro h
      have h0 := congrArg (fun s : LaurentSeries (Fz K ζ) => s.coeff 1) h
      simp only [coeff_one_nonToricPoint_fst M 1 1 one_pos h1M,
        coeff_one_nonToricPoint_fst M 1 k (by omega) hkM', ite_eq_right (show ¬ 1 + 1 = M by omega),
        ite_eq_right (show ¬ k = 1 by omega), ite_eq_right (show ¬ k + 1 = M by omega), add_zero,
        Units.val_one] at h0
      exact one_ne_zero h0
    have h : chordRel ((tateBase (Rz K ζ) M).map ιL) (ιL (nonToricPoint (Rz K ζ) M 1 1).1)
        (ιL (nonToricPoint (Rz K ζ) M 1 1).2) (ιL (nonToricPoint (Rz K ζ) M 1 k).1)
        (ιL (nonToricPoint (Rz K ζ) M 1 k).2) (ιL (nonToricPoint (Rz K ζ) M 1 (1 + k)).1)
        (ιL (nonToricPoint (Rz K ζ) M 1 (1 + k)).2) := by
      rw [hW, hxN one_pos h1M, hyN one_pos h1M, hxN (by omega) hkM', hyN (by omega) hkM',
        hxN (by omega) hkM, hyN (by omega) hkM]
      exact chordRel_of_add_eq hsum' hxneF
    exact chordRel_of_map ιL _ hιLinj h
  ·
    subst hk1
    have hsum'' : (Point.some (nonToricPoint (Fz K ζ) M 1 1).1 (nonToricPoint (Fz K ζ) M 1 1).2 hBF :
        (tateBase (Fz K ζ) M).toAffine.Point)
        + Point.some (nonToricPoint (Fz K ζ) M 1 1).1 (nonToricPoint (Fz K ζ) M 1 1).2 hBF
        = Point.some (nonToricPoint (Fz K ζ) M 1 (1 + 1)).1 (nonToricPoint (Fz K ζ) M 1 (1 + 1)).2
          hCF := hsum'
    have h : dblRel ((tateBase (Rz K ζ) M).map ιL) (ιL (nonToricPoint (Rz K ζ) M 1 1).1)
        (ιL (nonToricPoint (Rz K ζ) M 1 1).2) (ιL (nonToricPoint (Rz K ζ) M 1 (1 + 1)).1)
        (ιL (nonToricPoint (Rz K ζ) M 1 (1 + 1)).2) := by
      rw [hW, hxN one_pos h1M, hyN one_pos h1M, hxN (by omega) hkM, hyN (by omega) hkM]
      exact dblRel_of_add_self_eq hsum''
    exact dblRel_of_map ιL _ hιLinj h

private theorem relations_R_inv (hM : 2 ≤ M) :
    negRel (tateBase (Rz K ζ) M) (nonToricPoint (Rz K ζ) M 1 1).1 (nonToricPoint (Rz K ζ) M 1 1).2
      (nonToricPoint (Rz K ζ) M 1 (M - 1)).1 (nonToricPoint (Rz K ζ) M 1 (M - 1)).2 := by
  classical
  let ι : Rz K ζ →+* Fz K ζ := algebraMap (Rz K ζ) (Fz K ζ)
  let ιL : LaurentSeries (Rz K ζ) →+* LaurentSeries (Fz K ζ) := coeffMap ι
  have hιinj : Function.Injective ι := IsFractionRing.injective (Rz K ζ) (Fz K ζ)
  have hιLinj : Function.Injective ιL := coeffMap_injective (f := ι) hιinj
  have hW : (tateBase (Rz K ζ) M).map ιL = tateBase (Fz K ζ) M :=
    CuspTransfer.tateBase_map_coeffMap ι M
  have h1M : 1 < M := by omega
  have hxN : ∀ {j : ℕ}, 0 < j → j < M → ιL (nonToricPoint (Rz K ζ) M 1 j).1
      = (nonToricPoint (Fz K ζ) M 1 j).1 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M ι (R := Rz K ζ) (S := Fz K ζ) hj hjM).1
  have hyN : ∀ {j : ℕ}, 0 < j → j < M → ιL (nonToricPoint (Rz K ζ) M 1 j).2
      = (nonToricPoint (Fz K ζ) M 1 j).2 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M ι (R := Rz K ζ) (S := Fz K ζ) hj hjM).2

  obtain ⟨hBF, hB'F, hsum⟩ :=
    (ModularCurve.toricPoint_add_nonToricPoint_of_charZero (Fz K ζ) M).2.2 1 1 one_pos h1M
  have hB'F' : (tateBase (Fz K ζ) M).toAffine.Nonsingular (nonToricPoint (Fz K ζ) M 1 (M - 1)).1
      (nonToricPoint (Fz K ζ) M 1 (M - 1)).2 := by simpa only [inv_one] using hB'F
  have hsum' : (Point.some (nonToricPoint (Fz K ζ) M 1 1).1 (nonToricPoint (Fz K ζ) M 1 1).2 hBF :
      (tateBase (Fz K ζ) M).toAffine.Point)
      + Point.some (nonToricPoint (Fz K ζ) M 1 (M - 1)).1 (nonToricPoint (Fz K ζ) M 1 (M - 1)).2 hB'F'
      = 0 := by
    rw [← hsum]; congr 1
  have h : negRel ((tateBase (Rz K ζ) M).map ιL) (ιL (nonToricPoint (Rz K ζ) M 1 1).1)
      (ιL (nonToricPoint (Rz K ζ) M 1 1).2) (ιL (nonToricPoint (Rz K ζ) M 1 (M - 1)).1)
      (ιL (nonToricPoint (Rz K ζ) M 1 (M - 1)).2) := by
    rw [hW, hxN one_pos h1M, hyN one_pos h1M, hxN (by omega) (by omega), hyN (by omega) (by omega)]
    exact negRel_of_add_eq_zero hsum'
  exact negRel_of_map ιL _ hιLinj h

private theorem relations_K_toric (hM : 2 ≤ M) (ζu : Kˣ) (hζu : (ζu : K) = ζ) (hζ1 : ζ ≠ 1) :
    (tateBase K M).toAffine.Equation (toricPoint K M ζ).1 (toricPoint K M ζ).2 ∧
    chordRel (tateBase K M) (toricPoint K M ζ).1 (toricPoint K M ζ).2
      (nonToricPoint K M 1 1).1 (nonToricPoint K M 1 1).2
      (nonToricPoint K M ζu 1).1 (nonToricPoint K M ζu 1).2 := by
  have hζ0 : ζ ≠ 0 := by rw [← hζu]; exact ζu.ne_zero
  let σ : Rz K ζ →+* K := spec K ζ
  let σL : LaurentSeries (Rz K ζ) →+* LaurentSeries K := coeffMap σ
  have hW : (tateBase (Rz K ζ) M).map σL = tateBase K M :=
    CuspTransfer.tateBase_map_coeffMap σ M
  have h1M : 1 < M := by omega
  have hmapc : Units.map (σ : Rz K ζ →* K) (cX K hζ0 1) = ζu := by
    ext; rw [Units.coe_map, MonoidHom.coe_coe, spec_cX K hζ0 1, pow_one, hζu]
  have hmapc1 : Units.map (σ : Rz K ζ →* K) (cX K hζ0 1 * 1) = ζu := by rw [mul_one, hmapc]
  have h1c : IsUnit (1 - ((cX K hζ0 1 : (Rz K ζ)ˣ) : Rz K ζ)) :=
    isUnit_one_sub_cX K hζ0 (n := 1) (by rwa [pow_one])
  have hxA : σL (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).1 = (toricPoint K M ζ).1 := by
    rw [show σL (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).1 = _ from
      coeffMap_tateToricPoint_fst σ M _ h1c, hmapc,
      tateToricPoint_eq_toricPoint, hζu]
  have hyA : σL (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).2 = (toricPoint K M ζ).2 := by
    rw [show σL (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).2 = _ from
      coeffMap_tateToricPoint_snd σ M _ h1c, hmapc,
      tateToricPoint_eq_toricPoint, hζu]
  obtain ⟨hxB, hyB⟩ := coeffMap_nonToricPoint_one M σ (R := Rz K ζ) (S := K) one_pos h1M
  have hxC : σL (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).1 = (nonToricPoint K M ζu 1).1 := by
    rw [show σL (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).1 = _ from
      CuspTransfer.coeffMap_nonToricPoint_fst σ M _ 1 one_pos h1M, hmapc1]
  have hyC : σL (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).2 = (nonToricPoint K M ζu 1).2 := by
    rw [show σL (nonToricPoint (Rz K ζ) M (cX K hζ0 1 * 1) 1).2 = _ from
      CuspTransfer.coeffMap_nonToricPoint_snd σ M _ 1 one_pos h1M, hmapc1]
  obtain ⟨heq, hchord⟩ := relations_R_toric K M hM hζ0 hζ1
  refine ⟨?_, ?_⟩
  · have h : ((tateBase (Rz K ζ) M).map σL).toAffine.Equation
        (σL (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).1)
        (σL (tateToricPoint (Rz K ζ) M (cX K hζ0 1)).2) :=
      heq.map σL
    rw [hW, hxA, hyA] at h
    exact h
  · have h := chordRel_map σL _ hchord
    rw [hW, hxA, hyA, hxB, hyB, hxC, hyC] at h
    exact h

private theorem relations_K_line {k : ℕ} (hk : 1 ≤ k) (hkM : 1 + k < M) :
    (2 ≤ k → chordRel (tateBase K M) (nonToricPoint K M 1 1).1 (nonToricPoint K M 1 1).2
        (nonToricPoint K M 1 k).1 (nonToricPoint K M 1 k).2
        (nonToricPoint K M 1 (1 + k)).1 (nonToricPoint K M 1 (1 + k)).2) ∧
    (k = 1 → dblRel (tateBase K M) (nonToricPoint K M 1 1).1 (nonToricPoint K M 1 1).2
        (nonToricPoint K M 1 (1 + k)).1 (nonToricPoint K M 1 (1 + k)).2) := by
  let σ : Rz K (0 : K) →+* K := spec K 0
  let σL : LaurentSeries (Rz K (0 : K)) →+* LaurentSeries K := coeffMap σ
  have hW : (tateBase (Rz K (0 : K)) M).map σL = tateBase K M :=
    CuspTransfer.tateBase_map_coeffMap σ M
  have hxN : ∀ {j : ℕ}, 0 < j → j < M → σL (nonToricPoint (Rz K (0 : K)) M 1 j).1
      = (nonToricPoint K M 1 j).1 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M σ (R := Rz K (0 : K)) (S := K) hj hjM).1
  have hyN : ∀ {j : ℕ}, 0 < j → j < M → σL (nonToricPoint (Rz K (0 : K)) M 1 j).2
      = (nonToricPoint K M 1 j).2 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M σ (R := Rz K (0 : K)) (S := K) hj hjM).2
  have h1M : 1 < M := by omega
  have hkM' : k < M := by omega
  obtain ⟨hchord, hdbl⟩ := relations_R_line K M (ζ := (0 : K)) hk hkM
  refine ⟨fun hk2 => ?_, fun hk1 => ?_⟩
  · have h := chordRel_map σL _ (hchord hk2)
    rw [hW, hxN one_pos h1M, hyN one_pos h1M, hxN (by omega) hkM', hyN (by omega) hkM',
      hxN (by omega) hkM, hyN (by omega) hkM] at h
    exact h
  · have h := dblRel_map σL _ (hdbl hk1)
    rw [hW, hxN one_pos h1M, hyN one_pos h1M, hxN (by omega) hkM, hyN (by omega) hkM] at h
    exact h

private theorem relations_K_inv (hM : 2 ≤ M) :
    negRel (tateBase K M) (nonToricPoint K M 1 1).1 (nonToricPoint K M 1 1).2
      (nonToricPoint K M 1 (M - 1)).1 (nonToricPoint K M 1 (M - 1)).2 := by
  let σ : Rz K (0 : K) →+* K := spec K 0
  let σL : LaurentSeries (Rz K (0 : K)) →+* LaurentSeries K := coeffMap σ
  have hW : (tateBase (Rz K (0 : K)) M).map σL = tateBase K M :=
    CuspTransfer.tateBase_map_coeffMap σ M
  have hxN : ∀ {j : ℕ}, 0 < j → j < M → σL (nonToricPoint (Rz K (0 : K)) M 1 j).1
      = (nonToricPoint K M 1 j).1 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M σ (R := Rz K (0 : K)) (S := K) hj hjM).1
  have hyN : ∀ {j : ℕ}, 0 < j → j < M → σL (nonToricPoint (Rz K (0 : K)) M 1 j).2
      = (nonToricPoint K M 1 j).2 := fun {j} hj hjM =>
    (coeffMap_nonToricPoint_one M σ (R := Rz K (0 : K)) (S := K) hj hjM).2
  have h1M : 1 < M := by omega
  have h := negRel_map σL _ (relations_R_inv K M (ζ := (0 : K)) hM)
  rw [hW, hxN one_pos h1M, hyN one_pos h1M, hxN (by omega) (by omega),
    hyN (by omega) (by omega)] at h
  exact h

end Descent

section Assembly

variable (K : Type u) [Field K] [DecidableEq (LaurentSeries K)] (M : ℕ) [NeZero M]

omit [DecidableEq (LaurentSeries K)] [NeZero M] in
private theorem qTwist_eq_self_of_coeff (ζ : Kˣ) (hζM : ζ ^ M = 1) (f : LaurentSeries K)
    (hf : ∀ k : ℤ, ¬ (M : ℤ) ∣ k → f.coeff k = 0) : qTwist ζ f = f := by
  ext k
  rw [qTwist_coeff]
  by_cases hk : (M : ℤ) ∣ k
  · obtain ⟨t, rfl⟩ := hk
    rw [zpow_mul, zpow_natCast, hζM, one_zpow, Units.val_one, one_mul]
  · rw [hf k hk, mul_zero]

theorem exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot
    (hM : 2 ≤ M) (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) M) :
    ∃ (xA yA xB yB : LaurentSeries K)
      (hA : (tateBase K M).toAffine.Nonsingular xA yA)
      (hB : (tateBase K M).toAffine.Nonsingular xB yB)
      (hB' : (tateBase K M).toAffine.Nonsingular (qTwist ζ xB) (qTwist ζ yB)),
      M • (Point.some xA yA hA) = 0 ∧ M • (Point.some xB yB hB) = 0 ∧
      (∀ a b : ℤ, a • Point.some xA yA hA + b • Point.some xB yB hB = 0 →
        (M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) ∧
      qTwist ζ xA = xA ∧ qTwist ζ yA = yA ∧
      Point.some (qTwist ζ xB) (qTwist ζ yB) hB' = Point.some xA yA hA + Point.some xB yB hB := by

  set E : WeierstrassCurve (LaurentSeries K) := tateBase K M with hEdef
  set z : K := (ζ : K) with hz
  have hM0 : M ≠ 0 := by omega
  have h1M : 1 < M := by omega
  have hz0 : z ≠ 0 := ζ.ne_zero
  have hpow : ∀ {n : ℕ}, z ^ n = 1 ↔ M ∣ n := fun {n} => hζ.pow_eq_one_iff_dvd n
  have hz1 : z ≠ 1 := by
    intro h; have h2 : M ∣ 1 := hpow.mp (by rw [pow_one, h]); exact absurd (Nat.le_of_dvd one_pos h2) (by omega)
  have hζM : ζ ^ M = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hζ.pow_eq_one)
  have hMK : NeZero ((M : ℕ) : K) := hζ.neZero'

  set xA : LaurentSeries K := (toricPoint K M z).1 with hxA
  set yA : LaurentSeries K := (toricPoint K M z).2 with hyA
  set xN : ℕ → LaurentSeries K := fun k => (nonToricPoint K M 1 k).1 with hxN
  set yN : ℕ → LaurentSeries K := fun k => (nonToricPoint K M 1 k).2 with hyN
  set xC : LaurentSeries K := (nonToricPoint K M ζ 1).1 with hxC
  set yC : LaurentSeries K := (nonToricPoint K M ζ 1).2 with hyC

  obtain ⟨heqA, hchordA⟩ := relations_K_toric K M hM ζ rfl hz1
  have hA : E.toAffine.Nonsingular xA yA := equation_iff_nonsingular.mp heqA
  have hN : ∀ {k : ℕ}, 0 < k → k < M → E.toAffine.Nonsingular (xN k) (yN k) := fun {k} hk hkM =>
    equation_iff_nonsingular.mp (equation_tateBase_nonToricPoint K M 1 k hk hkM)
  have hB : E.toAffine.Nonsingular (xN 1) (yN 1) := hN one_pos h1M
  have hC : E.toAffine.Nonsingular xC yC :=
    equation_iff_nonsingular.mp (equation_tateBase_nonToricPoint K M ζ 1 one_pos h1M)

  have htwB : qTwist ζ (xN 1) = xC ∧ qTwist ζ (yN 1) = yC := by
    have h := qTwist_nonToricPoint_of_pow_eq_one K M ζ hζM 1 1 one_pos h1M
    rw [pow_one, one_mul] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hB' : E.toAffine.Nonsingular (qTwist ζ (xN 1)) (qTwist ζ (yN 1)) := by
    rw [htwB.1, htwB.2]; exact hC
  have hfixA : qTwist ζ xA = xA ∧ qTwist ζ yA = yA :=
    ⟨qTwist_eq_self_of_coeff K M ζ hζM xA fun k hk => (coeff_toricPoint_of_not_dvd K M z hk).1,
     qTwist_eq_self_of_coeff K M ζ hζM yA fun k hk => (coeff_toricPoint_of_not_dvd K M z hk).2⟩

  set A : E.toAffine.Point := Point.some xA yA hA with hAdef
  set B : E.toAffine.Point := Point.some (xN 1) (yN 1) hB with hBdef
  set C' : E.toAffine.Point := Point.some (qTwist ζ (xN 1)) (qTwist ζ (yN 1)) hB' with hC'def

  have hxAB : xA ≠ xN 1 := by
    intro h
    have h0 := congrArg (fun s : LaurentSeries K => s.coeff 0) h
    simp only [hxA, hxN, coeff_zero_toricPoint_fst,
      coeff_zero_nonToricPoint_fst M 1 1 one_pos h1M] at h0
    have h1 : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hz1))
    exact hz0 ((div_eq_zero_iff.mp h0).resolve_right h1)
  have hAB : A + B = C' := by
    rw [hAdef, hBdef, hC'def, add_eq_of_chordRel hchordA hxAB hA hB hC]
    exact point_some_congr htwB.1.symm htwB.2.symm _ _

  have hEmap : E.map (qTwist ζ) = E :=
    tateBase_map_qTwist M ζ hζM
  let τ : E.toAffine.Point →+ E.toAffine.Point := mapPt E E (qTwist ζ) (qTwist_injective ζ) hEmap
  have hτsome : ∀ (x y : LaurentSeries K) (h : E.toAffine.Nonsingular x y),
      ∃ h', τ (Point.some x y h) = Point.some (qTwist ζ x) (qTwist ζ y) h' :=
    fun x y h => ⟨_, rfl⟩
  have hτA : τ A = A := by
    obtain ⟨h', e⟩ := hτsome xA yA hA
    rw [hAdef, e]; exact point_some_congr hfixA.1 hfixA.2 _ _
  have hτB : τ B = A + B := by
    obtain ⟨h', e⟩ := hτsome (xN 1) (yN 1) hB
    rw [hAB, hBdef, e]
  have hiter : ∀ k : ℕ, (τ^[k]) B = k • A + B := by
    intro k
    induction k with
    | zero => rw [Function.iterate_zero_apply, zero_nsmul, zero_add]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, hτA, hτB, succ_nsmul]; abel
  have hτpow : ∀ k : ℕ, ∃ h', (τ^[k]) B
      = Point.some (qTwist (ζ ^ k) (xN 1)) (qTwist (ζ ^ k) (yN 1)) h' := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, qTwist_one_apply, qTwist_one_apply]; exact hB, ?_⟩
      rw [Function.iterate_zero_apply, hBdef]
      exact point_some_congr (by rw [pow_zero, qTwist_one_apply]) (by rw [pow_zero, qTwist_one_apply]) _ _
    | succ k ih =>
      obtain ⟨h', e⟩ := ih
      obtain ⟨h'', e'⟩ := hτsome _ _ h'
      refine ⟨by rw [pow_succ', ← qTwist_qTwist, ← qTwist_qTwist]; exact h'', ?_⟩
      rw [Function.iterate_succ_apply', e, e']
      exact point_some_congr (by rw [qTwist_qTwist, pow_succ']) (by rw [qTwist_qTwist, pow_succ']) _ _

  have hMA : M • A = 0 := by
    have h1 := hiter M
    obtain ⟨h', h2⟩ := hτpow M
    rw [h2] at h1
    have h3 : (Point.some (qTwist (ζ ^ M) (xN 1)) (qTwist (ζ ^ M) (yN 1)) h' : E.toAffine.Point) = B :=
      by rw [hBdef]; exact point_some_congr (by rw [hζM, qTwist_one_apply]) (by rw [hζM, qTwist_one_apply]) _ _
    rw [h3] at h1
    exact (add_eq_right.mp h1.symm)

  have hκ : (xN 1).coeff 1 ≠ 0 := by
    rw [hxN]
    show (nonToricPoint K M 1 1).1.coeff 1 ≠ 0
    rw [coeff_one_nonToricPoint_fst M 1 1 one_pos h1M, ite_eq_left rfl, Units.val_one, inv_one, Units.val_one]
    by_cases h2 : 1 + 1 = M
    · rw [ite_eq_left h2, one_add_one_eq_two]
      have hM2 : ((M : ℕ) : K) ≠ 0 := hMK.ne
      rw [← h2] at hM2
      push_cast at hM2
      exact hM2
    · rw [ite_eq_right h2, add_zero]; exact one_ne_zero
  have hordA_nat : ∀ n : ℕ, n < M → n • A = 0 → n = 0 := by
    intro n hn h0
    have h1 := hiter n
    obtain ⟨h', h2⟩ := hτpow n
    rw [h0, zero_add, h2, hBdef] at h1
    have hx : qTwist (ζ ^ n) (xN 1) = xN 1 := (Point.some.inj h1).1
    have hc := congrArg (fun s : LaurentSeries K => s.coeff 1) hx
    simp only [qTwist_coeff, zpow_one] at hc
    have hzn : ((ζ ^ n : Kˣ) : K) = 1 := by
      have := mul_right_cancel₀ hκ (hc.trans (one_mul _).symm)
      exact this
    rw [Units.val_pow_eq_pow_val] at hzn
    have hdvd : M ∣ n := hpow.mp hzn
    rcases Nat.eq_zero_or_pos n with h | h
    · exact h
    · exact absurd (Nat.le_of_dvd h hdvd) (by omega)
  have hordA : ∀ c : ℤ, c • A = 0 → (M : ℤ) ∣ c := by
    intro c hc
    have hMpos : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
    have hdecomp : c = M * (c / M) + c % M := (Int.mul_ediv_add_emod c M).symm
    have hlt : c % M < M := Int.emod_lt_of_pos c hMpos
    have hnn : 0 ≤ c % M := Int.emod_nonneg c (by exact_mod_cast hM0)
    set n : ℕ := (c % M).toNat with hn
    have hn' : (n : ℤ) = c % M := Int.toNat_of_nonneg hnn
    have hnM : n < M := by omega
    have hsm : n • A = 0 := by
      have h1 : c • A = (c / M) • ((M : ℤ) • A) + (c % M) • A := by
        conv_lhs => rw [hdecomp]
        rw [add_zsmul, mul_comm, mul_zsmul]
      rw [natCast_zsmul, hMA, zsmul_zero, zero_add, ← hn', natCast_zsmul] at h1
      rw [← h1]; exact hc
    have hn0 := hordA_nat n hnM hsm
    have hmod : c % M = 0 := by rw [← hn', hn0, Nat.cast_zero]
    exact Int.dvd_of_emod_eq_zero hmod

  have hneg2 : ∀ (x y : LaurentSeries K), E.toAffine.negY x y = -y - x := by
    intro x y; rw [negY, hEdef, tateBase_a₁, tateBase_a₃]; ring
  have hchordB : ∀ {k : ℕ} (hk2 : 2 ≤ k) (hkM : 1 + k < M),
      B + Point.some (xN k) (yN k) (hN (by omega) (by omega))
        = Point.some (xN (1 + k)) (yN (1 + k)) (hN (by omega) hkM) := by
    intro k hk2 hkM
    obtain ⟨hc, -⟩ := relations_K_line K M (by omega) hkM
    have hxne : xN 1 ≠ xN k := by
      intro h
      have h0 := congrArg (fun s : LaurentSeries K => s.coeff 1) h
      simp only [hxN, coeff_one_nonToricPoint_fst M 1 1 one_pos h1M,
        coeff_one_nonToricPoint_fst M 1 k (by omega) (by omega : k < M),
        ite_eq_right (show ¬ 1 + 1 = M by omega), ite_eq_right (show ¬ k = 1 by omega),
        ite_eq_right (show ¬ k + 1 = M by omega), add_zero, Units.val_one] at h0
      exact one_ne_zero h0
    rw [hBdef]
    exact add_eq_of_chordRel (hc hk2) hxne _ _ _
  have hdblB : ∀ (h3 : 1 + 1 < M),
      B + B = Point.some (xN (1 + 1)) (yN (1 + 1)) (hN (by omega) h3) := by
    intro h3
    obtain ⟨-, hd⟩ := relations_K_line K M (k := 1) le_rfl h3
    rw [hBdef]
    refine add_eq_of_dblRel (hd rfl) ?_ _ _
    intro hy
    rw [hneg2] at hy
    have h0 := congrArg (fun s : LaurentSeries K => s.coeff 1) hy
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_neg,
      coeff_one_nonToricPoint_fst M 1 1 one_pos h1M, coeff_one_nonToricPoint_snd M 1 1 one_pos h1M,
      ite_eq_right (show ¬ 1 + 1 = M by omega), add_zero, neg_zero, Units.val_one] at h0
    norm_num at h0
  have hinvB : B + Point.some (xN (M - 1)) (yN (M - 1)) (hN (by omega) (by omega)) = 0 := by
    obtain ⟨hx, hy⟩ := relations_K_inv K M hM
    rw [hBdef]
    refine Point.add_of_Y_eq hx.symm ?_
    show (nonToricPoint K M 1 1).2 = (tateBase K M).toAffine.negY (nonToricPoint K M 1 (M - 1)).1
      (nonToricPoint K M 1 (M - 1)).2
    rw [hx, hy, negY_negY]
  have hladder : ∀ k : ℕ, ∀ (hk : 1 ≤ k) (hkM : k < M),
      k • B = Point.some (xN k) (yN k) (hN (by omega) hkM) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hkM
      rcases Nat.lt_or_ge k 1 with hk0 | hk1
      · have hk0' : k = 0 := by omega
        subst hk0'
        rw [one_nsmul, hBdef]
      · rw [succ_nsmul, ih hk1 (by omega)]
        by_cases hk1' : k = 1
        · subst hk1'
          rw [show (Point.some (xN 1) (yN 1) (hN (by omega) (by omega : 1 < M)) : E.toAffine.Point) = B
            from by rw [hBdef]]
          exact hdblB (by omega)
        · rw [add_comm]
          have h := hchordB (k := k) (by omega) (by omega)
          rw [h]
          exact point_some_congr (by rw [add_comm]) (by rw [add_comm]) _ _
  have hMB : M • B = 0 := by
    have h : M = (M - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [succ_nsmul, hladder (M - 1) (by omega) (by omega)]
    rw [add_comm]; exact hinvB

  have hindep : ∀ a b : ℤ, a • A + b • B = 0 → (M : ℤ) ∣ a ∧ (M : ℤ) ∣ b := by
    intro a b hab
    have h1 : τ (a • A + b • B) = 0 := by rw [hab, map_zero]
    rw [map_add, map_zsmul, map_zsmul, hτA, hτB, zsmul_add] at h1
    have hbA : b • A = 0 := by
      have h2 : a • A + (b • A + b • B) = (a • A + b • B) + b • A := by abel
      rw [h2, hab, zero_add] at h1
      exact h1
    have hb : (M : ℤ) ∣ b := hordA b hbA
    have hbB : b • B = 0 := by
      obtain ⟨t, rfl⟩ := hb
      rw [mul_comm, mul_zsmul, natCast_zsmul, hMB, zsmul_zero]
    have haA : a • A = 0 := by rwa [hbB, add_zero] at hab
    exact ⟨hordA a haA, hb⟩
  refine ⟨xA, yA, xN 1, yN 1, hA, hB, hB', hMA, hMB, hindep, hfixA.1, hfixA.2, hAB.symm⟩

end Assembly

end ModularCurve

end

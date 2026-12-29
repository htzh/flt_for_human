/-
  Existence of a primitive-`M`-root torsion point on the Tate curve
  `tateLaurent K` base changed to `L`: there is a point `P` of exact order `M`
  whose non-zero multiples are the toric points `n ↦ toricPoint K 1 (ζ ^ n)`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean`.
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean

  The shared transport/relations/localization prelude lives in
  `TateCurve/PrimitiveRootPrelude.lean`. The point-addition step is supplied
  by the ported `ModularCurve.toricPoint_add_toricPoint_of_charZero`, and the
  toric-point coefficient formulas by the ported `toricPoint_*_coeff_*`
  results in `TateSlots/CoefficientFormulas.lean`.

  spec-pin: Theorems/Thm_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean
-/
module

public import FLTForHuman.ModularCurve.TateCurve.PrimitiveRootPrelude
public import FLTForHuman.ModularCurve.TateCurve.ToricPointAdd

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open ModularCurve.PrimitiveRoot
open scoped ModularCurve.PrimitiveRoot

namespace ModularCurve

universe u v

section Toric

variable (K : Type u) [Field K] {ζ : K}

private theorem coeff_zero_toricPoint_fst (a : K) :
    (toricPoint K 1 a).1.coeff 0 = a / (1 - a) ^ 2 :=
  toricPoint_fst_coeff_zero K 1 a

private theorem coeff_zero_toricPoint_snd (a : K) :
    (toricPoint K 1 a).2.coeff 0 = a ^ 2 / (1 - a) ^ 3 :=
  toricPoint_snd_coeff_zero K 1 a

private theorem coeffMap_spec_toric_fst (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    coeffMap (spec K ζ) (tateToricPoint (Rz K ζ) 1 (cX K hζ0 n)).1 = (toricPoint K 1 (ζ ^ n)).1 := by
  rw [coeffMap_tateToricPoint_fst _ 1 _ (isUnit_one_sub_cX K hζ0 hn), map_spec_cX,
    tateToricPoint_eq_toricPoint, Units.val_mk0]

private theorem coeffMap_spec_toric_snd (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    coeffMap (spec K ζ) (tateToricPoint (Rz K ζ) 1 (cX K hζ0 n)).2 = (toricPoint K 1 (ζ ^ n)).2 := by
  rw [coeffMap_tateToricPoint_snd _ 1 _ (isUnit_one_sub_cX K hζ0 hn), map_spec_cX,
    tateToricPoint_eq_toricPoint, Units.val_mk0]

private theorem coeffMap_spec_toric_inv_fst (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    coeffMap (spec K ζ) (tateToricPoint (Rz K ζ) 1 (cX K hζ0 n)⁻¹).1
      = (toricPoint K 1 (ζ ^ n)⁻¹).1 := by
  rw [coeffMap_tateToricPoint_fst _ 1 _ (isUnit_one_sub_cX_inv K hζ0 hn), map_spec_cX_inv,
    tateToricPoint_eq_toricPoint, Units.val_mk0]

private theorem coeffMap_spec_toric_inv_snd (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    coeffMap (spec K ζ) (tateToricPoint (Rz K ζ) 1 (cX K hζ0 n)⁻¹).2
      = (toricPoint K 1 (ζ ^ n)⁻¹).2 := by
  rw [coeffMap_tateToricPoint_snd _ 1 _ (isUnit_one_sub_cX_inv K hζ0 hn), map_spec_cX_inv,
    tateToricPoint_eq_toricPoint, Units.val_mk0]

private theorem coeffMap_frac_toric_fst (c : (Rz K ζ)ˣ) (h1 : IsUnit (1 - (c : Rz K ζ))) :
    coeffMap (algebraMap (Rz K ζ) (Fz K ζ)) (tateToricPoint (Rz K ζ) 1 c).1
      = (toricPoint (Fz K ζ) 1 (algebraMap (Rz K ζ) (Fz K ζ) c)).1 := by
  rw [coeffMap_tateToricPoint_fst _ 1 _ h1, tateToricPoint_eq_toricPoint, Units.coe_map,
    MonoidHom.coe_coe]

private theorem coeffMap_frac_toric_snd (c : (Rz K ζ)ˣ) (h1 : IsUnit (1 - (c : Rz K ζ))) :
    coeffMap (algebraMap (Rz K ζ) (Fz K ζ)) (tateToricPoint (Rz K ζ) 1 c).2
      = (toricPoint (Fz K ζ) 1 (algebraMap (Rz K ζ) (Fz K ζ) c)).2 := by
  rw [coeffMap_tateToricPoint_snd _ 1 _ h1, tateToricPoint_eq_toricPoint, Units.coe_map,
    MonoidHom.coe_coe]

private theorem relations_R_one (c : (Rz K ζ)ˣ) (h1c : IsUnit (1 - (c : Rz K ζ)))
    (h1ci : IsUnit (1 - ((c⁻¹ : (Rz K ζ)ˣ) : Rz K ζ))) (hc1 : (c : Rz K ζ) ≠ 1) :
    (tateLaurent (Rz K ζ)).toAffine.Equation (tateToricPoint (Rz K ζ) 1 c).1
        (tateToricPoint (Rz K ζ) 1 c).2 ∧
    negRel (tateLaurent (Rz K ζ)) (tateToricPoint (Rz K ζ) 1 c).1 (tateToricPoint (Rz K ζ) 1 c).2
        (tateToricPoint (Rz K ζ) 1 c⁻¹).1 (tateToricPoint (Rz K ζ) 1 c⁻¹).2 := by
  classical
  let ι : Rz K ζ →+* Fz K ζ := algebraMap (Rz K ζ) (Fz K ζ)
  let ιL : LaurentSeries (Rz K ζ) →+* LaurentSeries (Fz K ζ) := coeffMap ι
  have hιinj : Function.Injective ι := IsFractionRing.injective (Rz K ζ) (Fz K ζ)
  have hιLinj : Function.Injective ιL := coeffMap_injective (f := ι) hιinj
  have hW : (tateLaurent (Rz K ζ)).map ιL = tateLaurent (Fz K ζ) := tateLaurent_map ι
  have hne0 : ∀ u : (Rz K ζ)ˣ, ι u ≠ 0 := fun u => (map_ne_zero_iff ι hιinj).mpr u.ne_zero
  have hne1 : ∀ {u : (Rz K ζ)ˣ}, (u : Rz K ζ) ≠ 1 → ι u ≠ 1 := fun hu h =>
    hu (hιinj (h.trans (map_one ι).symm))
  have hci1 : ((c⁻¹ : (Rz K ζ)ˣ) : Rz K ζ) ≠ 1 := by
    intro h; apply hc1
    have h2 : c⁻¹ = 1 := Units.ext h
    rw [← inv_inv c, h2, inv_one, Units.val_one]
  have hx : ∀ (u : (Rz K ζ)ˣ), IsUnit (1 - (u : Rz K ζ)) →
      ιL (tateToricPoint (Rz K ζ) 1 u).1 = (toricPoint (Fz K ζ) 1 (ι u)).1 := fun u hu =>
    coeffMap_frac_toric_fst K u hu
  have hy : ∀ (u : (Rz K ζ)ˣ), IsUnit (1 - (u : Rz K ζ)) →
      ιL (tateToricPoint (Rz K ζ) 1 u).2 = (toricPoint (Fz K ζ) 1 (ι u)).2 := fun u hu =>
    coeffMap_frac_toric_snd K u hu
  have hιinv : ι c * ι ((c⁻¹ : (Rz K ζ)ˣ) : Rz K ζ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]

  obtain ⟨hcF, hciF, hinv, -⟩ := ModularCurve.toricPoint_add_toricPoint_of_charZero (Fz K ζ) (ι c)
    (ι ((c⁻¹ : (Rz K ζ)ˣ) : Rz K ζ)) (hne0 c) (hne0 c⁻¹) (hne1 hc1) (hne1 hci1)
  refine ⟨?_, ?_⟩
  ·
    have h : ((tateLaurent (Rz K ζ)).map ιL).toAffine.Equation (ιL (tateToricPoint (Rz K ζ) 1 c).1)
        (ιL (tateToricPoint (Rz K ζ) 1 c).2) := by
      rw [hW, hx c h1c, hy c h1c]; exact hcF.left
    exact (map_equation _ hιLinj _ _).mp h
  ·
    have h : negRel ((tateLaurent (Rz K ζ)).map ιL) (ιL (tateToricPoint (Rz K ζ) 1 c).1)
        (ιL (tateToricPoint (Rz K ζ) 1 c).2) (ιL (tateToricPoint (Rz K ζ) 1 c⁻¹).1)
        (ιL (tateToricPoint (Rz K ζ) 1 c⁻¹).2) := by
      rw [hW, hx c h1c, hy c h1c, hx c⁻¹ h1ci, hy c⁻¹ h1ci]
      exact negRel_of_add_eq_zero (hinv hιinv)
    exact negRel_of_map ιL _ hιLinj h

private theorem relations_R_two (c d : (Rz K ζ)ˣ) (h1c : IsUnit (1 - (c : Rz K ζ)))
    (h1d : IsUnit (1 - (d : Rz K ζ))) (h1cd : IsUnit (1 - ((c * d : (Rz K ζ)ˣ) : Rz K ζ)))
    (hc1 : (c : Rz K ζ) ≠ 1) (hd1 : (d : Rz K ζ) ≠ 1) (hcd1 : ((c * d : (Rz K ζ)ˣ) : Rz K ζ) ≠ 1) :
    ((tateToricPoint (Rz K ζ) 1 c).1 ≠ (tateToricPoint (Rz K ζ) 1 d).1 →
      chordRel (tateLaurent (Rz K ζ)) (tateToricPoint (Rz K ζ) 1 c).1 (tateToricPoint (Rz K ζ) 1 c).2
        (tateToricPoint (Rz K ζ) 1 d).1 (tateToricPoint (Rz K ζ) 1 d).2
        (tateToricPoint (Rz K ζ) 1 (c * d)).1 (tateToricPoint (Rz K ζ) 1 (c * d)).2) ∧
    (c = d →
      dblRel (tateLaurent (Rz K ζ)) (tateToricPoint (Rz K ζ) 1 c).1 (tateToricPoint (Rz K ζ) 1 c).2
        (tateToricPoint (Rz K ζ) 1 (c * d)).1 (tateToricPoint (Rz K ζ) 1 (c * d)).2) := by
  classical
  let ι : Rz K ζ →+* Fz K ζ := algebraMap (Rz K ζ) (Fz K ζ)
  let ιL : LaurentSeries (Rz K ζ) →+* LaurentSeries (Fz K ζ) := coeffMap ι
  have hιinj : Function.Injective ι := IsFractionRing.injective (Rz K ζ) (Fz K ζ)
  have hιLinj : Function.Injective ιL := coeffMap_injective (f := ι) hιinj
  have hW : (tateLaurent (Rz K ζ)).map ιL = tateLaurent (Fz K ζ) := tateLaurent_map ι
  have hne0 : ∀ u : (Rz K ζ)ˣ, ι u ≠ 0 := fun u => (map_ne_zero_iff ι hιinj).mpr u.ne_zero
  have hne1 : ∀ {u : (Rz K ζ)ˣ}, (u : Rz K ζ) ≠ 1 → ι u ≠ 1 := fun hu h =>
    hu (hιinj (h.trans (map_one ι).symm))
  have hx : ∀ (u : (Rz K ζ)ˣ), IsUnit (1 - (u : Rz K ζ)) →
      ιL (tateToricPoint (Rz K ζ) 1 u).1 = (toricPoint (Fz K ζ) 1 (ι u)).1 := fun u hu =>
    coeffMap_frac_toric_fst K u hu
  have hy : ∀ (u : (Rz K ζ)ˣ), IsUnit (1 - (u : Rz K ζ)) →
      ιL (tateToricPoint (Rz K ζ) 1 u).2 = (toricPoint (Fz K ζ) 1 (ι u)).2 := fun u hu =>
    coeffMap_frac_toric_snd K u hu
  have hιmul : ι c * ι d = ι ((c * d : (Rz K ζ)ˣ) : Rz K ζ) := by rw [Units.val_mul, map_mul]

  obtain ⟨hcF, hdF, -, hmul⟩ := ModularCurve.toricPoint_add_toricPoint_of_charZero (Fz K ζ) (ι c)
    (ι d) (hne0 c) (hne0 d) (hne1 hc1) (hne1 hd1)
  have hcd : ι c * ι d ≠ 1 := by rw [hιmul]; exact hne1 hcd1
  obtain ⟨hcdF, hsum⟩ := hmul hcd
  refine ⟨?_, ?_⟩
  ·
    intro hxne
    have hxneF : (toricPoint (Fz K ζ) 1 (ι c)).1 ≠ (toricPoint (Fz K ζ) 1 (ι d)).1 := by
      rw [← hx c h1c, ← hx d h1d]; exact fun h => hxne (hιLinj h)
    have h : chordRel ((tateLaurent (Rz K ζ)).map ιL) (ιL (tateToricPoint (Rz K ζ) 1 c).1)
        (ιL (tateToricPoint (Rz K ζ) 1 c).2) (ιL (tateToricPoint (Rz K ζ) 1 d).1)
        (ιL (tateToricPoint (Rz K ζ) 1 d).2) (ιL (tateToricPoint (Rz K ζ) 1 (c * d)).1)
        (ιL (tateToricPoint (Rz K ζ) 1 (c * d)).2) := by
      rw [hW, hx c h1c, hy c h1c, hx d h1d, hy d h1d, hx (c * d) h1cd, hy (c * d) h1cd, ← hιmul]
      exact chordRel_of_add_eq hsum hxneF
    exact chordRel_of_map ιL _ hιLinj h
  ·
    intro hcd'
    subst hcd'
    have h : dblRel ((tateLaurent (Rz K ζ)).map ιL) (ιL (tateToricPoint (Rz K ζ) 1 c).1)
        (ιL (tateToricPoint (Rz K ζ) 1 c).2) (ιL (tateToricPoint (Rz K ζ) 1 (c * c)).1)
        (ιL (tateToricPoint (Rz K ζ) 1 (c * c)).2) := by
      rw [hW, hx c h1c, hy c h1c, hx (c * c) h1cd, hy (c * c) h1cd, ← hιmul]
      exact dblRel_of_add_self_eq hsum
    exact dblRel_of_map ιL _ hιLinj h

private theorem relations_K_one (hζ0 : ζ ≠ 0) {a : ℕ} (ha : ζ ^ a ≠ 1) :
    (tateLaurent K).toAffine.Equation (toricPoint K 1 (ζ ^ a)).1 (toricPoint K 1 (ζ ^ a)).2 ∧
    negRel (tateLaurent K) (toricPoint K 1 (ζ ^ a)).1 (toricPoint K 1 (ζ ^ a)).2
        (toricPoint K 1 (ζ ^ a)⁻¹).1 (toricPoint K 1 (ζ ^ a)⁻¹).2 := by
  let σL : LaurentSeries (Rz K ζ) →+* LaurentSeries K := coeffMap (spec K ζ)
  have hW : (tateLaurent (Rz K ζ)).map σL = tateLaurent K := tateLaurent_map (spec K ζ)
  obtain ⟨heq, hneg⟩ := relations_R_one K (cX K hζ0 a) (isUnit_one_sub_cX K hζ0 ha)
    (isUnit_one_sub_cX_inv K hζ0 ha) (cX_ne_one K hζ0 ha)
  have hxa : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).1 = (toricPoint K 1 (ζ ^ a)).1 :=
    coeffMap_spec_toric_fst K hζ0 ha
  have hya : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).2 = (toricPoint K 1 (ζ ^ a)).2 :=
    coeffMap_spec_toric_snd K hζ0 ha
  have hxai : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)⁻¹).1 = (toricPoint K 1 (ζ ^ a)⁻¹).1 :=
    coeffMap_spec_toric_inv_fst K hζ0 ha
  have hyai : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)⁻¹).2 = (toricPoint K 1 (ζ ^ a)⁻¹).2 :=
    coeffMap_spec_toric_inv_snd K hζ0 ha
  refine ⟨?_, ?_⟩
  · have h : ((tateLaurent (Rz K ζ)).map σL).toAffine.Equation
        (σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).1)
        (σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).2) := heq.map σL
    rw [hW, hxa, hya] at h
    exact h
  · have h := negRel_map σL _ hneg
    rw [hW, hxa, hya, hxai, hyai] at h
    exact h

private theorem relations_K_two (hζ0 : ζ ≠ 0) {a b : ℕ} (ha : ζ ^ a ≠ 1) (hb : ζ ^ b ≠ 1)
    (hab : ζ ^ (a + b) ≠ 1) :
    ((toricPoint K 1 (ζ ^ a)).1 ≠ (toricPoint K 1 (ζ ^ b)).1 →
      chordRel (tateLaurent K) (toricPoint K 1 (ζ ^ a)).1 (toricPoint K 1 (ζ ^ a)).2
        (toricPoint K 1 (ζ ^ b)).1 (toricPoint K 1 (ζ ^ b)).2
        (toricPoint K 1 (ζ ^ (a + b))).1 (toricPoint K 1 (ζ ^ (a + b))).2) ∧
    (a = b →
      dblRel (tateLaurent K) (toricPoint K 1 (ζ ^ a)).1 (toricPoint K 1 (ζ ^ a)).2
        (toricPoint K 1 (ζ ^ (a + b))).1 (toricPoint K 1 (ζ ^ (a + b))).2) := by
  let σL : LaurentSeries (Rz K ζ) →+* LaurentSeries K := coeffMap (spec K ζ)
  have hW : (tateLaurent (Rz K ζ)).map σL = tateLaurent K := tateLaurent_map (spec K ζ)
  have hcd : cX K hζ0 a * cX K hζ0 b = cX K hζ0 (a + b) := cX_mul K hζ0 a b
  have h1c := isUnit_one_sub_cX K hζ0 ha
  have h1d := isUnit_one_sub_cX K hζ0 hb
  have h1cd : IsUnit (1 - ((cX K hζ0 a * cX K hζ0 b : (Rz K ζ)ˣ) : Rz K ζ)) := by
    rw [hcd]; exact isUnit_one_sub_cX K hζ0 hab
  have hc1 := cX_ne_one K hζ0 ha
  have hd1 := cX_ne_one K hζ0 hb
  have hcd1 : ((cX K hζ0 a * cX K hζ0 b : (Rz K ζ)ˣ) : Rz K ζ) ≠ 1 := by
    rw [hcd]; exact cX_ne_one K hζ0 hab
  obtain ⟨hchord, hdbl⟩ := relations_R_two K (cX K hζ0 a) (cX K hζ0 b) h1c h1d h1cd hc1 hd1 hcd1

  have hxa : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).1 = (toricPoint K 1 (ζ ^ a)).1 :=
    coeffMap_spec_toric_fst K hζ0 ha
  have hya : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).2 = (toricPoint K 1 (ζ ^ a)).2 :=
    coeffMap_spec_toric_snd K hζ0 ha
  have hxb : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 b)).1 = (toricPoint K 1 (ζ ^ b)).1 :=
    coeffMap_spec_toric_fst K hζ0 hb
  have hyb : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 b)).2 = (toricPoint K 1 (ζ ^ b)).2 :=
    coeffMap_spec_toric_snd K hζ0 hb
  have hxab : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a * cX K hζ0 b)).1
      = (toricPoint K 1 (ζ ^ (a + b))).1 := by
    rw [hcd]; exact coeffMap_spec_toric_fst K hζ0 hab
  have hyab : σL (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a * cX K hζ0 b)).2
      = (toricPoint K 1 (ζ ^ (a + b))).2 := by
    rw [hcd]; exact coeffMap_spec_toric_snd K hζ0 hab
  refine ⟨?_, ?_⟩
  · intro hxne
    have hxneR : (tateToricPoint (Rz K ζ) 1 (cX K hζ0 a)).1
        ≠ (tateToricPoint (Rz K ζ) 1 (cX K hζ0 b)).1 := by
      intro h; apply hxne; rw [← hxa, ← hxb, h]
    have h := chordRel_map σL _ (hchord hxneR)
    rw [hW, hxa, hya, hxb, hyb, hxab, hyab] at h
    exact h
  · intro habeq
    subst habeq
    have h := dblRel_map σL _ (hdbl rfl)
    rw [hW, hxa, hya, hxab, hyab] at h
    exact h

private theorem toricPoint_fst_ne {a b : K} (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (hab1 : a * b ≠ 1) :
    (toricPoint K 1 a).1 ≠ (toricPoint K 1 b).1 := by
  intro h
  have h0 := congrArg (fun s : LaurentSeries K => s.coeff 0) h
  simp only [coeff_zero_toricPoint_fst] at h0
  have h1a : (1 - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ha1))
  have h1b : (1 - b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hb1))
  rw [div_eq_div_iff h1a h1b] at h0
  have key : (a - b) * (1 - a * b) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp key with h2 | h2
  · exact hab (sub_eq_zero.mp h2)
  · exact hab1 (sub_eq_zero.mp h2).symm

private theorem two_mul_snd_add_fst_ne_zero {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ^ 2 ≠ 1) :
    2 * (toricPoint K 1 a).2 + (toricPoint K 1 a).1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun s : LaurentSeries K => s.coeff 0) h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at h0
  rw [show ((2 : LaurentSeries K) * (toricPoint K 1 a).2).coeff 0 = 2 * (toricPoint K 1 a).2.coeff 0 by
    rw [show (2 : LaurentSeries K) = HahnSeries.C (2 : K) by rw [map_ofNat], HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul]] at h0
  rw [coeff_zero_toricPoint_fst, coeff_zero_toricPoint_snd] at h0
  have h1 : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  rw [mul_div_assoc', div_add_div _ _ (pow_ne_zero 3 h1) (pow_ne_zero 2 h1), div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · have key : (1 - a) ^ 2 * (a * (1 + a)) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp key with h2 | h2
    · exact pow_ne_zero 2 h1 h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact ha0 h3
      · apply ha2
        have : a = -1 := by linear_combination h3
        rw [this]; norm_num
  · exact mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 2 h1) h0

private theorem tateLaurent_a₁ : (tateLaurent K).a₁ = 1 := by
  simp [tateLaurent, tatePowerSeries]

private theorem tateLaurent_a₃ : (tateLaurent K).a₃ = 0 := by
  simp [tateLaurent, tatePowerSeries]

end Toric

section Assembly

variable (K : Type u) [Field K] (M : ℕ) (ζ : K)
  (L : Type v) [Field L] [DecidableEq L] [Algebra (LaurentSeries K) L]

theorem exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot
    (hM : 2 ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∃ P : ((tateLaurent K).baseChange L).toAffine.Point,
      (∀ n : ℕ, n • P = 0 ↔ M ∣ n) ∧
      ∀ n : ℕ, ¬ M ∣ n →
        ∃ h : ((tateLaurent K).baseChange L).toAffine.Nonsingular
            (algebraMap (LaurentSeries K) L (toricPoint K 1 (ζ ^ n)).1)
            (algebraMap (LaurentSeries K) L (toricPoint K 1 (ζ ^ n)).2),
          n • P = WeierstrassCurve.Affine.Point.some
            (algebraMap (LaurentSeries K) L (toricPoint K 1 (ζ ^ n)).1)
            (algebraMap (LaurentSeries K) L (toricPoint K 1 (ζ ^ n)).2) h := by

  set θ : LaurentSeries K →+* L := algebraMap (LaurentSeries K) L with hθ
  have hθinj : Function.Injective θ := θ.injective
  have : ((tateLaurent K).baseChange L).IsElliptic :=
    inferInstanceAs (((tateLaurent K).map θ).IsElliptic)

  have hM0 : M ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM0
  have hpow : ∀ {n : ℕ}, ζ ^ n ≠ 1 ↔ ¬ M ∣ n := fun {n} => (hζ.pow_eq_one_iff_dvd n).not
  have h1 : ¬ M ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have hζ1 : ζ ^ 1 ≠ 1 := hpow.mpr h1

  have hns : ∀ {n : ℕ}, ¬ M ∣ n → ((tateLaurent K).baseChange L).toAffine.Nonsingular
      (θ (toricPoint K 1 (ζ ^ n)).1) (θ (toricPoint K 1 (ζ ^ n)).2) := by
    intro n hn
    obtain ⟨heq, -⟩ := relations_K_one K hζ0 (hpow.mpr hn)
    exact equation_iff_nonsingular.mp (heq.map θ)

  have hneg : ∀ {n : ℕ}, ¬ M ∣ n → negRel ((tateLaurent K).baseChange L)
      (θ (toricPoint K 1 (ζ ^ n)).1) (θ (toricPoint K 1 (ζ ^ n)).2)
      (θ (toricPoint K 1 (ζ ^ n)⁻¹).1) (θ (toricPoint K 1 (ζ ^ n)⁻¹).2) := by
    intro n hn
    obtain ⟨-, h⟩ := relations_K_one K hζ0 (hpow.mpr hn)
    exact negRel_map θ (tateLaurent K) h

  have hchord : ∀ {n : ℕ} (hn : ¬ M ∣ n) (hn1 : ¬ M ∣ n + 1), ζ ^ n ≠ ζ ^ 1 →
      (Point.some _ _ (hns hn) : ((tateLaurent K).baseChange L).toAffine.Point) + Point.some _ _ (hns h1)
        = Point.some _ _ (hns hn1) := by
    intro n hn hn1 hne
    have hab : ζ ^ (n + 1) ≠ 1 := hpow.mpr hn1
    have hxne : (toricPoint K 1 (ζ ^ n)).1 ≠ (toricPoint K 1 (ζ ^ 1)).1 :=
      toricPoint_fst_ne K (hpow.mpr hn) hζ1 hne (by rw [← pow_add]; exact hab)
    obtain ⟨hc, -⟩ := relations_K_two K hζ0 (hpow.mpr hn) hζ1 hab
    have h := chordRel_map θ (tateLaurent K) (hc hxne)
    exact add_eq_of_chordRel h (fun h' => hxne (hθinj h')) _ _ _

  have hdbl : ∀ (h2 : ¬ M ∣ 1 + 1),
      (Point.some _ _ (hns h1) : ((tateLaurent K).baseChange L).toAffine.Point) + Point.some _ _ (hns h1)
        = Point.some _ _ (hns h2) := by
    intro h2
    obtain ⟨-, hd⟩ := relations_K_two K hζ0 hζ1 hζ1 (hpow.mpr h2)
    have h := dblRel_map θ (tateLaurent K) (hd rfl)
    refine add_eq_of_dblRel h ?_ _ _
    intro hy
    have hsq : (ζ ^ 1) ^ 2 ≠ 1 := by rw [← pow_mul]; exact hpow.mpr h2
    apply two_mul_snd_add_fst_ne_zero K (pow_ne_zero 1 hζ0) hζ1 hsq
    apply hθinj
    simp only [negY, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, tateLaurent_a₁,
      tateLaurent_a₃, map_one, map_zero, one_mul, sub_zero] at hy
    rw [map_add, map_mul, map_ofNat, map_zero]
    linear_combination hy

  set P : ((tateLaurent K).baseChange L).toAffine.Point := Point.some _ _ (hns h1) with hPdef
  have ladder : ∀ n : ℕ, (M ∣ n → n • P = 0) ∧
      (∀ hn : ¬ M ∣ n, n • P = Point.some _ _ (hns hn)) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => zero_nsmul _, fun hn => (hn (dvd_zero M)).elim⟩
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      rw [succ_nsmul]
      by_cases hn : M ∣ n
      · rw [ih0 hn, zero_add]
        have hn1 : ¬ M ∣ n + 1 := fun h => h1 ((Nat.dvd_add_right hn).mp h)
        refine ⟨fun h => (hn1 h).elim, fun _ => ?_⟩
        have he : ζ ^ 1 = ζ ^ (n + 1) := by
          rw [pow_one, pow_succ, (hζ.pow_eq_one_iff_dvd n).mpr hn, one_mul]
        exact point_some_congr (by rw [he]) (by rw [he]) _ _
      · rw [ih1 hn]
        by_cases hn1 : M ∣ n + 1
        · refine ⟨fun _ => ?_, fun h => (h hn1).elim⟩
          have he : ζ ^ n = (ζ ^ 1)⁻¹ :=
            eq_inv_of_mul_eq_one_left (by
              rw [pow_one, ← pow_succ]; exact (hζ.pow_eq_one_iff_dvd _).mpr hn1)
          obtain ⟨hx, hy⟩ := hneg h1
          apply Point.add_of_Y_eq
          · rw [he]; exact hx
          · rw [he]; exact hy
        · refine ⟨fun h => (hn1 h).elim, fun _ => ?_⟩
          by_cases he : ζ ^ n = ζ ^ 1
          ·
            have he2 : ζ ^ (n + 1) = ζ ^ (1 + 1) := by rw [pow_succ, he, ← pow_succ]
            have h2 : ¬ M ∣ 1 + 1 := by
              intro h
              apply hn1
              have h3 : ζ ^ (n + 1) = 1 := by rw [he2]; exact (hζ.pow_eq_one_iff_dvd _).mpr h
              exact (hζ.pow_eq_one_iff_dvd _).mp h3
            calc (Point.some _ _ (hns hn) : ((tateLaurent K).baseChange L).toAffine.Point) + P
                = P + P := by
                  rw [hPdef]
                  exact congrArg (· + _) (point_some_congr (by rw [he]) (by rw [he]) _ _)
              _ = Point.some _ _ (hns h2) := hdbl h2
              _ = Point.some _ _ (hns hn1) := point_some_congr (by rw [he2]) (by rw [he2]) _ _
          ·
            exact hchord hn hn1 he
  refine ⟨P, fun n => ⟨fun h => ?_, (ladder n).1⟩, fun n hn => ⟨hns hn, (ladder n).2 hn⟩⟩
  by_contra hn
  rw [(ladder n).2 hn] at h
  exact Point.some_ne_zero _ h

end Assembly

end ModularCurve

end

/-
  Shared prelude for the two primitive-root torsion-point constructions on the
  Tate curve: coefficient transport for toric points, the chord/double/negation
  relations on an affine Weierstrass curve and their behaviour under a ring map,
  the localization `ℤ[X] → Rz K ζ → Fz K ζ` at the minimal polynomial of a
  primitive root, and the induced point map on base change.

  FLT provenance, pinned `aa2d8b3`: the shared prelude of
  `P2M/Sol/S_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean`.
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean

  The two pin files copy the same transport/relations/localization prelude; it
  is written once here. `coeffMap_ofPowerSeries`, `coeffMap_laurentOfInt` and
  `coeffMap_injective` already live in the port (`CuspTransfer` and
  `Defs/Laurent`) and are not re-declared. The ring `cX` below is the general
  power form of the first pin file; the second pin file's single-power `cX` is
  its degree-one instance.

  spec-pin: P2M/Sol/S_ModularCurve_exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot.lean
-/
module

public import FLTForHuman.ModularCurve.Defs.TateFormal
public import FLTForHuman.ModularCurve.Defs.TateSlots
public import FLTForHuman.ModularCurve.Defs.KatzLevelPCusps
public import FLTForHuman.ModularCurve.Defs.Laurent
public import FLTForHuman.ModularCurve.TateCanonicalModel
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace ModularCurve

namespace PrimitiveRoot

section Transport

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem tateLaurent_map : (tateLaurent R).map (coeffMap f) = tateLaurent S := by
  rw [tateLaurent, tateLaurent, WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext fun φ => CuspTransfer.coeffMap_laurentOfInt f φ

theorem map_ringInverse_one_sub {c : R} (h : IsUnit (1 - c)) :
    f (Ring.inverse (1 - c)) = Ring.inverse (1 - f c) := by
  obtain ⟨u, hu⟩ := h
  have hu' : ((Units.map (f : R →* S) u : Sˣ) : S) = 1 - f c := by
    rw [Units.coe_map, MonoidHom.coe_coe, hu, map_sub, map_one]
  rw [← hu, Ring.inverse_unit, ← hu', Ring.inverse_unit, Units.coe_map_inv, MonoidHom.coe_coe]

theorem coeffMap_tateToricPoint_fst (p : ℕ) (c : Rˣ) (h1 : IsUnit (1 - (c : R))) :
    coeffMap f (tateToricPoint R p c).1 = (tateToricPoint S p (Units.map (f : R →* S) c)).1 := by
  rw [tateToricPoint_fst, tateToricPoint_fst, CuspTransfer.coeffMap_ofPowerSeries]
  congr 1
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left hm, map_mul, map_pow, map_ringInverse_one_sub f h1, Units.coe_map,
      MonoidHom.coe_coe]
  · rw [ite_eq_right hm, ite_eq_right hm]
    simp only [map_sub, map_sum, map_mul, map_add, map_pow, map_natCast, apply_ite f, map_zero,
      map_ofNat, Units.coe_map, Units.coe_map_inv, MonoidHom.coe_coe]

theorem coeffMap_tateToricPoint_snd (p : ℕ) (c : Rˣ) (h1 : IsUnit (1 - (c : R))) :
    coeffMap f (tateToricPoint R p c).2 = (tateToricPoint S p (Units.map (f : R →* S) c)).2 := by
  rw [tateToricPoint_snd, tateToricPoint_snd, CuspTransfer.coeffMap_ofPowerSeries]
  congr 1
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left hm, map_mul, map_pow, map_pow, map_ringInverse_one_sub f h1,
      Units.coe_map, MonoidHom.coe_coe]
  · rw [ite_eq_right hm, ite_eq_right hm]
    simp only [map_sub, map_sum, map_mul, map_add, map_pow, map_natCast, apply_ite f, map_zero,
      Units.coe_map, Units.coe_map_inv, MonoidHom.coe_coe]

end Transport

section Relations

variable {S T : Type*} [CommRing S] [CommRing T]

def negRel (W : WeierstrassCurve S) (x y x' y' : S) : Prop :=
  x' = x ∧ y' = W.toAffine.negY x y

def chordRel (W : WeierstrassCurve S) (x₁ y₁ x₂ y₂ x₃ y₃ : S) : Prop :=
  (x₁ - x₂) ^ 2 * x₃ =
      (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 ∧
  (x₁ - x₂) * y₃ = -((y₁ - y₂) * (x₃ - x₁)) - (x₁ - x₂) * y₁ - (x₁ - x₂) * (W.a₁ * x₃ + W.a₃)

def dblRel (W : WeierstrassCurve S) (x₁ y₁ x₃ y₃ : S) : Prop :=
  (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 * x₃ =
      (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) ^ 2
        + W.a₁ * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * (2 * y₁ + W.a₁ * x₁ + W.a₃)
        - (W.a₂ + x₁ + x₁) * (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 ∧
  (2 * y₁ + W.a₁ * x₁ + W.a₃) * y₃ =
      -((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * (x₃ - x₁))
        - (2 * y₁ + W.a₁ * x₁ + W.a₃) * y₁ - (2 * y₁ + W.a₁ * x₁ + W.a₃) * (W.a₁ * x₃ + W.a₃)

variable (f : S →+* T) (W : WeierstrassCurve S)

theorem negRel_map {x y x' y' : S} (h : negRel W x y x' y') :
    negRel (W.map f) (f x) (f y) (f x') (f y') := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [h1], by rw [h2, map_negY]⟩

theorem negRel_of_map (hf : Function.Injective f) {x y x' y' : S}
    (h : negRel (W.map f) (f x) (f y) (f x') (f y')) : negRel W x y x' y' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hf h1, hf ?_⟩
  rw [h2, map_negY]

theorem chordRel_map {x₁ y₁ x₂ y₂ x₃ y₃ : S} (h : chordRel W x₁ y₁ x₂ y₂ x₃ y₃) :
    chordRel (W.map f) (f x₁) (f y₁) (f x₂) (f y₂) (f x₃) (f y₃) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have := congrArg f h1
    simpa only [map_mul, map_sub, map_add, map_pow, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂] using this
  · have := congrArg f h2
    simpa only [map_mul, map_sub, map_add, map_neg, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃] using this

theorem chordRel_of_map (hf : Function.Injective f) {x₁ y₁ x₂ y₂ x₃ y₃ : S}
    (h : chordRel (W.map f) (f x₁) (f y₁) (f x₂) (f y₂) (f x₃) (f y₃)) :
    chordRel W x₁ y₁ x₂ y₂ x₃ y₃ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hf ?_, hf ?_⟩
  · simpa only [map_mul, map_sub, map_add, map_pow, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂] using h1
  · simpa only [map_mul, map_sub, map_add, map_neg, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃] using h2

theorem dblRel_map {x₁ y₁ x₃ y₃ : S} (h : dblRel W x₁ y₁ x₃ y₃) :
    dblRel (W.map f) (f x₁) (f y₁) (f x₃) (f y₃) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have := congrArg f h1
    simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄] using this
  · have := congrArg f h2
    simpa only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄] using this

theorem dblRel_of_map (hf : Function.Injective f) {x₁ y₁ x₃ y₃ : S}
    (h : dblRel (W.map f) (f x₁) (f y₁) (f x₃) (f y₃)) : dblRel W x₁ y₁ x₃ y₃ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hf ?_, hf ?_⟩
  · simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄] using h1
  · simpa only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄] using h2

end Relations

theorem point_some_congr {R' : Type*} [CommRing R'] {W : WeierstrassCurve R'} {x x' y y' : R'}
    (hx : x = x') (hy : y = y')
    (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y') :
    (Point.some x y h : W.toAffine.Point) = Point.some x' y' h' := by
  subst hx; subst hy; rfl

section FieldRelations

variable {E : Type*} [Field E] [DecidableEq E] {W : WeierstrassCurve E}

theorem negRel_of_add_eq_zero {x₁ y₁ x₂ y₂ : E} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (h : (Point.some x₁ y₁ h₁ : W.toAffine.Point) + Point.some x₂ y₂ h₂ = 0) :
    negRel W x₁ y₁ x₂ y₂ := by
  rw [add_comm, add_eq_zero_iff_eq_neg, Point.neg_some] at h
  simp only [Point.some.injEq] at h
  exact ⟨h.1, h.2⟩

theorem chordRel_of_add_eq {x₁ y₁ x₂ y₂ x₃ y₃ : E} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂} {h₃ : W.toAffine.Nonsingular x₃ y₃}
    (h : (Point.some x₁ y₁ h₁ : W.toAffine.Point) + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃)
    (hx : x₁ ≠ x₂) : chordRel W x₁ y₁ x₂ y₂ x₃ y₃ := by
  rw [Point.add_of_X_ne hx] at h
  simp only [Point.some.injEq] at h
  obtain ⟨hx3, hy3⟩ := h
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set L := W.toAffine.slope x₁ x₂ y₁ y₂ with hLdef
  have hL : L * (x₁ - x₂) = y₁ - y₂ := by
    rw [hLdef, slope_of_X_ne hx, div_mul_cancel₀ _ hδ]
  refine ⟨?_, ?_⟩
  · rw [← hx3]
    simp only [addX]
    linear_combination ((x₁ - x₂) * L + (y₁ - y₂) + W.a₁ * (x₁ - x₂)) * hL
  · rw [← hy3]
    simp only [addY, negAddY, negY]
    rw [hx3]
    linear_combination (-(x₃ - x₁)) * hL

theorem dblRel_of_add_self_eq {x₁ y₁ x₃ y₃ : E} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₃ : W.toAffine.Nonsingular x₃ y₃}
    (h : (Point.some x₁ y₁ h₁ : W.toAffine.Point) + Point.some x₁ y₁ h₁ = Point.some x₃ y₃ h₃) :
    dblRel W x₁ y₁ x₃ y₃ := by
  have hy : y₁ ≠ W.toAffine.negY x₁ y₁ := by
    intro hy
    rw [Point.add_self_of_Y_eq hy] at h
    exact (Point.some_ne_zero h₃) h.symm
  rw [Point.add_self_of_Y_ne hy] at h
  simp only [Point.some.injEq] at h
  obtain ⟨hx3, hy3⟩ := h
  have hδ' : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
  have hδeq : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
    simp only [negY]; ring
  have hδ : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by rwa [hδeq] at hδ'
  set L := W.toAffine.slope x₁ x₁ y₁ y₁ with hLdef
  have hL : L * (2 * y₁ + W.a₁ * x₁ + W.a₃) = 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
    rw [hLdef, slope_of_Y_ne rfl hy, hδeq, div_mul_cancel₀ _ hδ]
  refine ⟨?_, ?_⟩
  · rw [← hx3]
    simp only [addX]
    linear_combination ((2 * y₁ + W.a₁ * x₁ + W.a₃) * L
      + (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) + W.a₁ * (2 * y₁ + W.a₁ * x₁ + W.a₃)) * hL
  · rw [← hy3]
    simp only [addY, negAddY, negY]
    rw [hx3]
    linear_combination (-(x₃ - x₁)) * hL

theorem add_eq_of_chordRel {x₁ y₁ x₂ y₂ x₃ y₃ : E} (h : chordRel W x₁ y₁ x₂ y₂ x₃ y₃)
    (hx : x₁ ≠ x₂) (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h₃ : W.toAffine.Nonsingular x₃ y₃) :
    (Point.some x₁ y₁ h₁ : W.toAffine.Point) + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ := by
  obtain ⟨c1, c2⟩ := h
  rw [Point.add_of_X_ne hx]
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set L := W.toAffine.slope x₁ x₂ y₁ y₂ with hLdef
  have hL : L * (x₁ - x₂) = y₁ - y₂ := by
    rw [hLdef, slope_of_X_ne hx, div_mul_cancel₀ _ hδ]
  have hx3 : W.toAffine.addX x₁ x₂ L = x₃ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hδ)
    rw [c1]
    simp only [addX]
    linear_combination ((x₁ - x₂) * L + (y₁ - y₂) + W.a₁ * (x₁ - x₂)) * hL
  have hy3 : W.toAffine.addY x₁ x₂ y₁ L = y₃ := by
    apply mul_left_cancel₀ hδ
    rw [c2]
    simp only [addY, negAddY, negY]
    rw [hx3]
    linear_combination (-(x₃ - x₁)) * hL
  exact point_some_congr hx3 hy3 _ _

theorem add_eq_of_dblRel {x₁ y₁ x₃ y₃ : E} (h : dblRel W x₁ y₁ x₃ y₃)
    (hy : y₁ ≠ W.toAffine.negY x₁ y₁) (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₃ : W.toAffine.Nonsingular x₃ y₃) :
    (Point.some x₁ y₁ h₁ : W.toAffine.Point) + Point.some x₁ y₁ h₁ = Point.some x₃ y₃ h₃ := by
  obtain ⟨c1, c2⟩ := h
  rw [Point.add_self_of_Y_ne hy]
  have hδ' : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
  have hδeq : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
    simp only [negY]; ring
  have hδ : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by rwa [hδeq] at hδ'
  set L := W.toAffine.slope x₁ x₁ y₁ y₁ with hLdef
  have hL : L * (2 * y₁ + W.a₁ * x₁ + W.a₃) = 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
    rw [hLdef, slope_of_Y_ne rfl hy, hδeq, div_mul_cancel₀ _ hδ]
  have hx3 : W.toAffine.addX x₁ x₁ L = x₃ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hδ)
    rw [c1]
    simp only [addX]
    linear_combination ((2 * y₁ + W.a₁ * x₁ + W.a₃) * L
      + (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) + W.a₁ * (2 * y₁ + W.a₁ * x₁ + W.a₃)) * hL
  have hy3 : W.toAffine.addY x₁ x₁ y₁ L = y₃ := by
    apply mul_left_cancel₀ hδ
    rw [c2]
    simp only [addY, negAddY, negY]
    rw [hx3]
    linear_combination (-(x₃ - x₁)) * hL
  exact point_some_congr hx3 hy3 _ _

end FieldRelations

section MapPt

variable {R : Type*} {S : Type*} [Field R] [Field S] [DecidableEq R] [DecidableEq S]

def mapPtFun (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) :
    W₀.toAffine.Point → W₁.toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) (hW ▸ (Affine.map_nonsingular _ hf x y).mpr h)

theorem mapPtFun_add (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) (P Q : W₀.toAffine.Point) :
    mapPtFun W₀ W₁ f hf hW (P + Q) = mapPtFun W₀ W₁ f hf hW P + mapPtFun W₀ W₁ f hf hW Q := by
  subst hW
  rcases P with (_ | ⟨x₁, y₁, h₁⟩) <;> rcases Q with (_ | ⟨x₂, y₂, h₂⟩)
  any_goals rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W₀.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.left hxy.right]
    show (0 : (W₀.map f).toAffine.Point) = .some (f x₁) (f y₁) _ + .some (f x₂) (f y₂) _
    rw [Point.add_of_Y_eq (congr_arg _ hxy.left) (by rw [hxy.right, map_negY])]
  · have hxy' : ¬((f x₁) = (f x₂) ∧ f y₁ = (W₀.map f).toAffine.negY (f x₂) (f y₂)) := by
      rintro ⟨h1, h2⟩
      exact hxy ⟨hf h1, hf (by rw [map_negY] at h2; exact h2)⟩
    rw [Point.add_some hxy]
    show Point.some (f _) (f _) _ = .some (f x₁) (f y₁) _ + .some (f x₂) (f y₂) _
    simp only [Point.add_some hxy', map_slope, map_addX, map_addY]

def mapPt (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) :
    W₀.toAffine.Point →+ W₁.toAffine.Point where
  toFun := mapPtFun W₀ W₁ f hf hW
  map_zero' := rfl
  map_add' := mapPtFun_add W₀ W₁ f hf hW

theorem mapPt_some (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) (x y : R) (h : W₀.toAffine.Nonsingular x y)
    (h' : W₁.toAffine.Nonsingular (f x) (f y)) :
    mapPt W₀ W₁ f hf hW (.some x y h) = .some (f x) (f y) h' := rfl

end MapPt

section Ring

variable (K : Type*) [Field K] (ζ : K)

def ev : ℤ[X] →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) ζ

def pz : Ideal ℤ[X] := RingHom.ker (ev K ζ)

scoped instance pz_isPrime : (pz K ζ).IsPrime := RingHom.ker_isPrime _

def Rz : Type := Localization.AtPrime (pz K ζ)

scoped instance commRing_Rz : CommRing (Rz K ζ) := inferInstanceAs (CommRing (Localization.AtPrime (pz K ζ)))

scoped instance isDomain_Rz : IsDomain (Rz K ζ) := inferInstanceAs (IsDomain (Localization.AtPrime (pz K ζ)))

scoped instance algebra_Rz : Algebra ℤ[X] (Rz K ζ) :=
  inferInstanceAs (Algebra ℤ[X] (Localization.AtPrime (pz K ζ)))

scoped instance isLocalization_Rz : IsLocalization.AtPrime (Rz K ζ) (pz K ζ) :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime (pz K ζ)) (pz K ζ))

theorem mem_primeCompl {g : ℤ[X]} (hg : ev K ζ g ≠ 0) : g ∈ (pz K ζ).primeCompl := by
  rw [Ideal.mem_primeCompl_iff]
  exact fun h => hg ((RingHom.mem_ker).mp h)

def spec : Rz K ζ →+* K :=
  IsLocalization.lift (M := (pz K ζ).primeCompl) (S := Rz K ζ) (g := ev K ζ)
    (fun y => isUnit_iff_ne_zero.mpr fun h =>
      (Ideal.mem_primeCompl_iff.mp y.2) ((RingHom.mem_ker).mpr h))

theorem spec_algebraMap (g : ℤ[X]) : spec K ζ (algebraMap ℤ[X] (Rz K ζ) g) = ev K ζ g :=
  IsLocalization.lift_eq _ g

theorem algebraMap_injective : Function.Injective (algebraMap ℤ[X] (Rz K ζ)) :=
  IsLocalization.injective (Rz K ζ) (pz K ζ).primeCompl_le_nonZeroDivisors

scoped instance charZero_Rz : CharZero (Rz K ζ) :=
  charZero_of_injective_ringHom (algebraMap_injective K ζ)

def Fz : Type := FractionRing (Rz K ζ)

scoped instance field_Fz : Field (Fz K ζ) := inferInstanceAs (Field (FractionRing (Rz K ζ)))

scoped instance algebra_Fz : Algebra (Rz K ζ) (Fz K ζ) :=
  inferInstanceAs (Algebra (Rz K ζ) (FractionRing (Rz K ζ)))

scoped instance isFractionRing_Fz : IsFractionRing (Rz K ζ) (Fz K ζ) :=
  inferInstanceAs (IsFractionRing (Rz K ζ) (FractionRing (Rz K ζ)))

scoped instance charZero_Fz : CharZero (Fz K ζ) :=
  charZero_of_injective_ringHom (IsFractionRing.injective (Rz K ζ) (Fz K ζ))

def unitOf (g : ℤ[X]) (hg : ev K ζ g ≠ 0) : (Rz K ζ)ˣ :=
  (IsLocalization.map_units (Rz K ζ) (⟨g, mem_primeCompl K ζ hg⟩ : (pz K ζ).primeCompl)).unit

theorem val_unitOf (g : ℤ[X]) (hg : ev K ζ g ≠ 0) :
    ((unitOf K ζ g hg : (Rz K ζ)ˣ) : Rz K ζ) = algebraMap ℤ[X] (Rz K ζ) g :=
  IsUnit.unit_spec _

theorem spec_unitOf (g : ℤ[X]) (hg : ev K ζ g ≠ 0) :
    spec K ζ (unitOf K ζ g hg : (Rz K ζ)ˣ) = ev K ζ g := by
  rw [val_unitOf, spec_algebraMap]

theorem isUnit_algebraMap {g : ℤ[X]} (hg : ev K ζ g ≠ 0) :
    IsUnit (algebraMap ℤ[X] (Rz K ζ) g) :=
  IsLocalization.map_units (Rz K ζ) (⟨g, mem_primeCompl K ζ hg⟩ : (pz K ζ).primeCompl)

variable {ζ}

def cX (hζ0 : ζ ≠ 0) (n : ℕ) : (Rz K ζ)ˣ :=
  unitOf K ζ (X ^ n) (by
    show Polynomial.eval₂ (Int.castRingHom K) ζ (X ^ n) ≠ 0
    rw [eval₂_X_pow]; exact pow_ne_zero n hζ0)

theorem val_cX (hζ0 : ζ ≠ 0) (n : ℕ) :
    ((cX K hζ0 n : (Rz K ζ)ˣ) : Rz K ζ) = algebraMap ℤ[X] (Rz K ζ) X ^ n := by
  rw [cX, val_unitOf, map_pow]

theorem spec_cX (hζ0 : ζ ≠ 0) (n : ℕ) : spec K ζ (cX K hζ0 n : (Rz K ζ)ˣ) = ζ ^ n := by
  rw [cX, spec_unitOf]
  show Polynomial.eval₂ (Int.castRingHom K) ζ (X ^ n) = ζ ^ n
  rw [eval₂_X_pow]

theorem cX_mul (hζ0 : ζ ≠ 0) (m n : ℕ) : cX K hζ0 m * cX K hζ0 n = cX K hζ0 (m + n) := by
  ext; rw [Units.val_mul, val_cX, val_cX, val_cX, pow_add]

theorem map_spec_cX (hζ0 : ζ ≠ 0) (n : ℕ) :
    Units.map (spec K ζ : Rz K ζ →* K) (cX K hζ0 n) = Units.mk0 (ζ ^ n) (pow_ne_zero n hζ0) := by
  ext; rw [Units.coe_map, MonoidHom.coe_coe, spec_cX, Units.val_mk0]

theorem map_spec_cX_inv (hζ0 : ζ ≠ 0) (n : ℕ) :
    Units.map (spec K ζ : Rz K ζ →* K) (cX K hζ0 n)⁻¹
      = Units.mk0 ((ζ ^ n)⁻¹) (inv_ne_zero (pow_ne_zero n hζ0)) := by
  rw [map_inv, map_spec_cX]; ext; rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0]

theorem isUnit_one_sub_cX (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    IsUnit (1 - ((cX K hζ0 n : (Rz K ζ)ˣ) : Rz K ζ)) := by
  have h : (1 : Rz K ζ) - ((cX K hζ0 n : (Rz K ζ)ˣ) : Rz K ζ) = algebraMap ℤ[X] (Rz K ζ) (1 - X ^ n) := by
    rw [val_cX, map_sub, map_one, map_pow]
  rw [h]
  refine isUnit_algebraMap K ζ ?_
  show Polynomial.eval₂ (Int.castRingHom K) ζ (1 - X ^ n) ≠ 0
  rw [eval₂_sub, eval₂_one, eval₂_X_pow]
  exact fun h0 => hn (sub_eq_zero.mp h0).symm

theorem isUnit_one_sub_cX_inv (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    IsUnit (1 - ((cX K hζ0 n)⁻¹ : (Rz K ζ)ˣ) : Rz K ζ) := by
  have hu := isUnit_one_sub_cX K hζ0 hn

  have hinv : (((cX K hζ0 n)⁻¹ : (Rz K ζ)ˣ) : Rz K ζ) * ((cX K hζ0 n : (Rz K ζ)ˣ) : Rz K ζ) = 1 :=
    Units.inv_mul _
  have h : (1 : Rz K ζ) - ((cX K hζ0 n)⁻¹ : (Rz K ζ)ˣ)
      = -(((cX K hζ0 n)⁻¹ : (Rz K ζ)ˣ) : Rz K ζ) * (1 - ((cX K hζ0 n : (Rz K ζ)ˣ) : Rz K ζ)) := by
    linear_combination -hinv
  rw [h]
  exact ((Units.isUnit _).neg).mul hu

theorem cX_ne_one (hζ0 : ζ ≠ 0) {n : ℕ} (hn : ζ ^ n ≠ 1) :
    ((cX K hζ0 n : (Rz K ζ)ˣ) : Rz K ζ) ≠ 1 := by
  intro h
  apply hn
  rw [← spec_cX K hζ0 n, h, map_one]

end Ring

end PrimitiveRoot

end ModularCurve

end

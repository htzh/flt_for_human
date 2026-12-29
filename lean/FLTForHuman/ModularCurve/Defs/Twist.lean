/-
  Layer 0a — the unit twist `q ↦ u q`.

  `qTwistFun u` rescales the coefficient of `q ^ k` by `u ^ k`; `qTwist u` is
  that function packaged as a ring endomorphism. It is the second of the two
  transport maps (the first being `qExpand`), and `qTwist_qExpand` records that
  the two commute into the substitution `q ↦ u q ^ N`.

  FLT provenance, pinned `aa2d8b3`:
  `Definitions/Def_ModularCurve_PhiGen.lean` lines 18–96.
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_PhiGen.lean

  Names are FLT's verbatim; `LaurentSeries`, `HahnSeries` and `Finset` are
  mathlib's. Assumes `qExpand` and its coefficient lemmas from
  `FLTForHuman.ModularCurve.Defs.Laurent`.
-/
module

public import FLTForHuman.ModularCurve.Defs.Laurent

@[expose] public section

set_option autoImplicit false

noncomputable section

open HahnSeries IntermediateField

namespace ModularCurve

section QTwist

variable {R : Type*} [CommRing R]

/-- The twist `q ↦ u q` on coefficients: the coefficient of `q ^ k` is rescaled
by `u ^ k`. -/
def qTwistFun (u : Rˣ) (f : LaurentSeries R) : LaurentSeries R where
  coeff k := (u ^ k : Rˣ) * f.coeff k
  isPWO_support' := f.isPWO_support'.mono fun k hk => by
    simp only [Function.mem_support] at hk ⊢
    exact fun h => hk (by rw [h, mul_zero])

@[simp]
theorem qTwistFun_coeff (u : Rˣ) (f : LaurentSeries R) (k : ℤ) :
    (qTwistFun u f).coeff k = (u ^ k : Rˣ) * f.coeff k := rfl

/-- A unit twist rescales coefficients, so it does not change which exponents
occur: the support is unchanged. -/
theorem support_qTwistFun (u : Rˣ) (f : LaurentSeries R) :
    (qTwistFun u f).support = f.support := by
  ext k
  rw [HahnSeries.mem_support, HahnSeries.mem_support, qTwistFun_coeff]
  exact not_congr (Units.mul_right_eq_zero _)

open Finset renaming antidiagonal → pwoAntidiagonal, mem_antidiagonal → mem_pwoAntidiagonal in
/-- `qTwistFun u` as a ring endomorphism of Laurent series: the substitution
`q ↦ u q`. -/
def qTwist (u : Rˣ) : LaurentSeries R →+* LaurentSeries R where
  toFun := qTwistFun u
  map_one' := by
    ext k
    rw [qTwistFun_coeff, HahnSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · rw [mul_zero]
  map_mul' f g := by
    ext k

    have hset : pwoAntidiagonal (qTwistFun u f).isPWO_support
        (qTwistFun u g).isPWO_support k =
        pwoAntidiagonal f.isPWO_support g.isPWO_support k := by
      ext ij
      simp only [mem_pwoAntidiagonal, support_qTwistFun]
    rw [qTwistFun_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    obtain ⟨-, -, hsum⟩ := mem_pwoAntidiagonal.mp hij
    rw [qTwistFun_coeff, qTwistFun_coeff, mul_mul_mul_comm, ← Units.val_mul, ← zpow_add,
      hsum]
  map_zero' := by
    ext k
    rw [qTwistFun_coeff, HahnSeries.coeff_zero, mul_zero]
  map_add' f g := by
    ext k
    rw [HahnSeries.coeff_add]
    show (qTwistFun u (f + g)).coeff k = (qTwistFun u f).coeff k + (qTwistFun u g).coeff k
    rw [qTwistFun_coeff, qTwistFun_coeff, qTwistFun_coeff, HahnSeries.coeff_add, mul_add]

@[simp]
theorem qTwist_coeff (u : Rˣ) (f : LaurentSeries R) (k : ℤ) :
    (qTwist u f).coeff k = (u ^ k : Rˣ) * f.coeff k := rfl

theorem support_qTwist (u : Rˣ) (f : LaurentSeries R) : (qTwist u f).support = f.support :=
  support_qTwistFun u f

@[simp]
theorem qTwist_single (u : Rˣ) (k : ℤ) (r : R) :
    qTwist u (HahnSeries.single k r) = HahnSeries.single k ((u ^ k : Rˣ) * r) := by
  ext m
  rw [qTwist_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · rw [mul_zero]

theorem qTwist_one_apply (f : LaurentSeries R) : qTwist (1 : Rˣ) f = f := by
  ext k
  rw [qTwist_coeff, one_zpow, Units.val_one, one_mul]

/-- Twisting by `u` after `v` is twisting by `u * v`. -/
theorem qTwist_qTwist (u v : Rˣ) (f : LaurentSeries R) :
    qTwist u (qTwist v f) = qTwist (u * v) f := by
  ext k
  rw [qTwist_coeff, qTwist_coeff, qTwist_coeff, ← mul_assoc, ← Units.val_mul, ← mul_zpow]

theorem qTwist_injective (u : Rˣ) : Function.Injective (qTwist u) := by
  intro f g h
  have := congrArg (qTwist u⁻¹) h
  rwa [qTwist_qTwist, qTwist_qTwist, inv_mul_cancel, qTwist_one_apply, qTwist_one_apply]
    at this

/-- `qTwist` and `qExpand` commute into the substitution `q ↦ u q ^ N`: twisting
after expanding by `N` is expanding by `N` after twisting by `u ^ N`. -/
theorem qTwist_qExpand (v : Rˣ) (N : ℕ) [NeZero N] (f : LaurentSeries R) :
    qTwist v (qExpand R N f) = qExpand R N (qTwist (v ^ (N : ℤ)) f) := by
  ext k
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [qTwist_coeff, qExpand_coeff_mul, qExpand_coeff_mul, qTwist_coeff, ← zpow_mul]
  · rw [qTwist_coeff, qExpand_coeff_of_not_dvd N f hk, mul_zero,
      qExpand_coeff_of_not_dvd N _ hk]

end QTwist

/-! ## T14 — the twist as an isomorphism

FLT's shared prelude carries four more twist facts beside `qTwist`: the twist
fixes an `N`-substituted series when the twisting unit is an `N`-th root of
unity, `qTwist u` packaged as a ring equivalence (used for real in the
char-`p` degree steps), and that equivalence's unfolding/coercion lemmas. They
are upstream of `TS` (they do not mention it), so they live here; the three
`TS`-dependent members of the prelude live in `Defs/TS.lean`.

Verbatim from `P2M/Sol/S_ModularCurve_jqN_prime_not_mem_full.lean` lines
115–147. `qTwistEquiv` is routed through mathlib's `RingEquiv.ofBijective`
rather than the pin's `where` (the T14 route check; see `logs/ffg-port.md`); the
statements are unchanged. -/

section UnitTwistIota

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A twist by a unit that is an `N`-th root of unity fixes the `N`-substituted
series: `qTwist v (qExpand K (v ^ N = 1) x) = qExpand K N x`. -/
theorem qTwist_iota_of_pow_eq_one (N : ℕ) [NeZero N] (v : Kˣ) (hv : v ^ N = 1)
    (x : LaurentSeries ℚ) :
    qTwist v (coeffEmb K (qExpand ℚ N x)) = coeffEmb K (qExpand ℚ N x) := by
  rw [coeffEmb_qExpand, qTwist_qExpand]
  have : v ^ (N : ℤ) = 1 := by exact_mod_cast hv
  rw [this, qTwist_one_apply]

end UnitTwistIota

section UnitTwistEquiv

variable {K : Type*} [Field K]

/-- The unit twist `qTwist u` packaged as a ring equivalence, with inverse
`qTwist u⁻¹`. -/
def qTwistEquiv (u : Kˣ) : LaurentSeries K ≃+* LaurentSeries K :=
  RingEquiv.ofBijective (qTwist u) (by
    constructor
    · intro f g h
      have := congrArg (qTwist u⁻¹) h
      rwa [qTwist_qTwist, qTwist_qTwist, inv_mul_cancel, qTwist_one_apply, qTwist_one_apply]
        at this
    · intro f
      exact ⟨qTwist u⁻¹ f, by rw [qTwist_qTwist, mul_inv_cancel, qTwist_one_apply]⟩)

@[scoped simp] theorem qTwistEquiv_apply (u : Kˣ) (f : LaurentSeries K) :
    qTwistEquiv u f = qTwist u f := rfl

/-- The coercion of `qTwistEquiv u` to a ring homomorphism is `qTwist u`. -/
theorem coe_qTwistEquiv (u : Kˣ) :
    ((qTwistEquiv u : LaurentSeries K ≃+* LaurentSeries K) :
      LaurentSeries K →+* LaurentSeries K) = qTwist u :=
  RingHom.ext fun _ => rfl

end UnitTwistEquiv

/-! ## T16 — `coeffMap` against a unit twist

FLT repeats this transport lemma across 41 files (the 2026-09-22 bridge audit);
it lives here, beside `qTwist`, because it mentions `qTwist` and this module is
upstream of `Defs/TS.lean` (where `coeffMap_TS` composes it). Statement verbatim
from `S_ModularCurve_PhiGen_exists_phiGenDescends.lean`. -/

section CoeffMapTwist

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `coeffMap` commutes with a unit twist: extending coefficients and twisting
`q ↦ u q` commute, with the twist carried across by `Units.map`. -/
theorem coeffMap_qTwist (σ : R →+* S) (u : Rˣ) (v : Sˣ) (huv : (v : S) = σ (u : R))
    (f : LaurentSeries R) : coeffMap σ (qTwist u f) = qTwist v (coeffMap σ f) := by
  have hmap : Units.map (σ : R →* S) u = v :=
    Units.ext (by rw [Units.coe_map, huv]; rfl)
  ext k
  rw [coeffMap_coeff, qTwist_coeff, qTwist_coeff, coeffMap_coeff, map_mul]
  congr 1
  rw [← hmap, ← map_zpow, Units.coe_map]
  rfl

end CoeffMapTwist

end ModularCurve

end

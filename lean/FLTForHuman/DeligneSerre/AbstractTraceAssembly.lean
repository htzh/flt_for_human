/-
  The abstract complex-trace assembly over a group with a compatible family of residual
  representations.

  The algebraic core is independent of `G_ℚ`: it takes a group `G`, a family of test elements
  `g : ι → G` indexed by good primes, a pass-through inertia predicate `I : ι → Set G`, and a
  residual-representation family. It constructs the two good complex lifts at distinct primes
  `ℓ₀` and `ℓ₁`, together with their factorizations through the residual representations.
  The Galois wrapper conjugates the two lifts and patches `p = ℓ₀`.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import FLTForHuman.GaloisRep.RepLift
import FLTForHuman.NumberTheory.FrobeniusDensity.DegreeOnePrimesInfinite
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

section

set_option autoImplicit false

set_option linter.style.haveILetI false

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace DeligneSerre

/-- The residual-family data consumed by the abstract complex-trace assembly. -/
public structure TraceAssemblyData
    (G : Type*) [Group G] (N : ℕ) (R : Subalgebra ℤ ℂ) [Module.Finite ℤ R]
    (m : ℕ) (ι : Type*) (p : ι → ℕ) (g : ι → G) (I : ι → Set G) (bad : ℕ → Set ι) where
  t : ℕ → ℂ
  d : ℕ → ℂ
  ht : ∀ q : ℕ, q.Prime → ¬ q ∣ N → t q ∈ R
  hd : ∀ q : ℕ, q.Prime → ¬ q ∣ N → d q ∈ R
  hp : ∀ i, (p i).Prime
  hpN : ∀ i, ¬ p i ∣ N
  hbad : ∀ (ℓ : ℕ) (i : ι), i ∈ bad ℓ ↔ p i = ℓ
  ρbar : ∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (_φ : R →+* ZMod ℓ),
    G →* GL (Fin 2) (ZMod ℓ)
  hfin : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ),
    Finite (MonoidHom.range (ρbar ℓ hℓ φ))
  hcard : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ),
    Nat.card (MonoidHom.range (ρbar ℓ hℓ φ)) ∣ m
  hinertia : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ) (i : ι),
    i ∉ bad ℓ → ∀ x ∈ I i, ρbar ℓ hℓ φ x = 1
  hchar : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ) (i : ι),
    i ∉ bad ℓ →
      ((ρbar ℓ hℓ φ (g i) : GL (Fin 2) (ZMod ℓ)) :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly =
        X ^ 2 - C (φ ⟨t (p i), ht (p i) (hp i) (hpN i)⟩) * X +
          C (φ ⟨d (p i), hd (p i) (hp i) (hpN i)⟩)

private theorem finite_setOf_prime_exists_apply_eq_zero (R : Subalgebra ℤ ℂ) [Module.Finite ℤ R]
    {x : R} (hx : x ≠ 0) :
    {ℓ : ℕ | ℓ.Prime ∧ ∃ φ : R →+* ZMod ℓ, φ x = 0}.Finite := by
  obtain ⟨c, hc, y, hy⟩ := DegreeOnePrimes.exists_int_ne_zero_eq_mul (R := R) hx
  refine (c.natAbs.primeFactors.finite_toSet).subset ?_
  rintro ℓ ⟨hℓ, φ, hφ⟩
  simp only [Finset.mem_coe, Nat.mem_primeFactors, ne_eq, Int.natAbs_eq_zero]
  refine ⟨hℓ, ?_, hc⟩
  have h1 : (c : ZMod ℓ) = 0 := by
    have := congrArg φ hy
    rw [map_intCast, map_mul, hφ, zero_mul] at this
    exact this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  exact Int.natCast_dvd.mp h1

private theorem eq_of_infinite_setOf_apply_eq (R : Subalgebra ℤ ℂ) [Module.Finite ℤ R]
    {x y : R}
    (h : {ℓ : ℕ | ℓ.Prime ∧ ∃ φ : R →+* ZMod ℓ, φ x = φ y}.Infinite) : x = y := by
  by_contra hne
  have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
  refine h ((finite_setOf_prime_exists_apply_eq_zero R hne').subset ?_)
  rintro ℓ ⟨hℓ, φ, hφ⟩
  exact ⟨hℓ, φ, by rw [map_sub, hφ, sub_self]⟩

private theorem root_of_unity_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℂ} {n : ℕ}
    (hA : A ^ n = 1) {z : ℂ} (hz : z ^ 2 - A.trace * z + A.det = 0) : z ^ n = 1 := by
  have hroot : IsRoot A.charpoly z := by
    rw [Matrix.charpoly_fin_two, IsRoot.def]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    exact hz
  have hmem : z ∈ spectrum ℂ A := Matrix.mem_spectrum_of_isRoot_charpoly hroot
  have hpow : z ^ n ∈ spectrum ℂ (A ^ n) := spectrum.pow_mem_pow A n hmem
  rw [hA, spectrum.one_eq, Set.mem_singleton_iff] at hpow
  exact hpow

private theorem exists_trace_eq_add_of_pow_eq_one {A : Matrix (Fin 2) (Fin 2) ℂ} {n : ℕ}
    (hA : A ^ n = 1) :
    ∃ α β : ℂ, α ^ n = 1 ∧ β ^ n = 1 ∧ A.trace = α + β ∧ A.det = α * β := by
  let q : ℂ[X] := X ^ 2 - C A.trace * X + C A.det
  have hq : q.degree = 2 := by
    simp only [q]
    compute_degree!
  obtain ⟨α, hα⟩ := Complex.exists_root (show 0 < q.degree by rw [hq]; norm_num)
  have hα' : α ^ 2 - A.trace * α + A.det = 0 := by
    simp only [q, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hα
    exact hα
  refine ⟨α, A.trace - α, root_of_unity_of_charpoly hA hα', root_of_unity_of_charpoly hA ?_,
    by ring, ?_⟩
  · linear_combination hα'
  · linear_combination hα'

private theorem coeff_quadratic {S : Type*} [CommRing S] (u v : S) :
    (X ^ 2 - C u * X + C v : S[X]).coeff 1 = -u ∧
      (X ^ 2 - C u * X + C v : S[X]).coeff 0 = v := by
  constructor
  · simp [coeff_X_pow, coeff_C]
  · simp [coeff_X_pow, coeff_C]

private theorem exists_lift_at
    {G : Type*} [Group G] {N : ℕ} {R : Subalgebra ℤ ℂ} [Module.Finite ℤ R]
    {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hζR : ζ ∈ R)
    {ι : Type*} {p : ι → ℕ} {g : ι → G} {I : ι → Set G} {bad : ℕ → Set ι}
    (fam : TraceAssemblyData G N R m ι p g I bad)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (φ : R →+* ZMod ℓ) :
    ∃ (ρ : G →* GL (Fin 2) ℂ)
      (ρG : MonoidHom.range (fam.ρbar ℓ hℓ φ) →* GL (Fin 2) ℂ),
      ρ = ρG.comp (fam.ρbar ℓ hℓ φ).rangeRestrict ∧
        Finite (MonoidHom.range ρ) ∧
        (∀ i, i ∉ bad ℓ → ∀ x ∈ I i, ρ x = 1) ∧
        ∀ i, i ∉ bad ℓ →
          ∃ a b : ℂ, a ^ m = 1 ∧ b ^ m = 1 ∧
            ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace = a + b ∧
            ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = a * b ∧
            ∃ (hab : a + b ∈ R) (hab' : a * b ∈ R),
              φ ⟨a + b, hab⟩ = φ ⟨fam.t (p i), fam.ht (p i) (fam.hp i) (fam.hpN i)⟩ ∧
              φ ⟨a * b, hab'⟩ = φ ⟨fam.d (p i), fam.hd (p i) (fam.hp i) (fam.hpN i)⟩ := by
  classical
  let ρbar : G →* GL (Fin 2) (ZMod ℓ) := fam.ρbar ℓ hℓ φ
  let H := MonoidHom.range ρbar
  haveI : Finite H := fam.hfin ℓ hℓ φ
  have hℓH : ¬ ℓ ∣ Nat.card H := fun h => hℓm (h.trans (fam.hcard ℓ hℓ φ))
  have hHm : ∀ x : H, x ^ m = 1 := fun x =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans (fam.hcard ℓ hℓ φ))
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ρG, hρG⟩ :=
    Representation.exists_monoidHom_complex_charpoly_map_eq_of_not_dvd_natCard H ℓ hℓH
      (ZMod ℓ) 2 m hm hℓm hHm R ζ hζ hζR φ H.subtype
  let ρ : G →* GL (Fin 2) ℂ := ρG.comp ρbar.rangeRestrict
  have hρ1 : ∀ x : G, ρbar x = 1 → ρ x = 1 := by
    intro x hx
    have h1 : ρbar.rangeRestrict x = 1 := Subtype.ext (by simp [hx])
    change (ρG.comp ρbar.rangeRestrict) x = 1
    rw [MonoidHom.comp_apply, h1, map_one]
  have hrange : MonoidHom.range ρ = MonoidHom.range ρG := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨ρbar.rangeRestrict x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := MonoidHom.rangeRestrict_surjective ρbar x
      exact ⟨z, rfl⟩
  refine ⟨ρ, ρG, rfl, ?_, ?_, ?_⟩
  · rw [hrange]
    exact (Set.finite_range ρG).to_subtype
  · intro i hi x hx
    exact hρ1 x (fam.hinertia ℓ hℓ φ i hi x hx)
  · intro i hi
    set z : H := ρbar.rangeRestrict (g i) with hz
    have hzg : ((H.subtype z : GL (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
        ((ρbar (g i) : GL (Fin 2) (ZMod ℓ)) :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := rfl
    have hρz : ρ (g i) = ρG z := rfl
    rw [hρz]
    have hpow : ((ρG z : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hHm z, map_one, Units.val_one]
    obtain ⟨a, b, ha, hb, htr, hdet⟩ := exists_trace_eq_add_of_pow_eq_one hpow
    refine ⟨a, b, ha, hb, htr, hdet, ?_⟩
    obtain ⟨P, hPℂ, hPφ⟩ := hρG z
    rw [Matrix.charpoly_fin_two, htr, hdet] at hPℂ
    rw [hzg, fam.hchar ℓ hℓ φ i hi] at hPφ
    have hcoe : ∀ y : R, algebraMap R ℂ y = (y : ℂ) := fun y => rfl
    have h1ℂ := congrArg (fun Q : ℂ[X] => Q.coeff 1) hPℂ
    have h1φ := congrArg (fun Q : (ZMod ℓ)[X] => Q.coeff 1) hPφ
    have h0ℂ := congrArg (fun Q : ℂ[X] => Q.coeff 0) hPℂ
    have h0φ := congrArg (fun Q : (ZMod ℓ)[X] => Q.coeff 0) hPφ
    simp only [Polynomial.coeff_map, (coeff_quadratic _ _).1, (coeff_quadratic _ _).2, hcoe]
      at h1ℂ h1φ h0ℂ h0φ
    have hab_eq : a + b = ((-P.coeff 1 : R) : ℂ) := by
      rw [Subalgebra.coe_neg, h1ℂ, neg_neg]
    have hab'_eq : a * b = ((P.coeff 0 : R) : ℂ) := h0ℂ.symm
    have hab : a + b ∈ R := by rw [hab_eq]; exact (-P.coeff 1).2
    have hab' : a * b ∈ R := by rw [hab'_eq]; exact (P.coeff 0).2
    refine ⟨hab, hab', ?_, ?_⟩
    · have : (⟨a + b, hab⟩ : R) = -P.coeff 1 := Subtype.ext hab_eq
      rw [this, map_neg, h1φ, neg_neg]
    · have : (⟨a * b, hab'⟩ : R) = P.coeff 0 := Subtype.ext hab'_eq
      rw [this, h0φ]

private theorem exists_eq_add_eq_mul
    {G : Type*} [Group G] {N : ℕ} {R : Subalgebra ℤ ℂ} [Module.Finite ℤ R]
    {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hζR : ζ ∈ R)
    {ι : Type*} {p : ι → ℕ} {g : ι → G} {I : ι → Set G} {bad : ℕ → Set ι}
    (fam : TraceAssemblyData G N R m ι p g I bad) (idx : ι) :
    ∃ a b : ℂ, a ^ m = 1 ∧ b ^ m = 1 ∧ fam.t (p idx) = a + b ∧ fam.d (p idx) = a * b := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  set zR : R := ⟨ζ, hζR⟩ with hzR
  set tR : R := ⟨fam.t (p idx), fam.ht (p idx) (fam.hp idx) (fam.hpN idx)⟩ with htR
  set dR : R := ⟨fam.d (p idx), fam.hd (p idx) (fam.hp idx) (fam.hpN idx)⟩ with hdR
  let Q : ℕ → ℕ × ℕ → Prop := fun ℓ ij => ∃ φ : R →+* ZMod ℓ,
    φ (zR ^ ij.1 + zR ^ ij.2) = φ tR ∧ φ (zR ^ ij.1 * zR ^ ij.2) = φ dR
  let box : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let PR : Set ℕ := {ℓ : ℕ | ℓ.Prime ∧ Nonempty (R →+* ZMod ℓ)}
  let pidx : ℕ := p idx
  let PR' : Set ℕ := PR \ ↑(insert pidx m.primeFactors)
  have hPR' : PR'.Infinite :=
    (CommRing.infinite_setOf_prime_nonempty_ringHom_zmod_of_moduleFinite_int R).sdiff
      (Finset.finite_toSet _)
  have hcover : ∀ ℓ ∈ PR', ∃ ij ∈ box, Q ℓ ij := by
    rintro ℓ ⟨⟨hℓ, ⟨φ⟩⟩, hℓ'⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Nat.mem_primeFactors,
      not_or, not_and] at hℓ'
    have hℓp : pidx ≠ ℓ := fun h => hℓ'.1 h.symm
    have hℓm : ¬ ℓ ∣ m := fun h => hℓ'.2 hℓ h hm.ne'
    have hidx : idx ∉ bad ℓ := by
      rw [fam.hbad ℓ idx]
      exact fun h => hℓp h
    obtain ⟨ρ, ρG, -, -, hin, htr⟩ := exists_lift_at hm hζ hζR fam hℓ hℓm φ
    obtain ⟨a, b, ha, hb, htr_eq, hdet_eq, hab, hab', hφ1, hφ2⟩ := htr idx hidx
    obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
    obtain ⟨l, hl, rfl⟩ := hζ.eq_pow_of_pow_eq_one hb
    refine ⟨(k, l), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hl⟩,
      φ, ?_, ?_⟩
    · have : zR ^ k + zR ^ l = ⟨ζ ^ k + ζ ^ l, hab⟩ := Subtype.ext (by simp [zR])
      rw [this]
      exact hφ1
    · have : zR ^ k * zR ^ l = ⟨ζ ^ k * ζ ^ l, hab'⟩ := Subtype.ext (by simp [zR])
      rw [this]
      exact hφ2
  have hpigeon : ∃ ij ∈ box, {ℓ : ℕ | ℓ.Prime ∧ Q ℓ ij}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply hPR'
    refine (Set.Finite.biUnion (Finset.finite_toSet box) fun ij hij => hcon ij hij).subset ?_
    intro ℓ hℓ
    obtain ⟨ij, hij, hQ⟩ := hcover ℓ hℓ
    exact Set.mem_biUnion hij ⟨hℓ.1.1, hQ⟩
  obtain ⟨⟨k, l⟩, -, hinf⟩ := hpigeon
  have h1 : zR ^ k + zR ^ l = tR := by
    refine eq_of_infinite_setOf_apply_eq R (hinf.mono ?_)
    rintro ℓ ⟨hℓ, φ, hφ, -⟩
    exact ⟨hℓ, φ, hφ⟩
  have h2 : zR ^ k * zR ^ l = dR := by
    refine eq_of_infinite_setOf_apply_eq R (hinf.mono ?_)
    rintro ℓ ⟨hℓ, φ, -, hφ⟩
    exact ⟨hℓ, φ, hφ⟩
  refine ⟨ζ ^ k, ζ ^ l, by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow],
    by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], ?_, ?_⟩
  · have := congrArg Subtype.val h1
    simpa [zR, tR] using this.symm
  · have := congrArg Subtype.val h2
    simpa [zR, dR] using this.symm

private theorem exists_good_lift
    {G : Type*} [Group G] {N : ℕ} {R : Subalgebra ℤ ℂ} [Module.Finite ℤ R]
    {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hζR : ζ ∈ R)
    {ι : Type*} {p : ι → ℕ} {g : ι → G} {I : ι → Set G} {bad : ℕ → Set ι}
    (fam : TraceAssemblyData G N R m ι p g I bad)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (φ : R →+* ZMod ℓ)
    (hinj_add : ∀ k l k' l' : ℕ,
      φ ((⟨ζ, hζR⟩ : R) ^ k + (⟨ζ, hζR⟩ : R) ^ l) =
          φ ((⟨ζ, hζR⟩ : R) ^ k' + (⟨ζ, hζR⟩ : R) ^ l') →
        (⟨ζ, hζR⟩ : R) ^ k + (⟨ζ, hζR⟩ : R) ^ l =
          (⟨ζ, hζR⟩ : R) ^ k' + (⟨ζ, hζR⟩ : R) ^ l')
    (hinj_mul : ∀ k l k' l' : ℕ,
      φ ((⟨ζ, hζR⟩ : R) ^ k * (⟨ζ, hζR⟩ : R) ^ l) =
          φ ((⟨ζ, hζR⟩ : R) ^ k' * (⟨ζ, hζR⟩ : R) ^ l') →
        (⟨ζ, hζR⟩ : R) ^ k * (⟨ζ, hζR⟩ : R) ^ l =
          (⟨ζ, hζR⟩ : R) ^ k' * (⟨ζ, hζR⟩ : R) ^ l') :
    ∃ (ρ : G →* GL (Fin 2) ℂ)
      (ρG : MonoidHom.range (fam.ρbar ℓ hℓ φ) →* GL (Fin 2) ℂ),
      ρ = ρG.comp (fam.ρbar ℓ hℓ φ).rangeRestrict ∧
        (∀ i, i ∉ bad ℓ → ∀ x ∈ I i, ρ x = 1) ∧
        ∀ i, i ∉ bad ℓ →
          ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
              fam.t (p i) ∧
            ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
              fam.d (p i) := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  set zR : R := ⟨ζ, hζR⟩ with hzR
  obtain ⟨ρ, ρG, hρfac, -, hin, hρ⟩ := exists_lift_at hm hζ hζR fam hℓ hℓm φ
  refine ⟨ρ, ρG, hρfac, hin, fun idx hidx => ?_⟩
  obtain ⟨a, b, ha, hb, htr, hdet, hab, hab', hφ1, hφ2⟩ := hρ idx hidx
  obtain ⟨a', b', ha', hb', ht', hd'⟩ := exists_eq_add_eq_mul hm hζ hζR fam idx
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
  obtain ⟨l, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hb
  obtain ⟨k', -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha'
  obtain ⟨l', -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hb'
  have e1 : (⟨ζ ^ k + ζ ^ l, hab⟩ : R) = zR ^ k + zR ^ l := Subtype.ext (by simp [zR])
  have e2 : (⟨fam.t (p idx), fam.ht (p idx) (fam.hp idx) (fam.hpN idx)⟩ : R) =
      zR ^ k' + zR ^ l' := Subtype.ext (by simp [zR, ht'])
  have e3 : (⟨ζ ^ k * ζ ^ l, hab'⟩ : R) = zR ^ k * zR ^ l := Subtype.ext (by simp [zR])
  have e4 : (⟨fam.d (p idx), fam.hd (p idx) (fam.hp idx) (fam.hpN idx)⟩ : R) =
      zR ^ k' * zR ^ l' := Subtype.ext (by simp [zR, hd'])
  rw [e1, e2] at hφ1
  rw [e3, e4] at hφ2
  have k1 := congrArg Subtype.val (hinj_add k l k' l' hφ1)
  have k2 := congrArg Subtype.val (hinj_mul k l k' l' hφ2)
  simp only [zR, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow] at k1 k2
  exact ⟨by rw [htr, k1, ht'], by rw [hdet, k2, hd']⟩

private theorem finite_setOf_prime_exists_apply_eq (R : Subalgebra ℤ ℂ) [Module.Finite ℤ R]
    (z w : R) :
    {ℓ : ℕ | ℓ.Prime ∧ z ≠ w ∧ ∃ φ : R →+* ZMod ℓ, φ z = φ w}.Finite := by
  by_cases hzw : z = w
  · convert Set.finite_empty
    ext ℓ
    simp [hzw]
  · refine (finite_setOf_prime_exists_apply_eq_zero R (sub_ne_zero.mpr hzw)).subset ?_
    rintro ℓ ⟨hℓ, -, φ, hφ⟩
    exact ⟨hℓ, φ, by rw [map_sub, hφ, sub_self]⟩

/-- Two complex lifts at distinct good primes, with residual factorizations and matching
trace/determinant data away from their respective excluded primes. -/
public theorem exists_pair_complex_trace_frobenius_eq_of_forall_residual
    {G : Type*} [Group G] {N : ℕ} {R : Subalgebra ℤ ℂ} [Module.Finite ℤ R]
    {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hζR : ζ ∈ R)
    {ι : Type*} {p : ι → ℕ} {g : ι → G} {I : ι → Set G} {bad : ℕ → Set ι}
    (fam : TraceAssemblyData G N R m ι p g I bad) :
    ∃ (ℓ₀ ℓ₁ : ℕ) (hℓ₀ : ℓ₀.Prime) (hℓ₁ : ℓ₁.Prime), ℓ₀ ≠ ℓ₁ ∧
      ∃ (φ₀ : R →+* ZMod ℓ₀) (φ₁ : R →+* ZMod ℓ₁)
        (ρ₀ ρ₁ : G →* GL (Fin 2) ℂ)
        (ρG₀ : MonoidHom.range (fam.ρbar ℓ₀ hℓ₀ φ₀) →* GL (Fin 2) ℂ)
        (ρG₁ : MonoidHom.range (fam.ρbar ℓ₁ hℓ₁ φ₁) →* GL (Fin 2) ℂ),
        ρ₀ = ρG₀.comp (fam.ρbar ℓ₀ hℓ₀ φ₀).rangeRestrict ∧
          ρ₁ = ρG₁.comp (fam.ρbar ℓ₁ hℓ₁ φ₁).rangeRestrict ∧
          (∀ i, i ∉ bad ℓ₀ → ∀ x ∈ I i, ρ₀ x = 1) ∧
          (∀ i, i ∉ bad ℓ₁ → ∀ x ∈ I i, ρ₁ x = 1) ∧
          (∀ i, i ∉ bad ℓ₀ →
            ((ρ₀ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
                fam.t (p i) ∧
              ((ρ₀ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
                fam.d (p i)) ∧
          ∀ i, i ∉ bad ℓ₁ →
            ((ρ₁ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
                fam.t (p i) ∧
              ((ρ₁ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
                fam.d (p i) := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  set zR : R := ⟨ζ, hζR⟩ with hzR
  have hzm : zR ^ m = 1 := Subtype.ext (by simp [zR, hζ.pow_eq_one])
  have hzmod : ∀ k : ℕ, zR ^ k = zR ^ (k % m) := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hzm, one_pow, mul_one]
  let box : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let Zfin : Finset R :=
    box.image (fun ij => zR ^ ij.1 + zR ^ ij.2) ∪
      box.image (fun ij => zR ^ ij.1 * zR ^ ij.2)
  have hbox : ∀ k l : ℕ, (k % m, l % m) ∈ box := fun k l =>
    Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt k hm), Finset.mem_range.mpr (Nat.mod_lt l hm)⟩
  have hmem_add : ∀ k l : ℕ, zR ^ k + zR ^ l ∈ Zfin := fun k l => by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k % m, l % m), hbox k l, ?_⟩)
    rw [hzmod k, hzmod l]
  have hmem_mul : ∀ k l : ℕ, zR ^ k * zR ^ l ∈ Zfin := fun k l => by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k % m, l % m), hbox k l, ?_⟩)
    rw [hzmod k, hzmod l]
  let Bad : Set ℕ :=
    {ℓ : ℕ | ℓ.Prime ∧ ∃ z ∈ Zfin, ∃ w ∈ Zfin, z ≠ w ∧ ∃ φ : R →+* ZMod ℓ, φ z = φ w}
  have hBad : Bad.Finite := by
    refine (Set.Finite.biUnion (Finset.finite_toSet Zfin) fun z _ =>
      Set.Finite.biUnion (Finset.finite_toSet Zfin) fun w _ =>
        finite_setOf_prime_exists_apply_eq R z w).subset ?_
    rintro ℓ ⟨hℓ, z, hz, w, hw, hzw, φ, hφ⟩
    exact Set.mem_biUnion hz (Set.mem_biUnion hw ⟨hℓ, hzw, φ, hφ⟩)
  let Good : Set ℕ :=
    {ℓ : ℕ | ℓ.Prime ∧ Nonempty (R →+* ZMod ℓ)} \ (Bad ∪ ↑m.primeFactors)
  have hGood : Good.Infinite :=
    (CommRing.infinite_setOf_prime_nonempty_ringHom_zmod_of_moduleFinite_int R).sdiff
      (hBad.union (Finset.finite_toSet _))
  have hgood : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ∈ Good →
      ∃ (φ : R →+* ZMod ℓ) (ρ : G →* GL (Fin 2) ℂ)
        (ρG : MonoidHom.range (fam.ρbar ℓ hℓ φ) →* GL (Fin 2) ℂ),
        ρ = ρG.comp (fam.ρbar ℓ hℓ φ).rangeRestrict ∧
          (∀ i, i ∉ bad ℓ → ∀ x ∈ I i, ρ x = 1) ∧
          ∀ i, i ∉ bad ℓ →
            ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
                fam.t (p i) ∧
              ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
                fam.d (p i) := by
    intro ℓ hℓ hGood
    rcases hGood with ⟨⟨hℓp, ⟨φ⟩⟩, hℓ'⟩
    simp only [Set.mem_union, Finset.mem_coe, Nat.mem_primeFactors, not_or] at hℓ'
    have hℓm : ¬ ℓ ∣ m := fun h => hℓ'.2 ⟨hℓp, h, hm.ne'⟩
    have hinj : ∀ z ∈ Zfin, ∀ w ∈ Zfin, φ z = φ w → z = w := by
      intro z hz w hw hzw
      by_contra hne
      exact hℓ'.1 ⟨hℓp, z, hz, w, hw, hne, φ, hzw⟩
    refine ⟨φ, exists_good_lift hm hζ hζR fam hℓ hℓm φ ?_ ?_⟩
    · intro k l k' l' h
      exact hinj _ (hmem_add k l) _ (hmem_add k' l') h
    · intro k l k' l' h
      exact hinj _ (hmem_mul k l) _ (hmem_mul k' l') h
  obtain ⟨ℓ₀, hℓ₀G⟩ := hGood.nonempty
  obtain ⟨ℓ₁, hℓ₁G, hℓ₁₀⟩ := (hGood.sdiff (Set.finite_singleton ℓ₀)).nonempty
  rw [Set.mem_singleton_iff] at hℓ₁₀
  have hℓ₀ : ℓ₀.Prime := hℓ₀G.1.1
  have hℓ₁ : ℓ₁.Prime := hℓ₁G.1.1
  obtain ⟨φ₀, ρ₀, ρG₀, hρ₀fac, hρ₀I, hρ₀tr⟩ := hgood ℓ₀ hℓ₀ hℓ₀G
  obtain ⟨φ₁, ρ₁, ρG₁, hρ₁fac, hρ₁I, hρ₁tr⟩ := hgood ℓ₁ hℓ₁ hℓ₁G
  exact ⟨ℓ₀, ℓ₁, hℓ₀, hℓ₁, fun h => hℓ₁₀ h.symm, φ₀, φ₁, ρ₀, ρ₁, ρG₀, ρG₁,
    hρ₀fac, hρ₁fac, hρ₀I, hρ₁I, hρ₀tr, hρ₁tr⟩

end DeligneSerre
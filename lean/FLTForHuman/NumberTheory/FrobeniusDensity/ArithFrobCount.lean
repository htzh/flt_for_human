/-
  The arithmetic-Frobenius counting engine shared by the three Chebotarev rows of the analytic tail.

  Three separate pin proofs (rows 4, 5 and 6 of order G1) each carry a copy of the same block: the
  primes of `𝓞 F` above a rational prime `p`, the arithmetic Frobenius at such a prime, and the
  ramification/displacement-ideal machinery that makes the exceptional set finite.  The port writes
  shared mathematics once, so this block is homed here and the three rows import it.

  Contents, section for section (the pin's section names are kept):

  * `OverPrime` — a prime ideal containing `(p : 𝓞 F)` lies over `p`; its residue field has `p`
    elements; the primes over a rational prime are finite, and at most `[F : ℚ]` of them; a prime
    ideal cannot contain two different rational primes.
  * `Ramified` — the displacement ideal of a nontrivial `K`-automorphism is nonzero; the primes with
    nontrivial inertia form a finite set, and so do the rational primes below them.
  * `CountingSets` / `Crude` — `overSet`/`frobSet`/`frobCount` and their cardinality bounds.
  * `Pack` — a `K`-automorphism of a cyclotomic extension is determined by its value at a primitive
    root, and a prime of residue degree one over `p` realises a prescribed `τ` as its arithmetic
    Frobenius.

  Two generalisations over the pin, both prescribed by the engine note:
  * where the pin's row 5 spells the ramification lemmas for a general `K` and its row 6 for `K = ℚ`,
    the general `K` form is declared here (row 6 instantiates `K := ℚ`);
  * `algEquiv_eq_of_apply_eq` is the pin's *general* `Pack` form (`{σ τ : L ≃ₐ[E] L}` in a cyclotomic
    extension of a general base field `E`), not row 2's `[IsCyclotomicExtension {m} K L]`
    specialisation, which `FrobeniusDensity/CyclotomicSplit.lean` keeps private.

  The counting bound `ncard_setOf_isMaximal_natCast_mem_le` is the pin's, but its proof rests on
  `Ideal.card_primesOverFinset_le_finrank`, which v4.34 deprecates together with its whole module.
  The bound is re-derived here from the non-deprecated
  `Ideal.sum_ramification_inertia_eq_finrank` (whose terms are all `≥ 1`), the same route
  `NumberField/TateGlobal/PlaceSum.lean` takes for the identical estimate.

  spec-pin: P2M/Sol/S_NumberField_sub_mul_log_le_tsum_ncard_isArithFrobAt_of_isCyclotomicExtension.lean
  spec-pin: P2M/Sol/S_NumberField_sub_mul_log_le_tsum_ncard_isArithFrobAt.lean
  spec-pin: P2M/Sol/S_GaloisRep_sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective.lean
-/
module

public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace NumberField

namespace FrobCount

open IsDedekindDomain

-- The `𝓞 K`-action of `Gal(L/K)` sits below the generic `Subring` action, so the priority bump is
-- needed for `IsArithFrobAt`/`Ideal.inertia` at a prime of `𝓞 L` to elaborate at all.
attribute [local instance 1001] NumberField.RingOfIntegers.instMulSemiringAction

/-! ## Primes over a rational prime -/

section OverPrime

variable (F : Type*) [Field F]

theorem under_eq_of_natCast_mem {q : ℕ} (hq : q.Prime) {Q : Ideal (𝓞 F)} (hQ : Q ≠ ⊤)
    (hqQ : (q : 𝓞 F) ∈ Q) : Q.under ℤ = Ideal.span {(q : ℤ)} := by
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).irreducible
  have h1 : Ideal.span {(q : ℤ)} ≤ Q.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap,
      map_natCast]
    exact hqQ
  exact (hmax.eq_of_le (Ideal.comap_ne_top _ hQ) h1).symm

theorem card_quotient_under_of_natCast_mem {q : ℕ} (hq : q.Prime) {Q : Ideal (𝓞 F)}
    (hQ : Q ≠ ⊤) (hqQ : (q : 𝓞 F) ∈ Q) : Nat.card (ℤ ⧸ Q.under ℤ) = q := by
  rw [under_eq_of_natCast_mem F hq hQ hqQ,
    Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv, Nat.card_zmod]

variable [NumberField F]

theorem ne_bot_of_natCast_mem {q : ℕ} (hq : q.Prime) {Q : Ideal (𝓞 F)}
    (hqQ : (q : 𝓞 F) ∈ Q) : Q ≠ ⊥ := by
  intro hbot
  have hq0 : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  exact hq0 (by simpa [hbot] using hqQ)

theorem isMaximal_of_isPrime_of_natCast_mem {q : ℕ} (hq : q.Prime) {Q : Ideal (𝓞 F)}
    (hQ : Q.IsPrime) (hqQ : (q : 𝓞 F) ∈ Q) : Q.IsMaximal :=
  hQ.isMaximal (ne_bot_of_natCast_mem F hq hqQ)

theorem finite_setOf_isPrime_le {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    {Q : Ideal (𝓞 F) | Q.IsPrime ∧ I ≤ Q}.Finite := by
  have : Finite ((𝓞 F) ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  have : Finite (Ideal ((𝓞 F) ⧸ I)) :=
    Finite.of_injective (fun J : Ideal ((𝓞 F) ⧸ I) => (J : Set ((𝓞 F) ⧸ I)))
      fun _ _ h => SetLike.coe_injective h
  refine Set.Finite.of_finite_image (f := fun Q => Q.map (Ideal.Quotient.mk I))
    (Set.toFinite _) ?_
  rintro Q₁ ⟨-, hIQ₁⟩ Q₂ ⟨-, hIQ₂⟩ heq
  have key : ∀ Q : Ideal (𝓞 F), I ≤ Q →
      (Q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = Q := by
    intro Q hIQ
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIQ]
  rw [← key Q₁ hIQ₁, ← key Q₂ hIQ₂]
  exact congrArg _ heq

theorem finite_setOf_isMaximal_natCast_mem {p : ℕ} (hp : p.Prime) :
    {P : Ideal (𝓞 F) | P.IsMaximal ∧ (p : 𝓞 F) ∈ P}.Finite := by
  refine (finite_setOf_isPrime_le F (I := Ideal.span {(p : 𝓞 F)}) ?_).subset ?_
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  · rintro P ⟨hP, hpP⟩
    exact ⟨hP.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr hpP⟩

omit [NumberField F] in
theorem subsingleton_setOf_prime_natCast_mem {Q : Ideal (𝓞 F)} (hQ : Q ≠ ⊤) :
    {ℓ : ℕ | ℓ.Prime ∧ (ℓ : 𝓞 F) ∈ Q}.Subsingleton := by
  rintro ℓ ⟨hℓ, hℓQ⟩ ℓ' ⟨hℓ', hℓ'Q⟩
  by_contra hne
  apply hQ
  rw [Ideal.eq_top_iff_one]
  have hcop : Nat.Coprime ℓ ℓ' := (Nat.coprime_primes hℓ hℓ').mpr hne
  have hbezout : (1 : ℤ) = ℓ * Nat.gcdA ℓ ℓ' + ℓ' * Nat.gcdB ℓ ℓ' := by
    have := Nat.gcd_eq_gcd_ab ℓ ℓ'
    rwa [hcop, Nat.cast_one] at this
  have : (1 : 𝓞 F) = (ℓ : 𝓞 F) * (algebraMap ℤ (𝓞 F) (Nat.gcdA ℓ ℓ')) +
      (ℓ' : 𝓞 F) * (algebraMap ℤ (𝓞 F) (Nat.gcdB ℓ ℓ')) := by
    have := congrArg (algebraMap ℤ (𝓞 F)) hbezout
    push_cast at this ⊢
    simpa using this
  rw [this]
  exact Q.add_mem (Q.mul_mem_right _ hℓQ) (Q.mul_mem_right _ hℓ'Q)

end OverPrime

/-! ## The exceptional set: ramification -/

section Ramified

variable (K F : Type*) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]

omit [NumberField K] in
theorem exists_smul_ne_of_ne_one {ι : F ≃ₐ[K] F} (hι : ι ≠ 1) :
    ∃ x : 𝓞 F, ι • x ≠ x := by
  by_contra hcon'
  have hcon : ∀ x : 𝓞 F, ι • x = x := fun x => not_not.mp fun h => hcon' ⟨x, h⟩
  refine hι (AlgEquiv.ext fun z => ?_)
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (K := F) z
  have hx : ι (algebraMap (𝓞 F) F x) = algebraMap (𝓞 F) F x := congrArg (algebraMap (𝓞 F) F)
    (hcon x)
  have hy' : ι (algebraMap (𝓞 F) F y) = algebraMap (𝓞 F) F y := congrArg (algebraMap (𝓞 F) F)
    (hcon y)
  rw [← hxy, map_div₀, hx, hy', AlgEquiv.one_apply]

def displacementIdeal (ι : F ≃ₐ[K] F) : Ideal (𝓞 F) :=
  Ideal.span (Set.range fun x : 𝓞 F => ι • x - x)

omit [NumberField K] in
theorem displacementIdeal_ne_bot {ι : F ≃ₐ[K] F} (hι : ι ≠ 1) :
    displacementIdeal K F ι ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_smul_ne_of_ne_one K F hι
  intro hbot
  exact hx (sub_eq_zero.mp (Ideal.span_eq_bot.mp hbot _ ⟨x, rfl⟩))

omit [NumberField K] [NumberField F] in
theorem displacementIdeal_le_iff {ι : F ≃ₐ[K] F} {Q : Ideal (𝓞 F)} :
    displacementIdeal K F ι ≤ Q ↔ ι ∈ Q.inertia (F ≃ₐ[K] F) := by
  rw [displacementIdeal, Ideal.span_le]
  constructor
  · intro h x
    exact h ⟨x, rfl⟩
  · rintro h - ⟨x, rfl⟩
    exact h x

theorem finite_setOf_inertia_ne_bot :
    {Q : Ideal (𝓞 F) | Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.inertia (F ≃ₐ[K] F) ≠ ⊥}.Finite := by
  have : Finite (F ≃ₐ[K] F) := inferInstance
  have hsub : {Q : Ideal (𝓞 F) | Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.inertia (F ≃ₐ[K] F) ≠ ⊥} ⊆
      ⋃ ι ∈ {ι : F ≃ₐ[K] F | ι ≠ 1},
        {Q : Ideal (𝓞 F) | Q.IsPrime ∧ displacementIdeal K F ι ≤ Q} := by
    rintro Q ⟨hQp, -, hQi⟩
    obtain ⟨ι, hιQ, hι1⟩ := (Q.inertia (F ≃ₐ[K] F)).bot_or_exists_ne_one.resolve_left hQi
    refine Set.mem_biUnion (show (ι : F ≃ₐ[K] F) ∈ {ι : F ≃ₐ[K] F | ι ≠ 1} from ?_) ?_
    · simpa using hι1
    · exact ⟨hQp, displacementIdeal_le_iff K F |>.mpr hιQ⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) ?_) hsub
  intro ι hι
  exact Set.Finite.subset (finite_setOf_isPrime_le F (displacementIdeal_ne_bot K F hι))
    fun Q hQ => ⟨hQ.1, hQ.2⟩

theorem finite_ramifiedPrimes :
    {ℓ : ℕ | ℓ.Prime ∧ ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q ≠ ⊥ ∧
      Q.inertia (F ≃ₐ[K] F) ≠ ⊥ ∧ (ℓ : 𝓞 F) ∈ Q}.Finite := by
  have hsub : {ℓ : ℕ | ℓ.Prime ∧ ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q ≠ ⊥ ∧
      Q.inertia (F ≃ₐ[K] F) ≠ ⊥ ∧ (ℓ : 𝓞 F) ∈ Q} ⊆
      ⋃ Q ∈ {Q : Ideal (𝓞 F) | Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.inertia (F ≃ₐ[K] F) ≠ ⊥},
        {ℓ : ℕ | ℓ.Prime ∧ (ℓ : 𝓞 F) ∈ Q} := by
    rintro ℓ ⟨hℓ, Q, hQp, hQb, hQi, hℓQ⟩
    exact Set.mem_biUnion ⟨hQp, hQb, hQi⟩ ⟨hℓ, hℓQ⟩
  refine Set.Finite.subset (Set.Finite.biUnion (finite_setOf_inertia_ne_bot K F) ?_) hsub
  rintro Q ⟨hQp, -, -⟩
  exact (subsingleton_setOf_prime_natCast_mem F hQp.ne_top).finite

def ramifiedPrimes : Finset ℕ := (finite_ramifiedPrimes K F).toFinset

theorem inertia_eq_bot_of_notMem {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hram : ℓ ∉ ramifiedPrimes K F) {Q : Ideal (𝓞 F)} [Q.IsPrime]
    (hℓQ : (ℓ : 𝓞 F) ∈ Q) : Q.inertia (F ≃ₐ[K] F) = ⊥ := by
  by_contra hne
  exact hram ((finite_ramifiedPrimes K F).mem_toFinset.mpr
    ⟨hℓ, Q, inferInstance, ne_bot_of_natCast_mem F hℓ hℓQ, hne, hℓQ⟩)

end Ramified

/-! ## Counting the primes above a rational prime -/

section CountingSets

variable (F : Type*) [Field F] [NumberField F]

def overSet (p : ℕ) : Set (Ideal (𝓞 F)) := {P | P.IsMaximal ∧ (p : 𝓞 F) ∈ P}

theorem overSet_finite {p : ℕ} (hp : p.Prime) : (overSet F p).Finite :=
  finite_setOf_isMaximal_natCast_mem F hp

end CountingSets

section FrobeniusSets

variable (F : Type*) [Field F] [NumberField F] {G : Type*} [Group G] [MulSemiringAction G F]

def frobSet (g : G) (p : ℕ) : Set (Ideal (𝓞 F)) :=
  {P | P.IsMaximal ∧ (p : 𝓞 F) ∈ P ∧ IsArithFrobAt ℤ g P}

def frobCount (g : G) (p : ℕ) : ℕ := (frobSet F g p).ncard

omit [NumberField F] in
theorem frobSet_subset (g : G) (p : ℕ) : frobSet F g p ⊆ overSet F p :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem frobSet_finite (g : G) {p : ℕ} (hp : p.Prime) : (frobSet F g p).Finite :=
  (overSet_finite F hp).subset (frobSet_subset F g p)

end FrobeniusSets

/-! ## The counting bound -/

section Crude

variable (F : Type*) [Field F] [NumberField F]

theorem ncard_overSet_le {p : ℕ} (hp : p.Prime) :
    (overSet F p).ncard ≤ Module.finrank ℚ F := by
  classical
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hsub : overSet F p ⊆ ↑(IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)) := by
    rintro P ⟨hP, hpP⟩
    rw [IsDedekindDomain.coe_primesOverFinset hne]
    exact ⟨hP.isPrime, ⟨(under_eq_of_natCast_mem F hp hP.ne_top hpP).symm⟩⟩
  -- `Ideal.card_primesOverFinset_le_finrank` is deprecated in v4.34.0 along with its whole module;
  -- the bound is re-derived from `Ideal.sum_ramification_inertia_eq_finrank`, whose terms are `≥ 1`.
  have hcard : (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)).card
      = Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := by
    rw [← Set.ncard_coe_finset (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)),
      IsDedekindDomain.coe_primesOverFinset (p := Ideal.span {(p : ℤ)}) hne (𝓞 F),
      Set.fintypeCard_eq_ncard]
  have hbound : (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)).card
      ≤ Module.finrank ℚ F := by
    rw [hcard, ← RingOfIntegers.rank (K := F)]
    calc Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F))
        = ∑ _ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), 1 := by simp
      _ ≤ ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
            Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
          refine Finset.sum_le_sum fun Q _ => ?_
          exact Nat.one_le_iff_ne_zero.mpr
            (mul_ne_zero (Ideal.ramificationIdx_pos (q := Q.1) (R := ℤ)).ne'
              (Ideal.inertiaDeg_pos (q := Q.1) (R := ℤ)).ne')
      _ = Module.finrank ℤ (𝓞 F) :=
          Ideal.sum_ramification_inertia_eq_finrank (p := Ideal.span {(p : ℤ)}) (S := 𝓞 F)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact hbound

theorem ncard_setOf_isMaximal_natCast_mem_le {p : ℕ} (hp : p.Prime) :
    {P : Ideal (𝓞 F) | P.IsMaximal ∧ (p : 𝓞 F) ∈ P}.ncard ≤ Module.finrank ℚ F :=
  ncard_overSet_le F hp

end Crude

section CrudeFrob

variable (F : Type*) [Field F] [NumberField F] {G : Type*} [Group G] [MulSemiringAction G F]

theorem frobCount_le (g : G) {p : ℕ} (hp : p.Prime) : frobCount F g p ≤ Module.finrank ℚ F :=
  (Set.ncard_le_ncard (frobSet_subset F g p) (overSet_finite F hp)).trans (ncard_overSet_le F hp)

end CrudeFrob

/-! ## The packing lemma: a degree-one prime realising a prescribed Frobenius -/

section Pack

variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
  (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} E L]

omit [NumberField E] [NumberField L] in
theorem algEquiv_eq_of_apply_eq {ζ : L} (hζ : IsPrimitiveRoot ζ m) {σ τ : L ≃ₐ[E] L}
    (h : σ ζ = τ ζ) : σ = τ := by
  apply hζ.autToPow_injective E
  have hσ := hζ.autToPow_spec E σ
  have hτ := hζ.autToPow_spec E τ
  have hpow : ζ ^ ((hζ.autToPow E σ : ZMod m)).val = ζ ^ ((hζ.autToPow E τ : ZMod m)).val := by
    rw [hσ, hτ, h]
  have hval := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow
  exact Units.ext (ZMod.val_injective m hval)

omit [NumberField E] [NumberField L] [IsCyclotomicExtension {m} E L] in
theorem apply_eq_pow_of_cast_eq {ζ : L} (hζ : IsPrimitiveRoot ζ m) (τ : L ≃ₐ[E] L) {p : ℕ}
    (h : (p : ZMod m) = ((hζ.autToPow E τ : (ZMod m)ˣ) : ZMod m)) : τ ζ = ζ ^ p := by
  have hspec := hζ.autToPow_spec E τ
  rw [← h, ZMod.val_natCast] at hspec
  rw [← hspec]
  conv_rhs => rw [← Nat.mod_add_div p m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem exists_isArithFrobAt_int [IsGalois E L] {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    (τ : L ≃ₐ[E] L) {p : ℕ} (hp : p.Prime) (v : Ideal (𝓞 E)) [hv : v.IsMaximal]
    (hvp : Ideal.absNorm v = p) (hτ : τ ζ = ζ ^ p) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 L) ∈ Q ∧ Q.under (𝓞 E) = v ∧ IsArithFrobAt ℤ τ Q := by
  have hcop : p.Coprime m := by
    have hprim : IsPrimitiveRoot (ζ ^ p) m := by
      rw [← hτ]
      exact hζ.map_of_injective τ.injective
    exact (hζ.pow_iff_coprime (NeZero.pos m) p).mp hprim
  have hker : RingHom.ker (algebraMap (𝓞 E) (𝓞 L)) ≤ v := by
    have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 L)) := by
      intro x y hxy
      have h' : algebraMap (𝓞 E) L x = algebraMap (𝓞 E) L y := by
        rw [IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L,
          IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L, hxy]
      rw [IsScalarTower.algebraMap_apply (𝓞 E) E L, IsScalarTower.algebraMap_apply (𝓞 E) E L] at h'
      exact RingOfIntegers.coe_injective ((algebraMap E L).injective h')
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQmax, hQv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral v hker
  have : Q.IsMaximal := hQmax
  have hunder : Q.under (𝓞 E) = v := hQv
  have hpv : (p : 𝓞 E) ∈ v := by rw [← hvp]; exact Ideal.absNorm_mem v
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have : algebraMap (𝓞 E) (𝓞 L) (p : 𝓞 E) ∈ Q := by
      rw [← Ideal.mem_comap]
      show (p : 𝓞 E) ∈ Q.under (𝓞 E)
      rw [hunder]
      exact hpv
    rwa [map_natCast] at this
  have hcardE : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = p := by
    rw [hunder, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hvp]
  have hQtop : Q ≠ ⊤ := hQmax.ne_top
  have hcardZ : Nat.card (ℤ ⧸ Q.under ℤ) = p := card_quotient_under_of_natCast_mem L hp hQtop hpQ
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro hm
    have hmZ : (m : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hm
    rw [under_eq_of_natCast_mem L hp hQtop hpQ, Ideal.mem_span_singleton] at hmZ
    have hpm : p ∣ m := by exact_mod_cast hmZ
    have hp1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl p) hpm
    exact hp.one_lt.ne' hp1
  have : Finite (𝓞 L ⧸ Q) := Q.finiteQuotientOfFreeOfNeBot (by
    rintro rfl
    have : (p : 𝓞 L) = 0 := (Ideal.mem_bot).mp hpQ
    exact hp.ne_zero (by exact_mod_cast this))
  set φ : L ≃ₐ[E] L := arithFrobAt (𝓞 E) (L ≃ₐ[E] L) Q with hφdef
  have hφ : IsArithFrobAt (𝓞 E) φ Q := IsArithFrobAt.arithFrobAt (𝓞 E) (L ≃ₐ[E] L) Q
  set ζ' : 𝓞 L := hζ.toInteger with hζ'def
  have hζ'pow : ζ' ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hφζ' : φ • ζ' = ζ' ^ p := by
    have h := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hφ hζ'pow hmQ
    rw [hcardE] at h
    exact h
  have hφζ : φ ζ = ζ ^ p := by
    have h := congrArg (fun x : 𝓞 L => (x : L)) hφζ'
    simp only [map_pow] at h
    simp [hζ'def] at h
    exact h
  have hφτ : φ = τ := algEquiv_eq_of_apply_eq m hζ (hφζ.trans hτ.symm)
  refine ⟨Q, hQmax, hpQ, hunder, ?_⟩
  intro x
  have hx := hφ x
  rw [hcardE, hφτ] at hx
  rw [hcardZ]
  exact hx

end Pack

end FrobCount

end NumberField

/-
# Weierstrass semigroups and gaps on a function field

This module defines the Weierstrass semigroup `H(p)` of pole orders at a place
`p : Place ℂ F`, its gap set, the Weierstrass-point predicate, and the hyperelliptic
predicate for a one-variable function field `F` over `ℂ`.

## Instantiation route

We use the concrete `Place ℂ F` route, on top of `Surface.lean`:

* `F` has the same function-field datum `[Field F] [Algebra ℂ F] [IsFunctionField ℂ F]`
  used to build the complex manifold `Place ℂ F` in
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean`;
* the order function is the existing `Place.ord` from
  `FLTForHuman/AlgebraicCurve/Defs/Place.lean`;
* the genus is the existing `AlgebraicCurve.genus ℂ F` from
  `FLTForHuman/AlgebraicCurve/Defs/CanonicalDivisor.lean`, using the
  `HasCanonicalDivisor` instance derived from `IsFunctionField` in `Surface.lean`.

The definitions are independent of any choice of manifold structure on `Place ℂ F`;
only the order function and the genus enter. For a fixed place `p` and `n : ℕ`, we say
that `n` is a pole order at `p` if there is a nonzero `f : F` which is regular away
from `p` and has a pole of exact order `n` at `p`:
`∀ q ≠ p, 0 ≤ q.ord f` and `p.ord f = -(n : ℤ)`. This is the standard Weierstrass
semigroup `H(p)`.

The gap set is truncated to `Finset.Icc 1 (2 * genus ℂ F)`; this is a finite
definition that does not require the Riemann–Roch gap theorem, and for a curve of
genus `g` the genuine gaps are contained in `{1, ..., 2g - 1}`. The
`IsHyperelliptic` predicate includes the standard restriction `2 ≤ genus ℂ F`, so it
does not misclassify genus `0` or `1` curves.

## Main results

* `weierstrassGaps_card_eq_genus` / `weierstrassGaps_card_le_genus`: the Weierstrass gap
  set has exactly `genus ℂ F` elements (in particular at most the genus).  This follows
  from Riemann–Roch at `2g • P` and the one-step bound `ℓ(nP) ≤ ℓ((n-1)P) + 1`.
* `weierstrassGaps_card_le_genus_of_eulerStep`: the same bound derived from the
  cover-level Euler step of `EulerCharacteristic.lean`, conditional on the
  finite-dimensionality of the cover-dependent Čech `H¹` groups and on the
  identification of the Čech `H¹` of `O_X` with the genus.

The gap theorems are stated for `F : Type` (universe `0`), the universe of the
concrete sheaf layer in `SixTerm.lean`.
-/
module

public import FLTForHuman.RiemannSurface.EulerCharacteristic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve
open KaehlerDifferential

namespace RiemannSurface.Weierstrass

open RiemannSurface.SixTerm
open RiemannSurface.EulerCharacteristic
open RiemannSurface.Sheaf

/-- `n` is a pole order at `p` if some nonzero function `f : F` is regular away from
`p` and has a pole of exact order `n` at `p`. In order notation:
`∀ q ≠ p, 0 ≤ q.ord f` and `p.ord f = -(n : ℤ)`. -/
def IsPoleOrder (F : Type*) [Field F] [Algebra ℂ F]
    (p : Place ℂ F) (n : ℕ) : Prop :=
  ∃ f : F, f ≠ 0 ∧ (∀ q : Place ℂ F, q ≠ p → 0 ≤ q.ord f) ∧
    p.ord f = -(n : ℤ)

/-- The Weierstrass semigroup `H(p)` of pole orders at `p`, as an additive
submonoid of `ℕ`.

`0` is realized by the constant function `1`, and addition comes from multiplication
of functions: if `f` and `g` have pole orders `a` and `b` at `p` and are regular away
from `p`, then `f * g` has pole order `a + b` at `p` and is regular away from `p`,
using `Place.ord_mul`. -/
def weierstrassSemigroup (F : Type*) [Field F] [Algebra ℂ F]
    (p : Place ℂ F) : AddSubmonoid ℕ where
  carrier := { n | IsPoleOrder F p n }
  zero_mem' := by
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · intro q _
      simp [q.ord_one]
    · simp [p.ord_one]
  add_mem' := by
    rintro a b ⟨f, hf0, hfreg, hfp⟩ ⟨g, hg0, hgreg, hgp⟩
    refine ⟨f * g, mul_ne_zero hf0 hg0, ?_, ?_⟩
    · intro q hq
      rw [q.ord_mul hf0 hg0]
      exact add_nonneg (hfreg q hq) (hgreg q hq)
    · rw [p.ord_mul hf0 hg0, hfp, hgp]
      push_cast
      ring

@[simp]
lemma mem_weierstrassSemigroup_iff (F : Type*) [Field F] [Algebra ℂ F]
    (p : Place ℂ F) (n : ℕ) :
    n ∈ weierstrassSemigroup F p ↔ IsPoleOrder F p n := Iff.rfl

/-- The Weierstrass gap set of `p`: the integers in `{1, ..., 2 * genus ℂ F}` that
are not pole orders at `p`. This is the finite set of non-semigroup integers in the
truncation range; the true gap set of a genus-`g` curve is contained in
`{1, ..., 2g - 1}`, and its finiteness follows from Riemann–Roch. -/
noncomputable def weierstrassGaps (F : Type*) [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] (p : Place ℂ F) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 * genus ℂ F)).filter fun n => n ∉ weierstrassSemigroup F p

/-- A place `p` is a Weierstrass point if its gap set differs from the generic gap
set `{1, ..., genus ℂ F}`. -/
def IsWeierstrassPoint (F : Type*) [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] (p : Place ℂ F) : Prop :=
  weierstrassGaps F p ≠ Finset.Icc 1 (genus ℂ F)

/-- A function field is hyperelliptic if its genus is at least `2` and some place has
`2` as a pole order. The genus restriction `2 ≤ genus ℂ F` is included because the
naive condition on `2 ∈ H(p)` is not the standard hyperelliptic condition in genus
`0` or `1`. -/
def IsHyperelliptic (F : Type*) [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] : Prop :=
  2 ≤ genus ℂ F ∧ ∃ p : Place ℂ F, (2 : ℕ) ∈ weierstrassSemigroup F p


/-! ## The dictionary between pole orders and dimensions of Riemann–Roch spaces -/

section RiemannRochSteps

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- The coefficient of `n • pointDivisor P` at a place. -/
lemma nsmul_pointDivisor_apply (n : ℕ) (P q : Place ℂ F) :
    (n • pointDivisor P) q = if q = P then (n : ℤ) else 0 := by
  by_cases hq : q = P
  · subst hq
    simp [pointDivisor]
  · rw [ite_eq_right hq]
    simp [pointDivisor, hq]

lemma degree_nsmul_pointDivisor (n : ℕ) (P : Place ℂ F) :
    Divisor.degree (n • pointDivisor P) = (n : ℤ) := by
  rw [map_nsmul, pointDivisor, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed P]
  simp

lemma nsmul_pointDivisor_sub_one (n : ℕ) (hn : 1 ≤ n) (P : Place ℂ F) :
    n • pointDivisor P - pointDivisor P = (n - 1) • pointDivisor P := by
  have hn' : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have h : n • pointDivisor P =
      (n - 1) • pointDivisor P + pointDivisor P := by
    rw [hn']
    exact AddMonoid.nsmul_succ (n - 1) (pointDivisor P)
  calc
    n • pointDivisor P - pointDivisor P
        = ((n - 1) • pointDivisor P + pointDivisor P) - pointDivisor P := by rw [h]
    _ = (n - 1) • pointDivisor P := by abel

lemma nsmul_pointDivisor_mono {m n : ℕ} (hmn : m ≤ n) (P : Place ℂ F) :
    m • pointDivisor P ≤ n • pointDivisor P := by
  rw [Finsupp.le_def]
  intro q
  rw [nsmul_pointDivisor_apply, nsmul_pointDivisor_apply]
  by_cases hq : q = P
  · simp [hq]
    exact_mod_cast hmn
  · simp [hq]

lemma ell_mono_divisor {D E : Divisor ℂ F} (hDE : D ≤ E) :
    ell D ≤ ell E :=
  Submodule.finrank_mono (lSpace_mono hDE)

/-- The one-step upper bound `ℓ(nP) ≤ ℓ((n-1)P) + 1`. -/
lemma ell_nsmul_pointDivisor_step_le (n : ℕ) (hn : 1 ≤ n) (P : Place ℂ F) :
    ell (n • pointDivisor P) ≤ ell ((n - 1) • pointDivisor P) + 1 := by
  have h := ell_le_ell_sub_single_add_deg (K := ℂ) (F := F)
    (n • pointDivisor P) P
  have hsub : n • pointDivisor P - Finsupp.single P 1 =
      (n - 1) • pointDivisor P := by
    simpa [pointDivisor] using nsmul_pointDivisor_sub_one n hn P
  have hdeg : P.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed P
  simpa [hsub, hdeg] using h

lemma ell_zero_eq_one_of_functionField :
    ell (0 : Divisor ℂ F) = 1 :=
  ell_zero_eq_one_of_constantsAreBase
    (riemannRoch_and_constantsAreBase (K := ℂ) (F := F)).2

/-- For `n ≥ 1`, `n` is a pole order at `P` exactly when the dimensions of
`L(nP)` and `L((n-1)P)` differ. -/
lemma mem_weierstrassSemigroup_iff_ell_step (n : ℕ) (hn : 1 ≤ n) (P : Place ℂ F) :
    n ∈ weierstrassSemigroup F P ↔
      ell (n • pointDivisor P) ≠ ell ((n - 1) • pointDivisor P) := by
  constructor
  · intro hnH
    rcases hnH with ⟨f, hf0, hfreg, hfp⟩
    have hmem_n : f ∈ LSpace (n • pointDivisor P) := by
      rw [mem_lSpace_iff_ord]
      right
      intro q
      by_cases hq : q = P
      · subst hq
        rw [nsmul_pointDivisor_apply, ite_eq_left rfl, hfp]
      · have hcoeff : (n • pointDivisor P) q = 0 := by
          rw [nsmul_pointDivisor_apply, ite_eq_right hq]
        rw [hcoeff]
        simpa using hfreg q hq
    have hmem_prev : f ∉ LSpace ((n - 1) • pointDivisor P) := by
      intro hfprev
      have hord := (mem_lSpace_iff_ord.mp hfprev).resolve_left hf0 P
      rw [nsmul_pointDivisor_apply, ite_eq_left rfl, hfp] at hord
      have hcast : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by
        rw [Nat.cast_sub hn]
        norm_num
      rw [hcast] at hord
      linarith
    have hle : LSpace ((n - 1) • pointDivisor P) ≤ LSpace (n • pointDivisor P) :=
      lSpace_mono (nsmul_pointDivisor_mono (Nat.sub_le n 1) P)
    intro hell_eq
    have hsub_eq : LSpace ((n - 1) • pointDivisor P) = LSpace (n • pointDivisor P) :=
      Submodule.eq_of_le_of_finrank_eq hle hell_eq.symm
    apply hmem_prev
    rw [hsub_eq]
    exact hmem_n
  · intro hell_ne
    have hle : LSpace ((n - 1) • pointDivisor P) ≤ LSpace (n • pointDivisor P) :=
      lSpace_mono (nsmul_pointDivisor_mono (Nat.sub_le n 1) P)
    have hnot : ¬ LSpace (n • pointDivisor P) ≤ LSpace ((n - 1) • pointDivisor P) := by
      intro hle'
      have heq : LSpace (n • pointDivisor P) = LSpace ((n - 1) • pointDivisor P) :=
        le_antisymm hle' hle
      have heq' : ell (n • pointDivisor P) = ell ((n - 1) • pointDivisor P) := by
        change Module.finrank ℂ (LSpace (n • pointDivisor P)) =
          Module.finrank ℂ (LSpace ((n - 1) • pointDivisor P))
        rw [heq]
      exact hell_ne heq'
    obtain ⟨f, hf_n, hf_prev⟩ := SetLike.not_le_iff_exists.mp hnot
    have hf0 : f ≠ 0 := by
      intro h0
      apply hf_prev
      rw [h0]
      exact (LSpace _).zero_mem
    have hord_n := (mem_lSpace_iff_ord.mp hf_n).resolve_left hf0
    have hnotP : ¬ (-(((n - 1 : ℕ)) : ℤ) ≤ P.ord f) := by
      intro hPord
      apply hf_prev
      rw [mem_lSpace_iff_ord]
      right
      intro q
      by_cases hq : q = P
      · subst hq
        rw [nsmul_pointDivisor_apply, ite_eq_left rfl]
        exact hPord
      · rw [nsmul_pointDivisor_apply, ite_eq_right hq]
        have hqord := hord_n q
        rwa [nsmul_pointDivisor_apply, ite_eq_right hq] at hqord
    refine ⟨f, hf0, ?_, ?_⟩
    · intro q hq
      have hqord := hord_n q
      rw [nsmul_pointDivisor_apply, ite_eq_right hq] at hqord
      simpa using hqord
    · have hPord : -(n : ℤ) ≤ P.ord f := by
        have := hord_n P
        rwa [nsmul_pointDivisor_apply, ite_eq_left rfl] at this
      have hcast : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by
        rw [Nat.cast_sub hn]
        norm_num
      omega

lemma ell_nsmul_pointDivisor_eq_of_mem (n : ℕ) (hn : 1 ≤ n) (P : Place ℂ F)
    (h : n ∈ weierstrassSemigroup F P) :
    ell (n • pointDivisor P) = ell ((n - 1) • pointDivisor P) + 1 := by
  have hne := (mem_weierstrassSemigroup_iff_ell_step n hn P).mp h
  have hstep := ell_nsmul_pointDivisor_step_le n hn P
  have hmono := ell_mono_divisor (nsmul_pointDivisor_mono (Nat.sub_le n 1) P)
  omega

lemma ell_nsmul_pointDivisor_eq_of_not_mem (n : ℕ) (hn : 1 ≤ n) (P : Place ℂ F)
    (h : n ∉ weierstrassSemigroup F P) :
    ell (n • pointDivisor P) = ell ((n - 1) • pointDivisor P) := by
  by_contra hne
  exact h ((mem_weierstrassSemigroup_iff_ell_step n hn P).mpr hne)

/-- Riemann–Roch at `2g • P`: since `deg (2g • P) = 2g` and the canonical divisor has
degree `2g - 2`, the space `L(K - 2g • P)` vanishes. -/
lemma ell_two_mul_genus_pointDivisor_eq (P : Place ℂ F) :
    ell ((2 * genus ℂ F) • pointDivisor P) = genus ℂ F + 1 := by
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
  have hRR : FunctionFieldRiemannRoch ℂ F := hpair.1
  have hC : ConstantsAreBase ℂ F := hpair.2
  obtain ⟨ω, hω⟩ : ∃ ω : Ω[F⁄ℂ], ω ≠ 0 := exists_ne 0
  have hdegK : Divisor.degree (canonicalDivisorOf hω) = 2 * (genus ℂ F : ℤ) - 2 :=
    degree_canonicalDivisor_eq_of_riemannRoch hRR hC hω
  have hdegD : Divisor.degree ((2 * genus ℂ F) • pointDivisor P) =
      2 * (genus ℂ F : ℤ) := by
    rw [degree_nsmul_pointDivisor]
    push_cast
    ring
  have hneg : Divisor.degree (canonicalDivisorOf hω -
      (2 * genus ℂ F) • pointDivisor P) < 0 := by
    rw [map_sub, hdegK, hdegD]
    have hg : (0 : ℤ) ≤ (genus ℂ F : ℤ) := Int.natCast_nonneg _
    linarith
  have hellK : ell (canonicalDivisorOf hω -
      (2 * genus ℂ F) • pointDivisor P) = 0 :=
    ell_eq_zero_of_degree_neg hneg
  have hD := hRR hω ((2 * genus ℂ F) • pointDivisor P)
  rw [hellK, hdegD] at hD
  have hD' : (ell ((2 * genus ℂ F) • pointDivisor P) : ℤ) =
      (genus ℂ F : ℤ) + 1 := by
    have hD1 : (ell ((2 * genus ℂ F) • pointDivisor P) : ℤ) =
        2 * (genus ℂ F : ℤ) + 1 - (genus ℂ F : ℤ) := by
      simpa using hD
    linarith
  have hellD : (ell ((2 * genus ℂ F) • pointDivisor P) : ℤ) =
      (genus ℂ F + 1 : ℕ) := by
    rw [hD']
    push_cast
    ring
  exact_mod_cast hellD

end RiemannRochSteps


/-! ## Counting plateaux and drops -/

section GapCount

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

private lemma card_plateaus_add (f : ℕ → ℕ) :
    ∀ N : ℕ,
      (∀ n ∈ Finset.Icc 1 N, f n = f (n - 1) ∨ f n = f (n - 1) + 1) →
      (((Finset.Icc 1 N).filter fun n => f n = f (n - 1)).card : ℤ) +
        ((f N : ℤ) - (f 0 : ℤ)) = (N : ℤ) := by
  intro N
  induction N with
  | zero =>
    intro _
    simp
  | succ N ih =>
    intro hstep
    have hprev : ∀ n ∈ Finset.Icc 1 N,
        f n = f (n - 1) ∨ f n = f (n - 1) + 1 := by
      intro n hn
      have h2 : n ≤ N := (Finset.mem_Icc.mp hn).2
      exact hstep n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by omega⟩)
    have hIH := ih hprev
    have hN1 : f (N + 1) = f N ∨ f (N + 1) = f N + 1 :=
      hstep (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp
    have hcard : (((Finset.Icc 1 (N + 1)).filter fun n => f n = f (n - 1)).card : ℤ) =
        (((Finset.Icc 1 N).filter fun n => f n = f (n - 1)).card : ℤ) +
          (if f (N + 1) = f N then 1 else 0) := by
      rw [hIcc, Finset.filter_insert]
      by_cases heq : f (N + 1) = f N
      · have hp : f (N + 1) = f (N + 1 - 1) := by simpa using heq
        rw [ite_eq_left hp, ite_eq_left heq]
        have hmem : N + 1 ∉ (Finset.Icc 1 N).filter (fun n => f n = f (n - 1)) := by
          simp [hnotmem]
        rw [Finset.card_insert_of_notMem hmem]
        simp
      · have hp : ¬ f (N + 1) = f (N + 1 - 1) := by simpa using heq
        rw [ite_eq_right hp, ite_eq_right heq]
        simp
    rcases hN1 with heq | hsucc
    · have hcard' : (((Finset.Icc 1 (N + 1)).filter fun n => f n = f (n - 1)).card : ℤ) =
          (((Finset.Icc 1 N).filter fun n => f n = f (n - 1)).card : ℤ) + 1 := by
        have := hcard
        rw [ite_eq_left heq] at this
        simpa using this
      have hdiff : (f (N + 1) : ℤ) - (f 0 : ℤ) = (f N : ℤ) - (f 0 : ℤ) := by
        rw [heq]
      rw [hcard', hdiff]
      push_cast
      linarith
    · have hcard' : (((Finset.Icc 1 (N + 1)).filter fun n => f n = f (n - 1)).card : ℤ) =
          (((Finset.Icc 1 N).filter fun n => f n = f (n - 1)).card : ℤ) := by
        have := hcard
        have hne : f (N + 1) ≠ f N := by omega
        rw [ite_eq_right hne] at this
        simpa using this
      have hdiff : (f (N + 1) : ℤ) - (f 0 : ℤ) =
          ((f N : ℤ) - (f 0 : ℤ)) + 1 := by
        rw [hsucc]
        push_cast
        ring
      rw [hcard', hdiff]
      push_cast
      linarith

private lemma card_drops_add (h : ℕ → ℕ) :
    ∀ N : ℕ,
      (∀ n ∈ Finset.Icc 1 N, h n = h (n - 1) ∨ h (n - 1) = h n + 1) →
      (((Finset.Icc 1 N).filter fun n => h (n - 1) = h n + 1).card : ℤ) +
        (h N : ℤ) = (h 0 : ℤ) := by
  intro N
  induction N with
  | zero =>
    intro _
    simp
  | succ N ih =>
    intro hstep
    have hprev : ∀ n ∈ Finset.Icc 1 N,
        h n = h (n - 1) ∨ h (n - 1) = h n + 1 := by
      intro n hn
      have h2 : n ≤ N := (Finset.mem_Icc.mp hn).2
      exact hstep n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by omega⟩)
    have hIH := ih hprev
    have hN1 : h (N + 1) = h N ∨ h N = h (N + 1) + 1 :=
      hstep (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp
    have hcard : (((Finset.Icc 1 (N + 1)).filter fun n => h (n - 1) = h n + 1).card : ℤ) =
        (((Finset.Icc 1 N).filter fun n => h (n - 1) = h n + 1).card : ℤ) +
          (if h N = h (N + 1) + 1 then 1 else 0) := by
      rw [hIcc, Finset.filter_insert]
      by_cases hdrop : h N = h (N + 1) + 1
      · have hp : h (N + 1 - 1) = h (N + 1) + 1 := by simpa using hdrop
        rw [ite_eq_left hp, ite_eq_left hdrop]
        have hmem : N + 1 ∉ (Finset.Icc 1 N).filter (fun n => h (n - 1) = h n + 1) := by
          simp [hnotmem]
        rw [Finset.card_insert_of_notMem hmem]
        simp
      · have hp : ¬ h (N + 1 - 1) = h (N + 1) + 1 := by simpa using hdrop
        rw [ite_eq_right hp, ite_eq_right hdrop]
        simp
    rcases hN1 with hsame | hdropN
    · have hcard' : (((Finset.Icc 1 (N + 1)).filter fun n => h (n - 1) = h n + 1).card : ℤ) =
          (((Finset.Icc 1 N).filter fun n => h (n - 1) = h n + 1).card : ℤ) := by
        have := hcard
        have hne : ¬ h N = h (N + 1) + 1 := by omega
        rw [ite_eq_right hne] at this
        simpa using this
      rw [hcard']
      have hsame' : (h (N + 1) : ℤ) = (h N : ℤ) := by rw [hsame]
      rw [hsame']
      exact hIH
    · have hcard' : (((Finset.Icc 1 (N + 1)).filter fun n => h (n - 1) = h n + 1).card : ℤ) =
          (((Finset.Icc 1 N).filter fun n => h (n - 1) = h n + 1).card : ℤ) + 1 := by
        have := hcard
        rw [ite_eq_left hdropN] at this
        simpa using this
      rw [hcard']
      have hdrop' : (h (N + 1) : ℤ) = (h N : ℤ) - 1 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hdropN
        push_cast at this
        linarith
      rw [hdrop']
      linarith

/-- The Weierstrass gap set is the set of `n` where the dimension of `L(nP)` fails
to increase. -/
lemma weierstrassGaps_eq_filter_ell_plateau (P : Place ℂ F) :
    weierstrassGaps F P =
      (Finset.Icc 1 (2 * genus ℂ F)).filter
        (fun n => ell (n • pointDivisor P) = ell ((n - 1) • pointDivisor P)) := by
  classical
  unfold weierstrassGaps
  apply Finset.filter_congr
  intro n hn
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [mem_weierstrassSemigroup_iff_ell_step n h1 P]
  simp

/-- **The Weierstrass gap count.**  The number of gaps of a place on a function field
over `ℂ` is exactly the genus.  This follows from Riemann–Roch at `2g • P` and the
one-step bound `ℓ(nP) ≤ ℓ((n-1)P) + 1`. -/
theorem weierstrassGaps_card_eq_genus (P : Place ℂ F) :
    (weierstrassGaps F P).card = genus ℂ F := by
  classical
  set g := genus ℂ F with hg
  set f : ℕ → ℕ := fun n => ell (n • pointDivisor P) with hf
  have hstep : ∀ n ∈ Finset.Icc 1 (2 * g),
      f n = f (n - 1) ∨ f n = f (n - 1) + 1 := by
    intro n hn
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    by_cases hH : n ∈ weierstrassSemigroup F P
    · right
      simpa [hf] using ell_nsmul_pointDivisor_eq_of_mem n h1 P hH
    · left
      simpa [hf] using ell_nsmul_pointDivisor_eq_of_not_mem n h1 P hH
  have hcard := card_plateaus_add f (2 * g) hstep
  have hfN : f (2 * g) = g + 1 := by
    simpa [hf, hg] using ell_two_mul_genus_pointDivisor_eq P
  have hf0 : f 0 = 1 := by
    simpa [hf] using ell_zero_eq_one_of_functionField (F := F)
  have hgaps : ((weierstrassGaps F P).card : ℤ) + (g : ℤ) = 2 * (g : ℤ) := by
    rw [weierstrassGaps_eq_filter_ell_plateau P]
    have hfilt : (Finset.Icc 1 (2 * g)).filter
        (fun n => ell (n • pointDivisor P) = ell ((n - 1) • pointDivisor P)) =
        (Finset.Icc 1 (2 * g)).filter (fun n => f n = f (n - 1)) := rfl
    rw [hfilt]
    have hcard' := hcard
    rw [hfN, hf0] at hcard'
    push_cast at hcard'
    linarith
  have hcardZ : ((weierstrassGaps F P).card : ℤ) = (g : ℤ) := by linarith
  exact_mod_cast hcardZ

/-- The gap-count bound `#gaps ≤ g`. -/
theorem weierstrassGaps_card_le_genus (P : Place ℂ F) :
    (weierstrassGaps F P).card ≤ genus ℂ F :=
  le_of_eq (weierstrassGaps_card_eq_genus P)

/-- Conditional Euler-step version of the gap bound.  The hypothesis `hFin` is the
finite-dimensionality of the cover-dependent Čech `H¹` groups for the fixed cover
`fixedPrincipalCover P`; `hH1_zero` identifies the Čech `H¹` of `O_X` on that cover
with the genus.  These are the two inputs not supplied by the local six-term sequence
alone. -/
theorem weierstrassGaps_card_le_genus_of_eulerStep (P : Place ℂ F)
    (hFin : ∀ n : ℕ, n ≤ 2 * genus ℂ F →
      FiniteDimensional ℂ (CechH1 (divisorSheaf (n • pointDivisor P))
        (fixedPrincipalCover P)))
    (hH1_zero : Module.finrank ℂ
      (CechH1 (divisorSheaf (0 : Divisor ℂ F)) (fixedPrincipalCover P)) =
        genus ℂ F) :
    (weierstrassGaps F P).card ≤ genus ℂ F := by
  classical
  set g := genus ℂ F with hg
  set f : ℕ → ℕ := fun n => ell (n • pointDivisor P) with hf
  set h : ℕ → ℕ := fun n => Module.finrank ℂ
    (CechH1 (divisorSheaf (n • pointDivisor P)) (fixedPrincipalCover P)) with hh
  have hEuler : ∀ n ∈ Finset.Icc 1 (2 * g),
      (f n : ℤ) - (f (n - 1) : ℤ) + (h (n - 1) : ℤ) - (h n : ℤ) = 1 := by
    intro n hn
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hle2 : n ≤ 2 * g := (Finset.mem_Icc.mp hn).2
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel h1
    haveI : FiniteDimensional ℂ (CechH1 (divisorSheaf ((n - 1) • pointDivisor P))
        (fixedPrincipalCover P)) := hFin (n - 1) (by omega)
    haveI : FiniteDimensional ℂ
        (CechH1 (divisorSheaf (((n - 1) + 1) • pointDivisor P))
          (fixedPrincipalCover P)) := by
      rw [hn1]
      exact hFin n hle2
    have hE := eulerStep_divisorFixedCover_nsmul (n - 1) P
    rw [hn1] at hE
    simpa [f, h] using hE
  have hfstep : ∀ n ∈ Finset.Icc 1 (2 * g),
      f n = f (n - 1) ∨ f n = f (n - 1) + 1 := by
    intro n hn
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hmono := ell_mono_divisor (nsmul_pointDivisor_mono (Nat.sub_le n 1) P)
    have hle := ell_nsmul_pointDivisor_step_le n h1 P
    dsimp [f]
    omega
  have hgap_drop : ∀ n ∈ Finset.Icc 1 (2 * g),
      (f n = f (n - 1)) ↔ (h (n - 1) = h n + 1) := by
    intro n hn
    have hE := hEuler n hn
    constructor <;> intro heq <;> omega
  have hstep_h : ∀ n ∈ Finset.Icc 1 (2 * g),
      h n = h (n - 1) ∨ h (n - 1) = h n + 1 := by
    intro n hn
    rcases hfstep n hn with hfeq | hfsucc
    · right
      exact (hgap_drop n hn).mp hfeq
    · left
      have hE := hEuler n hn
      omega
  have hgaps_filter : weierstrassGaps F P =
      (Finset.Icc 1 (2 * g)).filter (fun n => h (n - 1) = h n + 1) := by
    rw [weierstrassGaps_eq_filter_ell_plateau P]
    apply Finset.filter_congr
    intro n hn
    simpa [f] using hgap_drop n hn
  have hcard := card_drops_add h (2 * g) hstep_h
  have hcard' : ((weierstrassGaps F P).card : ℤ) + (h (2 * g) : ℤ) = (h 0 : ℤ) := by
    rw [hgaps_filter]
    exact hcard
  have h0 : (h 0 : ℤ) = (g : ℤ) := by
    have hzero : 0 • pointDivisor P = (0 : Divisor ℂ F) := zero_smul ℕ (pointDivisor P)
    have hH1' : Module.finrank ℂ
        (CechH1 (divisorSheaf (0 • pointDivisor P)) (fixedPrincipalCover P)) =
          genus ℂ F := by
      rw [hzero]
      exact hH1_zero
    have := congrArg (fun x : ℕ => (x : ℤ)) hH1'
    simpa [h, hg] using this
  have hleZ : ((weierstrassGaps F P).card : ℤ) ≤ (g : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ (h (2 * g) : ℤ) := Int.natCast_nonneg _
    linarith
  exact_mod_cast hleZ

end GapCount

end RiemannSurface.Weierstrass

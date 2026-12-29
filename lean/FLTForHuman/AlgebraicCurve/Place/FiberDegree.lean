/-
The degree of a fibre: the sum of the orders over the places above a value, and the cardinality of an unramified fibre.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_sum_fiber_ord_eq_finrank.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_sum_fiber_ord_eq_finrank.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Place_card_fiber_eq_finrank_adjoin_of_ord_eq_one.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_card_fiber_eq_finrank_adjoin_of_ord_eq_one.lean

Both pin files are taken whole (49 + 15 declarations).  Of the 56 distinct declarations
they hold — the pin repeats eight of them in both files — seven are the port's already (the
`Place` evaluation/order calculus listed below), and the remaining 49 stand here: 47
`private` (the pin's prelude, kept `private` as the pin keeps its engine) plus the two
public headlines, at the pin's names.  The pin's `FibreIdentity.sum_fiber_ord_eq_finrank`
/ `solution` pair and its `C0RegionD.card_fiber_eq_finrank` engine therefore survive only
as the `private` engines behind the headlines, as in the pin.

Deviations from the pin are API drift only: the eight `S_`-file copies of the evaluation
block are taken once from the port (below); `if_pos`/`if_neg` are spelled by `simp`/`subst`
(the port's mathlib deprecates them); the pin's one non-linear `omega` step in
`card_fiber_eq_finrank` (from `e * k = 1` and `e * 1 ≤ e * k`) is a `calc` plus a linear
`omega`; `Set.mem_setOf_eq` is `Set.mem_ofPred_eq`; and `Algebra.IsSeparable.of_integral`
is `inferInstance`.  No statement changes.

Promoted at the first consumer (W5), keeping the pin's names and bodies, for
`Place/RamificationFinsum.lean`, which counts `ord − 1` per fibre with the same vocabulary:
`fib`, `poles`, `eFin`, `eInf`, `mem_fib_iff`, `mem_poles_iff`,
`eFin_eq_ramificationIndex`, `eInf_eq_ramificationIndex`.  The module's other 37
declarations stay `private`.

Reuse (the pin's repeated copies of the `Place` calculus are *not* re-proved here):

* `Place.evalAt_sub_algebraMap` / `Place.evalAt_eq_zero_of_ord_pos` /
  `Place.ord_pos_of_evalAt_eq_zero` — `Place/OrdCalculus.lean`
* `Place.isRational_of_isCurveOver` (the pin's `place_isRational`) — `Place/OrdCalculus.lean`
* `Place.ord_algebraMap` (the pin's `ord_algebraMap_eq_zero`) — `Defs/Place.lean`
* `Place.mem_iff_ord_nonneg`, `Place.mem_of_ord_nonneg`, `Place.ord_neg_of_not_mem` —
  `Defs/PushPull.lean`
* `Place.restrict`, `Place.mem_restrict_iff`, `Place.ord_restrict`, `Place.fiber`,
  `Place.mem_fiber`, `Place.ramificationIndex*`, `Place.deg_restrict_mul_inertiaDeg` —
  `Defs/PushPull.lean`
* `Place.evalAt_algebraMap_eq_evalAt_restrict` — `Defs/PlaceEvaluation.lean`
* `Place.sum_ramificationIndex_eq_finrank`, `Place.exists_ord_neg_of_transcendental` —
  `Place/ConstantFieldExtension.lean`
* `Place.isRational_iff_deg_eq_one` — `Defs/PlaceEvaluation.lean`
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open AlgebraicCurve IntermediateField
open Polynomial

namespace FibreOrderCount

variable {F : Type*} [Field F] [Algebra ℂ F]
variable (x : F)

/-- The fibre of `x ↦ Place.evalAt · x` over the value `b`.

Promoted (W5: promote at the first consumer) for `Place/RamificationFinsum.lean`, which
counts `ord − 1` per fibre with the same vocabulary. -/
def fib (b : ℂ) : Set (Place ℂ F) := {w | x ∈ w.toValuationSubring ∧ Place.evalAt w x = b}

/-- The places at which `x` has a pole. -/
def poles : Set (Place ℂ F) := {w | x ∉ w.toValuationSubring}

noncomputable def eFin (w : Place ℂ F) (b : ℂ) : ℕ := (w.ord (x - algebraMap ℂ F b)).toNat

noncomputable def eInf (w : Place ℂ F) : ℕ := (w.ord x⁻¹).toNat

private noncomputable abbrev deg : ℕ := Module.finrank (IntermediateField.adjoin ℂ ({x} : Set F)) F

theorem mem_fib_iff {w : Place ℂ F} {b : ℂ} :
    w ∈ fib x b ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b := Iff.rfl

theorem mem_poles_iff {w : Place ℂ F} : w ∈ poles x ↔ x ∉ w.toValuationSubring := Iff.rfl

private theorem ord_eq_zero_of_evalAt_ne_zero (v : Place ℂ F) {g : F} (hg : g ≠ 0)
    (hmem : g ∈ v.toValuationSubring) (hne : v.evalAt g ≠ 0) : v.ord g = 0 := by
  have h0 : 0 ≤ v.ord g := (v.mem_iff_ord_nonneg hg).mp hmem
  rcases h0.lt_or_eq with h | h
  · exact absurd (v.evalAt_eq_zero_of_ord_pos hg h) hne
  · exact h.symm

private theorem ord_multiset_prod (v : Place ℂ F) (s : Multiset F) (hs : ∀ y ∈ s, y ≠ 0) :
    v.ord s.prod = (s.map v.ord).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Place.ord_one]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ y ∈ s, y ≠ 0 := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hs' 0 h0 rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      v.ord_mul ha hprod, ih hs']

private theorem sum_map_ite_count (t : ℂ) (e : ℤ) (s : Multiset ℂ) :
    (s.map (fun r => if r = t then e else 0)).sum = (s.count t : ℤ) * e := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : a = t
    · subst h
      simp
      ring
    · have h' : ¬ t = a := fun hh => h hh.symm
      simp [h, h']

private theorem ord_aeval (v : Place ℂ F) (hv : v.IsRational) {g : F} (htg : Transcendental ℂ g)
    (hmem : g ∈ v.toValuationSubring) {p : ℂ[X]} (hp : p ≠ 0) :
    v.ord (Polynomial.aeval g p)
      = v.ord (g - algebraMap ℂ F (v.evalAt g)) * p.rootMultiplicity (v.evalAt g) := by
  classical
  have hfr : ∀ r : ℂ, g - algebraMap ℂ F r ≠ 0 := fun r h =>
    htg (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap r)
  have hfactor := (IsAlgClosed.splits (k := ℂ) p).eq_prod_roots
  have hmapeq : (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).map
        (Polynomial.aeval g)
      = p.roots.map (fun r => g - algebraMap ℂ F r) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro r _
    simp
  have h1 : Polynomial.aeval g p
      = algebraMap ℂ F p.leadingCoeff
          * (p.roots.map (fun r => g - algebraMap ℂ F r)).prod := by
    conv_lhs => rw [hfactor]
    rw [map_mul, map_multiset_prod, hmapeq, Polynomial.aeval_C]
  have hmapne : ∀ y ∈ p.roots.map (fun r => g - algebraMap ℂ F r), y ≠ 0 := by
    intro y hy
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hy
    exact hr ▸ hfr r
  have hprodne : (p.roots.map (fun r => g - algebraMap ℂ F r)).prod ≠ 0 :=
    Multiset.prod_ne_zero (fun h0 => hmapne 0 h0 rfl)
  have hlc : algebraMap ℂ F p.leadingCoeff ≠ 0 := by
    simpa using (algebraMap ℂ F).injective.ne (Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [h1, v.ord_mul hlc hprodne, v.ord_algebraMap p.leadingCoeff, zero_add,
    ord_multiset_prod v _ hmapne, Multiset.map_map]
  have hterm : ∀ r ∈ p.roots,
      (v.ord ∘ fun r => g - algebraMap ℂ F r) r
        = if r = v.evalAt g then v.ord (g - algebraMap ℂ F (v.evalAt g)) else 0 := by
    intro r _
    simp only [Function.comp_apply]
    split_ifs with hr
    · rw [hr]
    · apply ord_eq_zero_of_evalAt_ne_zero v (hfr r) (sub_mem hmem (v.algebraMap_mem' r))
      rw [v.evalAt_sub_algebraMap hv hmem r]
      exact _root_.sub_ne_zero.mpr (fun h => hr h.symm)
  rw [Multiset.map_congr rfl hterm, sum_map_ite_count, Polynomial.count_roots]
  ring

private theorem nonneg_mul_of_nonneg_mul {e e' d : ℤ} (he : 0 < e) (he' : 0 < e')
    (h : 0 ≤ e * d) : 0 ≤ e' * d := by
  rcases le_total 0 d with hd | hd
  · exact mul_nonneg he'.le hd
  · rcases hd.lt_or_eq with hd' | hd'
    · exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg he hd'))
    · rw [hd']
      simp

private theorem pos_of_mul_pos_of_pos {e k : ℤ} (he : 0 < e) (h : 0 < e * k) : 0 < k := by
  by_contra hk
  have hk' : k ≤ 0 := not_lt.mp hk
  nlinarith

private theorem neg_of_mul_neg_of_pos {e k : ℤ} (he : 0 < e) (h : e * k < 0) : k < 0 := by
  by_contra hk
  have hk' : 0 ≤ k := not_lt.mp hk
  nlinarith

private theorem ne_zero_of_transcendental {g : F} (hg : Transcendental ℂ g) : g ≠ 0 := by
  intro h
  apply hg
  rw [h]
  exact isAlgebraic_zero

private theorem transcendental_inv {g : F} (hg : Transcendental ℂ g) : Transcendental ℂ g⁻¹ :=
  fun h => hg (IsAlgebraic.inv_iff.mp h)

private theorem adjoin_le_adjoin_inv (g : F) :
    IntermediateField.adjoin ℂ ({g} : Set F) ≤ IntermediateField.adjoin ℂ ({g⁻¹} : Set F) := by
  have h := inv_mem (IntermediateField.mem_adjoin_simple_self ℂ g⁻¹)
  rw [inv_inv] at h
  exact IntermediateField.adjoin_simple_le_iff.mpr h

private theorem sub_ne_zero (htr : Transcendental ℂ x) (b : ℂ) :
    x - algebraMap ℂ F b ≠ 0 :=
  fun h => htr (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap b)

private theorem transcendental_sub_algebraMap (htr : Transcendental ℂ x) (c : ℂ) :
    Transcendental ℂ (x - algebraMap ℂ F c) := by
  intro h
  apply htr
  have h2 := h.add (isAlgebraic_algebraMap (R := ℂ) (A := F) c)
  rwa [sub_add_cancel] at h2

private theorem adjoin_inv_sub_eq (c : ℂ) :
    IntermediateField.adjoin ℂ ({(x - algebraMap ℂ F c)⁻¹} : Set F)
      = IntermediateField.adjoin ℂ ({x} : Set F) := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℂ x)
        (IntermediateField.algebraMap_mem _ c)))
  · have h := inv_mem (IntermediateField.mem_adjoin_simple_self ℂ (x - algebraMap ℂ F c)⁻¹)
    rw [inv_inv] at h
    have h2 := add_mem h (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin ℂ ({(x - algebraMap ℂ F c)⁻¹} : Set F)) c)
    rw [sub_add_cancel] at h2
    exact IntermediateField.adjoin_simple_le_iff.mpr h2

private theorem sub_mem_of_mem_fib {w : Place ℂ F} {b : ℂ} (hw : w ∈ fib x b) :
    x - algebraMap ℂ F b ∈ w.toValuationSubring :=
  sub_mem ((mem_fib_iff x).mp hw).1 (w.algebraMap_mem' b)

private theorem inv_mem_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) :
    x⁻¹ ∈ w.toValuationSubring :=
  (w.toValuationSubring.mem_or_inv_mem x).resolve_left ((mem_poles_iff x).mp hw)

private theorem ne_zero_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) : x ≠ 0 := by
  intro h
  apply (mem_poles_iff x).mp hw
  rw [h]
  exact zero_mem _

private theorem ord_neg_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) : w.ord x < 0 :=
  Place.ord_neg_of_not_mem w ((mem_poles_iff x).mp hw)

private theorem ord_inv_pos_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) :
    0 < w.ord x⁻¹ := by
  rw [w.ord_inv]
  have := ord_neg_of_mem_poles x hw
  omega

private theorem evalAt_inv_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) :
    Place.evalAt w x⁻¹ = 0 :=
  w.evalAt_eq_zero_of_ord_pos (_root_.inv_ne_zero (ne_zero_of_mem_poles x hw))
    (ord_inv_pos_of_mem_poles x hw)

private theorem exists_mem_poles (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] :
    ∃ w : Place ℂ F, w ∈ poles x := by
  obtain ⟨w, hw⟩ := Place.exists_ord_neg_of_transcendental (K := ℂ) x htr
  refine ⟨w, (mem_poles_iff x).mpr fun hmem => ?_⟩
  have := (w.mem_iff_ord_nonneg (ne_zero_of_transcendental htr)).mp hmem
  omega

private theorem mem_poles_of_restrict_eq
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] {w₀ w : Place ℂ F}
    (hw₀ : w₀ ∈ poles x)
    (hre : w.restrict (IntermediateField.adjoin ℂ ({x} : Set F))
      = w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))) : w ∈ poles x := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_poles x hw₀
  have hx₀mem : x ∈ IntermediateField.adjoin ℂ ({x} : Set F) :=
    IntermediateField.mem_adjoin_simple_self ℂ x
  have hcoe : (algebraMap (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F) ⟨x, hx₀mem⟩ = x := rfl
  have h₀ : w₀.ord x < 0 := ord_neg_of_mem_poles x hw₀
  have hr₀ := w₀.ord_restrict (⟨x, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  rw [hcoe] at hr₀
  have he₀ : (0 : ℤ) < (w₀.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
    exact_mod_cast w₀.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  have hv : (w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))).ord ⟨x, hx₀mem⟩ < 0 := by
    rw [hr₀] at h₀
    exact neg_of_mul_neg_of_pos he₀ h₀
  have hrw := w.ord_restrict (⟨x, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  rw [hcoe, hre] at hrw
  have hwneg : w.ord x < 0 := by
    rw [hrw]
    have he : (0 : ℤ) < (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
      exact_mod_cast w.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
    exact mul_neg_of_pos_of_neg he hv
  refine (mem_poles_iff x).mpr fun hmem => ?_
  have := (w.mem_iff_ord_nonneg hx0).mp hmem
  omega

variable [IsCurveOver ℂ F]

private theorem restrict_isRational
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (w : Place ℂ F) :
    (w.restrict (IntermediateField.adjoin ℂ ({x} : Set F))).IsRational := by
  refine (Place.isRational_iff_deg_eq_one _).mpr ?_
  have h := w.deg_restrict_mul_inertiaDeg (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed w] at h
  exact Nat.eq_one_of_mul_eq_one_right h

private theorem evalAt_sub_of_mem_fib {w : Place ℂ F} {b : ℂ} (hw : w ∈ fib x b) :
    Place.evalAt w (x - algebraMap ℂ F b) = 0 := by
  rw [w.evalAt_sub_algebraMap (Place.isRational_of_isCurveOver w) ((mem_fib_iff x).mp hw).1,
    ((mem_fib_iff x).mp hw).2, sub_self]

private theorem exists_mem_fib (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (b : ℂ) :
    ∃ w : Place ℂ F, w ∈ fib x b := by
  have hxb : x - algebraMap ℂ F b ≠ 0 := FibreOrderCount.sub_ne_zero x htr b
  have htr' : Transcendental ℂ (x - algebraMap ℂ F b)⁻¹ :=
    transcendental_inv (transcendental_sub_algebraMap x htr b)
  have : FiniteDimensional
      (IntermediateField.adjoin ℂ ({(x - algebraMap ℂ F b)⁻¹} : Set F)) F := by
    rw [adjoin_inv_sub_eq x b]
    infer_instance
  obtain ⟨w, hw⟩ := Place.exists_ord_neg_of_transcendental (K := ℂ) _ htr'
  rw [w.ord_inv] at hw
  have hpos : 0 < w.ord (x - algebraMap ℂ F b) := by omega
  have hmem : x - algebraMap ℂ F b ∈ w.toValuationSubring := w.mem_of_ord_nonneg hxb hpos.le
  have hxm : x ∈ w.toValuationSubring := by
    have h := add_mem hmem (w.algebraMap_mem' b)
    rwa [sub_add_cancel] at h
  refine ⟨w, (mem_fib_iff x).mpr ⟨hxm, ?_⟩⟩
  have h0 := w.evalAt_eq_zero_of_ord_pos hxb hpos
  rw [w.evalAt_sub_algebraMap (Place.isRational_of_isCurveOver w) hxm] at h0
  exact sub_eq_zero.mp h0

private theorem exists_ord_coe_eq {g : F} (htg : Transcendental ℂ g)
    (hle : IntermediateField.adjoin ℂ ({x} : Set F) ≤ IntermediateField.adjoin ℂ ({g} : Set F))
    (c : ℂ) (y : ↥(IntermediateField.adjoin ℂ ({x} : Set F))) (hy : y ≠ 0) :
    ∃ k : ℤ, ∀ w : Place ℂ F, g ∈ w.toValuationSubring → w.evalAt g = c →
      w.ord (y : F) = w.ord (g - algebraMap ℂ F c) * k := by
  have hyF : (y : F) ≠ 0 := fun h => hy (by exact_mod_cast h)
  obtain ⟨pn, pd, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (y : F)).mp (hle y.2)
  have hpd : pd ≠ 0 := by
    rintro rfl
    simp only [map_zero, div_zero] at hpq
    exact hyF hpq
  have hpn : pn ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_div] at hpq
    exact hyF hpq
  refine ⟨(pn.rootMultiplicity c : ℤ) - pd.rootMultiplicity c, ?_⟩
  intro w hgm hgc
  have hdn : Polynomial.aeval g pd ≠ 0 := fun h =>
    hpd (transcendental_iff_injective.mp htg (by simpa using h))
  have hordq : w.ord (y : F)
      = w.ord (Polynomial.aeval g pn) - w.ord (Polynomial.aeval g pd) := by
    have hmul : (y : F) * Polynomial.aeval g pd = Polynomial.aeval g pn := by
      rw [hpq, div_mul_cancel₀ _ hdn]
    have h2 := w.ord_mul hyF hdn
    rw [hmul] at h2
    omega
  rw [hordq, ord_aeval w (Place.isRational_of_isCurveOver w) htg hgm hpn,
    ord_aeval w (Place.isRational_of_isCurveOver w) htg hgm hpd, hgc]
  ring

private theorem restrict_eq_of_forall
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {g : F} (htg : Transcendental ℂ g)
    (hle : IntermediateField.adjoin ℂ ({x} : Set F) ≤ IntermediateField.adjoin ℂ ({g} : Set F))
    (c : ℂ) {w w' : Place ℂ F}
    (hw : g ∈ w.toValuationSubring ∧ w.evalAt g = c)
    (hw' : g ∈ w'.toValuationSubring ∧ w'.evalAt g = c) :
    w.restrict (IntermediateField.adjoin ℂ ({x} : Set F))
      = w'.restrict (IntermediateField.adjoin ℂ ({x} : Set F)) := by
  have hgc : g - algebraMap ℂ F c ≠ 0 := fun h =>
    htg (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have hew : 0 < w.ord (g - algebraMap ℂ F c) :=
    w.ord_pos_of_evalAt_eq_zero (Place.isRational_of_isCurveOver w) hgc (sub_mem hw.1 (w.algebraMap_mem' c))
      (by rw [w.evalAt_sub_algebraMap (Place.isRational_of_isCurveOver w) hw.1, hw.2, sub_self])
  have hew' : 0 < w'.ord (g - algebraMap ℂ F c) :=
    w'.ord_pos_of_evalAt_eq_zero (Place.isRational_of_isCurveOver w') hgc
      (sub_mem hw'.1 (w'.algebraMap_mem' c))
      (by rw [w'.evalAt_sub_algebraMap (Place.isRational_of_isCurveOver w') hw'.1, hw'.2, sub_self])
  apply Place.ext
  apply SetLike.ext
  intro r
  rw [Place.mem_restrict_iff, Place.mem_restrict_iff, IntermediateField.algebraMap_apply]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hrne : (r : F) ≠ 0 := fun h => hr (by exact_mod_cast h)
    obtain ⟨k, hk⟩ := exists_ord_coe_eq x htg hle c r hr
    rw [w.mem_iff_ord_nonneg hrne, w'.mem_iff_ord_nonneg hrne, hk w hw.1 hw.2,
      hk w' hw'.1 hw'.2]
    exact ⟨nonneg_mul_of_nonneg_mul hew hew', nonneg_mul_of_nonneg_mul hew' hew⟩

private theorem ramificationIndex_eq_ord
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {g : F} (htg : Transcendental ℂ g)
    (hle : IntermediateField.adjoin ℂ ({x} : Set F) ≤ IntermediateField.adjoin ℂ ({g} : Set F))
    (hgE : g ∈ IntermediateField.adjoin ℂ ({x} : Set F)) (c : ℂ) (w : Place ℂ F)
    (hgm : g ∈ w.toValuationSubring) (hgc : w.evalAt g = c) :
    (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ)
      = w.ord (g - algebraMap ℂ F c) := by
  have hgc0 : g - algebraMap ℂ F c ≠ 0 := fun h =>
    htg (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have hm : 0 < w.ord (g - algebraMap ℂ F c) :=
    w.ord_pos_of_evalAt_eq_zero (Place.isRational_of_isCurveOver w) hgc0 (sub_mem hgm (w.algebraMap_mem' c))
      (by rw [w.evalAt_sub_algebraMap (Place.isRational_of_isCurveOver w) hgm, hgc, sub_self])
  have he : (0 : ℤ) < (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
    exact_mod_cast w.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  have hcoe : (algebraMap (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F) ⟨g, hgE⟩ = g := rfl
  have hsubmap : (algebraMap (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F)
      (⟨g, hgE⟩ - algebraMap ℂ _ c) = g - algebraMap ℂ F c := by
    rw [map_sub, hcoe, ← IsScalarTower.algebraMap_apply]
  have hy0 : (⟨g, hgE⟩ : ↥(IntermediateField.adjoin ℂ ({x} : Set F))) - algebraMap ℂ _ c ≠ 0 := by
    intro h
    apply hgc0
    rw [← hsubmap, h, map_zero]
  have h1 : (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ)
      ∣ w.ord (g - algebraMap ℂ F c) := by
    have h := w.ramificationIndex_dvd_ord (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F))) hy0
    rwa [hsubmap] at h
  have h2 : w.ord (g - algebraMap ℂ F c)
      ∣ (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
    obtain ⟨y, hy, hye⟩ :=
      w.exists_ord_eq_ramificationIndex (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
    obtain ⟨k, hk⟩ := exists_ord_coe_eq x htg hle c y hy
    refine ⟨k, ?_⟩
    exact hye.symm.trans (hk w hgm hgc)
  exact le_antisymm (Int.le_of_dvd hm h1) (Int.le_of_dvd he h2)

private theorem mem_fib_of_restrict_eq (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] {b : ℂ} {w₀ w : Place ℂ F}
    (hw₀ : w₀ ∈ fib x b)
    (hre : w.restrict (IntermediateField.adjoin ℂ ({x} : Set F))
      = w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))) : w ∈ fib x b := by
  have hxb : x - algebraMap ℂ F b ≠ 0 := FibreOrderCount.sub_ne_zero x htr b
  have hx₀mem : x ∈ IntermediateField.adjoin ℂ ({x} : Set F) :=
    IntermediateField.mem_adjoin_simple_self ℂ x
  have hcoe : (algebraMap (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F) ⟨x, hx₀mem⟩ = x := rfl
  have hsubmap : (algebraMap (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F)
      (⟨x, hx₀mem⟩ - algebraMap ℂ _ b) = x - algebraMap ℂ F b := by
    rw [map_sub, hcoe, ← IsScalarTower.algebraMap_apply]
  have h₀ : 0 < w₀.ord (x - algebraMap ℂ F b) :=
    w₀.ord_pos_of_evalAt_eq_zero (Place.isRational_of_isCurveOver w₀) hxb (sub_mem_of_mem_fib x hw₀)
      (evalAt_sub_of_mem_fib x hw₀)
  have hr₀ := w₀.ord_restrict
    ((⟨x, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({x} : Set F))) - algebraMap ℂ _ b)
  rw [hsubmap] at hr₀
  have he₀ : (0 : ℤ) < (w₀.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
    exact_mod_cast w₀.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  have hv : 0 < (w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))).ord
      ((⟨x, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({x} : Set F))) - algebraMap ℂ _ b) := by
    rw [hr₀] at h₀
    exact pos_of_mul_pos_of_pos he₀ h₀
  have hrw := w.ord_restrict
    ((⟨x, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({x} : Set F))) - algebraMap ℂ _ b)
  rw [hsubmap, hre] at hrw
  have hwpos : 0 < w.ord (x - algebraMap ℂ F b) := by
    rw [hrw]
    have he : (0 : ℤ) < (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
      exact_mod_cast w.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
    exact mul_pos he hv
  have hmem : x - algebraMap ℂ F b ∈ w.toValuationSubring := w.mem_of_ord_nonneg hxb hwpos.le
  have hxm : x ∈ w.toValuationSubring := by
    have h := add_mem hmem (w.algebraMap_mem' b)
    rwa [sub_add_cancel] at h
  refine (mem_fib_iff x).mpr ⟨hxm, ?_⟩
  have h0 := w.evalAt_eq_zero_of_ord_pos hxb hwpos
  rw [w.evalAt_sub_algebraMap (Place.isRational_of_isCurveOver w) hxm] at h0
  exact sub_eq_zero.mp h0

private theorem fib_iff_restrict_eq (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] {b : ℂ} {w₀ : Place ℂ F}
    (hw₀ : w₀ ∈ fib x b) (w : Place ℂ F) :
    w ∈ fib x b ↔ w.restrict (IntermediateField.adjoin ℂ ({x} : Set F))
      = w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F)) :=
  ⟨fun hw => restrict_eq_of_forall x htr le_rfl b ((mem_fib_iff x).mp hw) ((mem_fib_iff x).mp hw₀),
    fun h => mem_fib_of_restrict_eq x htr hw₀ h⟩

private theorem poles_iff_restrict_eq (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] {w₀ : Place ℂ F}
    (hw₀ : w₀ ∈ poles x) (w : Place ℂ F) :
    w ∈ poles x ↔ w.restrict (IntermediateField.adjoin ℂ ({x} : Set F))
      = w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F)) :=
  ⟨fun hw => restrict_eq_of_forall x (transcendental_inv htr) (adjoin_le_adjoin_inv x) 0
      ⟨inv_mem_of_mem_poles x hw, evalAt_inv_of_mem_poles x hw⟩
      ⟨inv_mem_of_mem_poles x hw₀, evalAt_inv_of_mem_poles x hw₀⟩,
    fun h => mem_poles_of_restrict_eq x hw₀ h⟩

theorem eFin_eq_ramificationIndex (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] {w : Place ℂ F} {b : ℂ}
    (hw : w ∈ fib x b) :
    (eFin x w b : ℤ) = (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
  have h := ramificationIndex_eq_ord x htr le_rfl (IntermediateField.mem_adjoin_simple_self ℂ x) b w
    ((mem_fib_iff x).mp hw).1 ((mem_fib_iff x).mp hw).2
  have hpos : 0 < w.ord (x - algebraMap ℂ F b) := by
    rw [← h]
    exact_mod_cast w.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F)))
  show ((w.ord (x - algebraMap ℂ F b)).toNat : ℤ) = _
  rw [Int.toNat_of_nonneg hpos.le]
  exact h.symm

theorem eInf_eq_ramificationIndex (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] {w : Place ℂ F}
    (hw : w ∈ poles x) :
    (eInf x w : ℤ) = (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) := by
  have hxinv : x⁻¹ ∈ IntermediateField.adjoin ℂ ({x} : Set F) :=
    inv_mem (IntermediateField.mem_adjoin_simple_self ℂ x)
  have h := ramificationIndex_eq_ord x (transcendental_inv htr) (adjoin_le_adjoin_inv x) hxinv 0 w
    (inv_mem_of_mem_poles x hw) (evalAt_inv_of_mem_poles x hw)
  rw [map_zero, sub_zero] at h
  have hpos := ord_inv_pos_of_mem_poles x hw
  show ((w.ord x⁻¹).toNat : ℤ) = _
  rw [Int.toNat_of_nonneg hpos.le]
  exact h.symm

private theorem sum_eFin (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (b : ℂ)
    (s : Finset (Place ℂ F))
    (hs : ∀ w, w ∈ s ↔ w ∈ fib x b) : ∑ w ∈ s, eFin x w b = deg x := by
  classical
  have : CharZero (↥(IntermediateField.adjoin ℂ ({x} : Set F))) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (↥(IntermediateField.adjoin ℂ ({x} : Set F)))).injective
  have : Algebra.IsIntegral (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F :=
    Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F :=
    inferInstance
  obtain ⟨w₀, hw₀⟩ := exists_mem_fib x htr b
  have hsum := Place.sum_ramificationIndex_eq_finrank (K := ℂ)
    (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F))) (F' := F)
    (w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))) (restrict_isRational x w₀)
    (fun w _ => Place.isRational_of_isCurveOver w)
  have hs_eq : s = (w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))).fiber F := by
    ext w
    rw [hs w, Place.mem_fiber]
    exact fib_iff_restrict_eq x htr hw₀ w
  have hterm : ∀ w ∈ s, (eFin x w b : ℤ)
      = (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) :=
    fun w hw => eFin_eq_ramificationIndex x htr ((hs w).mp hw)
  have hZ : (∑ w ∈ s, (eFin x w b : ℤ)) = (deg x : ℤ) := by
    rw [Finset.sum_congr rfl hterm, hs_eq]
    exact hsum
  exact_mod_cast hZ

private theorem sum_eInf (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (s : Finset (Place ℂ F))
    (hs : ∀ w, w ∈ s ↔ w ∈ poles x) : ∑ w ∈ s, eInf x w = deg x := by
  classical
  have : CharZero (↥(IntermediateField.adjoin ℂ ({x} : Set F))) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (↥(IntermediateField.adjoin ℂ ({x} : Set F)))).injective
  have : Algebra.IsIntegral (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F :=
    Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F :=
    inferInstance
  obtain ⟨w₀, hw₀⟩ := exists_mem_poles x htr
  have hsum := Place.sum_ramificationIndex_eq_finrank (K := ℂ)
    (F := ↥(IntermediateField.adjoin ℂ ({x} : Set F))) (F' := F)
    (w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))) (restrict_isRational x w₀)
    (fun w _ => Place.isRational_of_isCurveOver w)
  have hs_eq : s = (w₀.restrict (IntermediateField.adjoin ℂ ({x} : Set F))).fiber F := by
    ext w
    rw [hs w, Place.mem_fiber]
    exact poles_iff_restrict_eq x htr hw₀ w
  have hterm : ∀ w ∈ s, (eInf x w : ℤ)
      = (w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) : ℤ) :=
    fun w hw => eInf_eq_ramificationIndex x htr ((hs w).mp hw)
  have hZ : (∑ w ∈ s, (eInf x w : ℤ)) = (deg x : ℤ) := by
    rw [Finset.sum_congr rfl hterm, hs_eq]
    exact hsum
  exact_mod_cast hZ

end FibreOrderCount

namespace FibreOrderCount

variable {F : Type*} [Field F] [Algebra ℂ F]

/-! ## The unramified fibre: `card_fiber_eq_finrank`

The pin's second `S_` file repeats the eight-place evaluation/differentiation block of the
first (it is `private` here, written once above) and adds the restriction-agreement engine
`restrict_eq_restrict`, the headline, and three generator lemmas. -/

private theorem restrict_eq_restrict
    (w w' : Place ℂ F) (hw : w.IsRational) (hw' : w'.IsRational) {f : F}
    (htr : Transcendental ℂ f) (hwm : f ∈ w.toValuationSubring)
    (hw'm : f ∈ w'.toValuationSubring) (hval : w.evalAt f = w'.evalAt f)
    [FiniteDimensional (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F] :
    w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))
      = w'.restrict (IntermediateField.adjoin ℂ ({f} : Set F)) := by
  have : Algebra.IsIntegral (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F :=
    Algebra.IsIntegral.of_finite _ _
  have hfr : ∀ r : ℂ, f - algebraMap ℂ F r ≠ 0 := fun r h =>
    htr (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap r)
  have key : ∀ (u : Place ℂ F), u.IsRational → f ∈ u.toValuationSubring →
      u.evalAt f = w.evalAt f →
      ∀ (x : F), x ≠ 0 → ∀ (pn pd : ℂ[X]), pn ≠ 0 → pd ≠ 0 →
      x = Polynomial.aeval f pn / Polynomial.aeval f pd →
      u.ord x = u.ord (f - algebraMap ℂ F (w.evalAt f))
        * ((pn.rootMultiplicity (w.evalAt f) : ℤ) - pd.rootMultiplicity (w.evalAt f)) := by
    intro u hu hum huval x hx pn pd hpn hpd hx_eq
    have hdn : Polynomial.aeval f pd ≠ 0 := fun h =>
      hpd (transcendental_iff_injective.mp htr (by simpa using h))
    have hordq : u.ord x
        = u.ord (Polynomial.aeval f pn) - u.ord (Polynomial.aeval f pd) := by
      have hmul : x * Polynomial.aeval f pd = Polynomial.aeval f pn := by
        rw [hx_eq, div_mul_cancel₀ _ hdn]
      have h2 := u.ord_mul hx hdn
      rw [hmul] at h2
      omega
    rw [hordq, ord_aeval u hu htr hum hpn, ord_aeval u hu htr hum hpd, huval]
    ring
  have key2 : ∀ {e e' d : ℤ}, 0 < e → 0 < e' → 0 ≤ e * d → 0 ≤ e' * d := by
    intro e e' d he he' h
    rcases le_total 0 d with hd | hd
    · exact mul_nonneg he'.le hd
    · rcases hd.lt_or_eq with hd' | hd'
      · exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg he hd'))
      · rw [hd']
        simp
  have hew : 0 < w.ord (f - algebraMap ℂ F (w.evalAt f)) :=
    w.ord_pos_of_evalAt_eq_zero hw (hfr _) (sub_mem hwm (w.algebraMap_mem' _))
      (by rw [w.evalAt_sub_algebraMap hw hwm, sub_self])
  have hew' : 0 < w'.ord (f - algebraMap ℂ F (w.evalAt f)) :=
    w'.ord_pos_of_evalAt_eq_zero hw' (hfr _) (sub_mem hw'm (w'.algebraMap_mem' _))
      (by rw [w'.evalAt_sub_algebraMap hw' hw'm, ← hval, sub_self])
  apply Place.ext
  apply SetLike.ext
  intro r
  rw [Place.mem_restrict_iff, Place.mem_restrict_iff,
    IntermediateField.algebraMap_apply]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hrne : (r : F) ≠ 0 := fun h => hr (by exact_mod_cast h)
    obtain ⟨pn, pd, hpq⟩ :=
      (IntermediateField.mem_adjoin_simple_iff ℂ (r : F)).mp r.2
    have hpd : pd ≠ 0 := by
      rintro rfl
      simp only [map_zero, div_zero] at hpq
      exact hrne hpq
    have hpn : pn ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_div] at hpq
      exact hrne hpq
    have h1 := key w hw hwm rfl _ hrne pn pd hpn hpd hpq
    have h2 := key w' hw' hw'm hval.symm _ hrne pn pd hpn hpd hpq
    rw [w.mem_iff_ord_nonneg hrne, w'.mem_iff_ord_nonneg hrne, h1, h2]
    exact ⟨key2 hew hew', key2 hew' hew⟩

private theorem card_fiber_eq_finrank [IsCurveOver ℂ F]
    {f : F} (htr : Transcendental ℂ f)
    [FiniteDimensional (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F]
    (hrat : ∀ w : Place ℂ F, w.IsRational)
    (hratE : ∀ u : Place ℂ (↥(IntermediateField.adjoin ℂ ({f} : Set F))), u.IsRational)
    (t : ℂ) (w₀ : Place ℂ F) (h₀m : f ∈ w₀.toValuationSubring) (h₀v : w₀.evalAt f = t)
    (hunram : ∀ w : Place ℂ F, f ∈ w.toValuationSubring → w.evalAt f = t →
      w.ord (f - algebraMap ℂ F t) = 1) :
    Nat.card {P : Place ℂ F // f ∈ P.toValuationSubring ∧ P.evalAt f = t}
      = Module.finrank (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F := by
  classical
  have : CharZero (↥(IntermediateField.adjoin ℂ ({f} : Set F))) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (↥(IntermediateField.adjoin ℂ ({f} : Set F)))).injective
  have : Algebra.IsIntegral (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F :=
    Algebra.IsIntegral.of_finite _ _
  have hfr : ∀ r : ℂ, f - algebraMap ℂ F r ≠ 0 := fun r h =>
    htr (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap r)
  have hx₀mem : f ∈ IntermediateField.adjoin ℂ ({f} : Set F) :=
    IntermediateField.mem_adjoin_simple_self ℂ f
  have hcoe : (algebraMap (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F)
      ⟨f, hx₀mem⟩ = f := rfl
  have hx₀v : (⟨f, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({f} : Set F)))
      ∈ (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).toValuationSubring := by
    rw [Place.mem_restrict_iff, hcoe]
    exact h₀m
  have hvx₀ : (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).evalAt
      ⟨f, hx₀mem⟩ = t := by
    have h := Place.evalAt_algebraMap_eq_evalAt_restrict w₀ (hratE _) hx₀v
    rw [hcoe] at h
    rw [← h, h₀v]
  have hset : {P : Place ℂ F | f ∈ P.toValuationSubring ∧ P.evalAt f = t}
      = ↑((w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).fiber F) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Place.mem_fiber]
    constructor
    · rintro ⟨hm, hv⟩
      exact restrict_eq_restrict w w₀ (hrat w) (hrat w₀) htr hm h₀m (hv.trans h₀v.symm)
    · intro hre
      have hx₀w : (⟨f, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({f} : Set F)))
          ∈ (w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).toValuationSubring := by
        rw [hre]
        exact hx₀v
      have hfm : f ∈ w.toValuationSubring := by
        rw [Place.mem_restrict_iff, hcoe] at hx₀w
        exact hx₀w
      refine ⟨hfm, ?_⟩
      have h1 := Place.evalAt_algebraMap_eq_evalAt_restrict w (hratE _) hx₀w
      rw [hcoe] at h1
      rw [h1, hre, hvx₀]
  have hsum := Place.sum_ramificationIndex_eq_finrank (K := ℂ)
    (F := ↥(IntermediateField.adjoin ℂ ({f} : Set F))) (F' := F)
    (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))) (hratE _)
    (fun w _ => hrat w)
  have hone : ∀ w ∈ (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).fiber F,
      ((w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({f} : Set F)))) : ℤ) = 1 := by
    intro w hwf
    have hw' : w ∈ {P : Place ℂ F | f ∈ P.toValuationSubring ∧ P.evalAt f = t} := by
      rw [hset]
      exact hwf
    obtain ⟨hm, hv⟩ := hw'
    have he := hunram w hm hv
    have hre : w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))
        = w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F)) :=
      Place.mem_fiber.mp hwf
    have hsubmap : (algebraMap (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F)
        (⟨f, hx₀mem⟩ - algebraMap ℂ _ t) = f - algebraMap ℂ F t := by
      rw [map_sub, hcoe, ← IsScalarTower.algebraMap_apply]
    have hor := w.ord_restrict
      ((⟨f, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({f} : Set F))) - algebraMap ℂ _ t)
    rw [hsubmap, he] at hor
    have hx₀t : (⟨f, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({f} : Set F)))
        - algebraMap ℂ _ t ≠ 0 := by
      intro h
      apply hfr t
      rw [← hsubmap, h, map_zero]
    have hx₀vmem : (⟨f, hx₀mem⟩ : ↥(IntermediateField.adjoin ℂ ({f} : Set F)))
        - algebraMap ℂ _ t
        ∈ (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).toValuationSubring :=
      sub_mem hx₀v ((w₀.restrict _).algebraMap_mem' t)
    have hkpos : 0 < (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).ord
        (⟨f, hx₀mem⟩ - algebraMap ℂ _ t) :=
      (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).ord_pos_of_evalAt_eq_zero
        (hratE _) hx₀t hx₀vmem
        (by
          rw [(w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).evalAt_sub_algebraMap
            (hratE _) hx₀v, hvx₀, sub_self])
    rw [hre] at hor
    have hepos := w.ramificationIndex_pos (F := ↥(IntermediateField.adjoin ℂ ({f} : Set F)))
    set e := w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({f} : Set F))) with he_def
    set k := (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).ord
      (⟨f, hx₀mem⟩ - algebraMap ℂ _ t) with hk_def
    have hbound : (e : ℤ) * 1 ≤ (e : ℤ) * k := by
      apply mul_le_mul_of_nonneg_left hkpos (by positivity)
    have hEk : e * k = 1 := hor.symm
    have hle : (e : ℤ) * 1 ≤ 1 := by
      calc (e : ℤ) * 1 ≤ (e : ℤ) * k := hbound
        _ = 1 := hEk
    have he1 : e ≤ 1 := by simpa using hle
    omega
  have hcardsum : ((((w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).fiber F).card : ℤ))
      = (Module.finrank (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F : ℤ) := by
    rw [← hsum, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : Nat.card {P : Place ℂ F // f ∈ P.toValuationSubring ∧ P.evalAt f = t}
      = ((w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).fiber F).card := by
    have he : {P : Place ℂ F // f ∈ P.toValuationSubring ∧ P.evalAt f = t}
        ≃ {P : Place ℂ F //
            P ∈ (w₀.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).fiber F} :=
      Equiv.subtypeEquivRight (fun P => by
        have := Set.ext_iff.mp hset P
        simpa using this)
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

theorem transcendental_adjoin_self {F : Type*} [Field F] [Algebra ℂ F] {f : F}
    (htr : Transcendental ℂ f) :
    Transcendental ℂ (⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
      ↥(IntermediateField.adjoin ℂ ({f} : Set F))) := by
  intro halg
  apply htr
  obtain ⟨p, hp0, hp⟩ := halg
  refine ⟨p, hp0, ?_⟩
  have h2 := Polynomial.aeval_algHom_apply
    (IntermediateField.val (IntermediateField.adjoin ℂ ({f} : Set F)))
    ⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ p
  rw [hp, map_zero] at h2
  simpa using h2

private theorem ord_sub_evalAt_eq_one_of_generator {E : Type*} [Field E] [Algebra ℂ E]
    {x₀ : E} (htr : Transcendental ℂ x₀)
    (hgen : ∀ y : E, ∃ pn pd : ℂ[X],
      y = Polynomial.aeval x₀ pn / Polynomial.aeval x₀ pd)
    (v : Place ℂ E) (hvr : v.IsRational) (hvm : x₀ ∈ v.toValuationSubring) :
    v.ord (x₀ - algebraMap ℂ E (v.evalAt x₀)) = 1 := by
  have hfr : ∀ c : ℂ, x₀ - algebraMap ℂ E c ≠ 0 := fun c h =>
    htr (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have hkpos : 0 < v.ord (x₀ - algebraMap ℂ E (v.evalAt x₀)) :=
    v.ord_pos_of_evalAt_eq_zero hvr (hfr _) (sub_mem hvm (v.algebraMap_mem' _))
      (by rw [v.evalAt_sub_algebraMap hvr hvm, sub_self])
  have hdvd : ∀ y : E, y ≠ 0 →
      v.ord (x₀ - algebraMap ℂ E (v.evalAt x₀)) ∣ v.ord y := by
    intro y hy
    obtain ⟨pn, pd, hrep⟩ := hgen y
    have hdn : Polynomial.aeval x₀ pd ≠ 0 := by
      intro h
      apply hy
      rw [hrep, h, div_zero]
    have hnn : Polynomial.aeval x₀ pn ≠ 0 := by
      intro h
      apply hy
      rw [hrep, h, zero_div]
    have hpd : pd ≠ 0 := by
      rintro rfl
      exact hdn (map_zero _)
    have hpn : pn ≠ 0 := by
      rintro rfl
      exact hnn (map_zero _)
    have hdiv : v.ord y
        = v.ord (Polynomial.aeval x₀ pn) - v.ord (Polynomial.aeval x₀ pd) := by
      have hmul : y * Polynomial.aeval x₀ pd = Polynomial.aeval x₀ pn := by
        rw [hrep, div_mul_cancel₀ _ hdn]
      have h2 := v.ord_mul hy hdn
      rw [hmul] at h2
      omega
    rw [hdiv, ord_aeval v hvr htr hvm hpn, ord_aeval v hvr htr hvm hpd]
    exact ⟨(pn.rootMultiplicity (v.evalAt x₀) : ℤ)
      - (pd.rootMultiplicity (v.evalAt x₀) : ℤ), by ring⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hπne : (π : E) ≠ 0 := fun h => hπ.ne_zero (ZeroMemClass.coe_eq_zero.mp h)
  have hd1 := hdvd (π : E) hπne
  rw [v.ord_coe_irreducible hπ] at hd1
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd1) with h1 | h1
  · exact h1
  · omega

theorem generator_adjoin {F : Type*} [Field F] [Algebra ℂ F] (f : F) :
    ∀ y : ↥(IntermediateField.adjoin ℂ ({f} : Set F)), ∃ pn pd : ℂ[X],
      y = Polynomial.aeval
          (⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
            ↥(IntermediateField.adjoin ℂ ({f} : Set F))) pn
        / Polynomial.aeval
          (⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
            ↥(IntermediateField.adjoin ℂ ({f} : Set F))) pd := by
  intro y
  obtain ⟨pn, pd, h⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (y : F)).mp y.2
  refine ⟨pn, pd, ?_⟩
  have hc : ∀ p : ℂ[X],
      ((Polynomial.aeval
        (⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
          ↥(IntermediateField.adjoin ℂ ({f} : Set F))) p : _) : F)
      = Polynomial.aeval f p := by
    intro p
    exact (Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin ℂ ({f} : Set F)))
      ⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ p).symm
  apply Subtype.coe_injective
  push_cast [hc]
  exact h

private theorem ord_sub_eq_one_of_ramificationIndex_eq_one {f : F} (htr : Transcendental ℂ f)
    [FiniteDimensional (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F]
    (w : Place ℂ F)
    (hvr : (w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).IsRational)
    (hwm : f ∈ w.toValuationSubring) {t : ℂ} (hwt : w.evalAt f = t)
    (hre : w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({f} : Set F))) = 1) :
    w.ord (f - algebraMap ℂ F t) = 1 := by
  have : Algebra.IsIntegral (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F :=
    Algebra.IsIntegral.of_finite _ _
  have hcoe : (algebraMap (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F)
      ⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ = f := rfl
  have hvm : (⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
      ↥(IntermediateField.adjoin ℂ ({f} : Set F)))
      ∈ (w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).toValuationSubring := by
    rw [Place.mem_restrict_iff, hcoe]
    exact hwm
  have hvt : (w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))).evalAt
      ⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ = t := by
    have h := Place.evalAt_algebraMap_eq_evalAt_restrict w hvr hvm
    rw [hcoe] at h
    rw [← h, hwt]
  have hsubmap : (algebraMap (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F)
      ((⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
        ↥(IntermediateField.adjoin ℂ ({f} : Set F))) - algebraMap ℂ _ t)
      = f - algebraMap ℂ F t := by
    rw [map_sub, hcoe, ← IsScalarTower.algebraMap_apply]
  have hor := w.ord_restrict
    ((⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ :
      ↥(IntermediateField.adjoin ℂ ({f} : Set F))) - algebraMap ℂ _ t)
  rw [hsubmap, hre] at hor
  have hk := ord_sub_evalAt_eq_one_of_generator (transcendental_adjoin_self htr)
    (generator_adjoin f) (w.restrict (IntermediateField.adjoin ℂ ({f} : Set F))) hvr hvm
  rw [hvt] at hk
  rw [hor, hk]
  ring

end FibreOrderCount

theorem AlgebraicCurve.Place.sum_fiber_ord_eq_finrank {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F] :
    (∀ (b : ℂ) (s : Finset (Place ℂ F)),
      (∀ w : Place ℂ F, w ∈ s ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b) →
      ∑ w ∈ s, (w.ord (x - algebraMap ℂ F b)).toNat = Module.finrank (↥(adjoin ℂ ({x} : Set F))) F) ∧
    (∀ s : Finset (Place ℂ F), (∀ w : Place ℂ F, w ∈ s ↔ x ∉ w.toValuationSubring) →
      ∑ w ∈ s, (w.ord x⁻¹).toNat = Module.finrank (↥(adjoin ℂ ({x} : Set F))) F) := by
  exact ⟨fun b s hs => FibreOrderCount.sum_eFin x htr b s hs,
    fun s hs => FibreOrderCount.sum_eInf x htr s hs⟩

theorem AlgebraicCurve.Place.card_fiber_eq_finrank_adjoin_of_ord_eq_one
    (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    {f : F} (htr : Transcendental ℂ f)
    [FiniteDimensional (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F]
    (hrat : ∀ w : Place ℂ F, w.IsRational)
    (hratE : ∀ u : Place ℂ (↥(IntermediateField.adjoin ℂ ({f} : Set F))), u.IsRational)
    (t : ℂ) (w₀ : Place ℂ F) (h₀m : f ∈ w₀.toValuationSubring) (h₀v : w₀.evalAt f = t)
    (hunram : ∀ w : Place ℂ F, f ∈ w.toValuationSubring → w.evalAt f = t →
      w.ord (f - algebraMap ℂ F t) = 1) :
    Nat.card {P : Place ℂ F // f ∈ P.toValuationSubring ∧ P.evalAt f = t}
      = Module.finrank (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F := by
  exact FibreOrderCount.card_fiber_eq_finrank htr hrat hratE t w₀ h₀m h₀v hunram

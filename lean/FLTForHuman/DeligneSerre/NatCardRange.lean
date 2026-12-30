/-
  A uniform bound on the order of a mod-`ℓ` Galois representation read off a Frobenius
  density condition on its characteristic polynomials.

  Let `X` be a set of rational primes whose Dirichlet mass, measured by the sum of `p^{-s}`,
  is at most `(η + δ) log (1 / (s - 1))` for `η < 1/2` and all `s > 1` close enough to `1`.
  Fix a bound `M` on the size of a finite set of polynomials.  There is then a single
  integer `A` bounding `#ρ(Γ_ℚ)` for every semisimple representation `ρ : Γ_ℚ →* GL₂ (ℤ/ℓ)`
  that factors through a finite level and whose Frobenius characteristic polynomials,
  outside `X`, lie in the prescribed finite set: the primes outside `X` alone force the
  image into a bounded quotient, so no `ℓ`-dependent growth survives.

  The density-to-proportion argument is split out as `DeligneSerre.card_le_of_density`.
  The Galois wrapper chooses one Frobenius per rational prime and uses
  `ValuationSubring.IsFrobeniusAt.exists_conj_eq` to replace the quantifier over all places.

  spec-pin: Theorems/Thm_DeligneSerre_exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le.lean
  spec-pin: P2M/Sol/S_DeligneSerre_exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le.lean
-/
module

public import FLTForHuman.GaloisRep.Defs.FrobeniusTrace
public import FLTForHuman.GaloisRep.Defs.MatrixRepresentation
public import FLTForHuman.GaloisRep.Defs.Ramification
public import FLTForHuman.GaloisRep.Defs.Residual
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import FLTForHuman.DeligneSerre.Irreducibility
import FLTForHuman.GaloisRep.Chebotarev
import FLTForHuman.GaloisRep.Prelude
import FLTForHuman.NumberTheory.FrobeniusAtPlace
import FLTForHuman.ModularCurve.SerreImage.SemisimpleOrderBound
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

section

set_option autoImplicit false

noncomputable section

open Filter Matrix Topology
open scoped MatrixGroups Polynomial

local notation "Γℚ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

namespace DeligneSerre

/-- Passing to the image of a two-dimensional representation does not change its lattice of
subrepresentations. -/
public def subrepEquiv {k : Type} [Field k] (ρ : Γℚ →* GL (Fin 2) k) :
    Subrepresentation (Deformation.matrixRepresentation ρ) ≃o
      Subrepresentation (Deformation.matrixRepresentation (MonoidHom.range ρ).subtype) where
  toFun W :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := by
        rintro ⟨g, σ, rfl⟩ v hv
        have := W.apply_mem_toSubmodule σ hv
        simpa [Deformation.matrixRepresentation_apply] using this }
  invFun W' :=
    { toSubmodule := W'.toSubmodule
      apply_mem_toSubmodule := by
        intro σ v hv
        have := W'.apply_mem_toSubmodule ⟨ρ σ, σ, rfl⟩ hv
        simpa [Deformation.matrixRepresentation_apply] using this }
  left_inv W := Subrepresentation.toSubmodule_injective rfl
  right_inv W' := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

/-- Semisimplicity is inherited by the image. -/
public theorem isSemisimpleRepresentation_range {k : Type} [Field k] (ρ : Γℚ →* GL (Fin 2) k)
    (h : (Deformation.matrixRepresentation ρ).IsSemisimpleRepresentation) :
    (Deformation.matrixRepresentation (MonoidHom.range ρ).subtype).IsSemisimpleRepresentation := by
  let : ComplementedLattice (Subrepresentation (Deformation.matrixRepresentation ρ)) := h
  exact (subrepEquiv ρ).complementedLattice

/-- The Dirichlet mass of a set of primes lying outside `X` in a finite set `S` is bounded by
the mass of `X` plus the cardinality of `S`. -/
public theorem tsum_subtype_le_of_subset_union {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (hfsum : Summable f)
    {T X' : Set ι} {S : Finset ι} (hT : T ⊆ X' ∪ ↑S) :
    ∑' i : T, f i ≤ (∑' i : X', f i) + S.card := by
  classical
  rw [tsum_subtype T f, tsum_subtype X' f]
  have hle : ∀ i, T.indicator f i ≤ X'.indicator f i + (↑S : Set ι).indicator f i := by
    intro i
    by_cases hi : i ∈ T
    · rw [Set.indicator_of_mem hi]
      rcases hT hi with h | h
      · rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hf0 _) _)
      · rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => hf0 _) _)
    · rw [Set.indicator_of_notMem hi]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hf0 _) _)
        (Set.indicator_nonneg (fun _ _ => hf0 _) _)
  have hS : ∑' i, (↑S : Set ι).indicator f i = ∑ i ∈ S, f i := by
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_coe.mpr hi) f
    · intro i hi
      exact Set.indicator_of_notMem (fun h => hi (Finset.mem_coe.mp h)) f
  calc ∑' i, T.indicator f i
      ≤ ∑' i, (X'.indicator f i + (↑S : Set ι).indicator f i) :=
        (hfsum.indicator T).tsum_le_tsum hle ((hfsum.indicator X').add (hfsum.indicator _))
    _ = (∑' i, X'.indicator f i) + ∑' i, (↑S : Set ι).indicator f i :=
        (hfsum.indicator X').tsum_add (hfsum.indicator _)
    _ ≤ (∑' i, X'.indicator f i) + S.card := by
        rw [hS]
        gcongr
        calc ∑ i ∈ S, f i ≤ ∑ _i ∈ S, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => hf1 i
          _ = S.card := by simp

/-- A lower density bound `c` for the primes of `T` and an upper density bound `η` for `X`,
for primes outside a finite `S`, force `c ≤ η`. -/
public theorem le_of_density {ι : Type*} {f : ℝ → ι → ℝ}
    (hf0 : ∀ s i, 0 ≤ f s i) (hf1 : ∀ s, 1 < s → ∀ i, f s i ≤ 1)
    (hfsum : ∀ s, 1 < s → Summable (f s))
    {c η : ℝ} {T X' : Set ι} {S : Finset ι} (hT : T ⊆ X' ∪ ↑S)
    (hlow : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      (c - δ) * Real.log (1 / (s - 1)) ≤ ∑' i : T, f s i)
    (hX : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ∑' i : X', f s i ≤ (η + δ) * Real.log (1 / (s - 1))) :
    c ≤ η := by
  have key : ∀ δ : ℝ, 0 < δ → c ≤ η + 2 * δ := by
    intro δ hδ
    obtain ⟨s₁, hs₁, h₁⟩ := hlow δ hδ
    obtain ⟨s₂, hs₂, h₂⟩ := hX δ hδ
    by_contra hlt
    push Not at hlt
    set gap : ℝ := c - η - 2 * δ with hgap
    have hgap0 : 0 < gap := by rw [hgap]; linarith
    have hev₁ : ∀ᶠ s in 𝓝[>] (1 : ℝ), gap * Real.log (1 / (s - 1)) ≤ S.card := by
      have hmem : Set.Ioo (1 : ℝ) (min s₁ s₂) ∈ 𝓝[>] (1 : ℝ) :=
        Ioo_mem_nhdsGT (lt_min hs₁ hs₂)
      filter_upwards [hmem] with s hs
      obtain ⟨hs1, hs12⟩ := hs
      have hA := h₁ s hs1 (hs12.trans_le (min_le_left _ _))
      have hB := h₂ s hs1 (hs12.trans_le (min_le_right _ _))
      have hC := tsum_subtype_le_of_subset_union (hf0 s) (hf1 s hs1) (hfsum s hs1) hT
      have : (c - δ) * Real.log (1 / (s - 1)) ≤
          (η + δ) * Real.log (1 / (s - 1)) + S.card :=
        hA.trans (hC.trans (by linarith))
      rw [hgap]
      linarith
    have hev₂ : ∀ᶠ s in 𝓝[>] (1 : ℝ), (S.card : ℝ) + 1 ≤ gap * Real.log (1 / (s - 1)) :=
      (tendsto_log_one_div_sub_one.const_mul_atTop hgap0).eventually_ge_atTop _
    obtain ⟨s, hle, hge⟩ := (hev₁.and hev₂).exists
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (ε / 2) (by linarith)
  linarith

/-- If `T` contains all but finitely many indices of `T₀`, the lower density bound for `T₀`
passes to `T`. -/
private theorem lower_bound_of_subset_union {T T₀ : Set ℕ} {S : Finset ℕ} {c : ℝ}
    (hSub : T₀ ⊆ T ∪ ↑S)
    (hlow : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      (c - δ) * Real.log (1 / (s - 1)) ≤ ∑' p : T₀, ((p : ℕ) : ℝ) ^ (-s)) :
    ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      (c - δ) * Real.log (1 / (s - 1)) ≤ ∑' p : T, ((p : ℕ) : ℝ) ^ (-s) := by
  intro δ hδ
  obtain ⟨s₁, hs₁, h₁⟩ := hlow (δ / 2) (by linarith)
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), (S.card : ℝ) ≤ (δ / 2) * Real.log (1 / (s - 1)) :=
    (tendsto_log_one_div_sub_one.const_mul_atTop (by linarith : 0 < δ / 2)).eventually_ge_atTop _
  obtain ⟨s₂, h₂, hs₂⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun s hs hslt => ?_⟩
  have hss₁ : s < s₁ := hslt.trans_le (min_le_left _ _)
  have hss₂ : s < s₂ := hslt.trans_le (min_le_right _ _)
  have hle := h₁ s hs hss₁
  have hcard_s : (S.card : ℝ) ≤ (δ / 2) * Real.log (1 / (s - 1)) := by
    have hlog_le : Real.log (1 / (s₂ - 1)) ≤ Real.log (1 / (s - 1)) := by
      apply Real.log_le_log (by positivity)
      gcongr
    have hmul : (δ / 2) * Real.log (1 / (s₂ - 1)) ≤
        (δ / 2) * Real.log (1 / (s - 1)) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ δ / 2)
    linarith
  have hbound := tsum_subtype_le_of_subset_union (f := fun p : ℕ => ((p : ℕ) : ℝ) ^ (-s))
    (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun p => ?_) (summable_rpow_neg hs) hSub
  · have h1 : (c - δ / 2) * Real.log (1 / (s - 1)) ≤
        (∑' p : T, ((p : ℕ) : ℝ) ^ (-s)) + S.card := hle.trans hbound
    have h2' : (c - δ / 2) * Real.log (1 / (s - 1)) ≤
        (∑' p : T, ((p : ℕ) : ℝ) ^ (-s)) + (δ / 2) * Real.log (1 / (s - 1)) := by
      linarith
    nlinarith
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · rw [hp, Nat.cast_zero, Real.zero_rpow (by linarith)]
      norm_num
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)

/-- The finite-group density-to-proportion lemma. The test elements are `π (g i)` for `i` in
`P`; the Chebotarev lower-density input is `hlow`, and `hX` is the upper-density bound for the
exceptional set `X`. -/
public theorem card_le_of_density {G Q : Type} [Group G] [Group Q] [Finite Q]
    (π : G →* Q) {ι : Type} (p : ι → ℕ) (hp : Function.Injective p)
    (P : Set ι) (g : ι → G) (C : Set Q) {S : Finset ι} {X : Set ι} {η : ℝ}
    (hTsub : {i | i ∈ P ∧ π (g i) ∈ C} ⊆ X ∪ ↑S)
    (hlow : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ((Nat.card C : ℝ) / Nat.card Q - δ) * Real.log (1 / (s - 1)) ≤
        ∑' i : {i : ι // i ∈ P ∧ π (g i) ∈ C}, ((p i : ℕ) : ℝ) ^ (-s))
    (hX : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ∑' i : X, ((p i : ℕ) : ℝ) ^ (-s) ≤ (η + δ) * Real.log (1 / (s - 1))) :
    (Nat.card C : ℝ) / Nat.card Q ≤ η := by
  refine le_of_density (f := fun s i => ((p i : ℕ) : ℝ) ^ (-s)) ?_ ?_ ?_ hTsub hlow hX
  · intro s i
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · intro s hs i
    rcases Nat.eq_zero_or_pos (p i) with h | h
    · rw [h, Nat.cast_zero, Real.zero_rpow (by linarith)]
      norm_num
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by linarith)
  · intro s hs
    exact (summable_rpow_neg hs).comp_injective hp

/-- A semisimple mod-`ℓ` representation whose Frobenius characteristic polynomials avoid a
prescribed finite set outside a set `X` of upper density `η < 1/2` has image of order
bounded independently of `ℓ`. -/
public theorem exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le
    (η : ℝ) (hη : η < 1 / 2) (M : ℕ) (X : Set ℕ)
    (hX : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ∑' p : {p : ℕ // p.Prime ∧ p ∈ X}, ((p : ℕ) : ℝ) ^ (-s) ≤
        (η + δ) * Real.log (1 / (s - 1))) :
    ∃ A : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ : Γℚ →* GL (Fin 2) (ZMod ℓ)),
      GaloisFactorsThroughFiniteLevel ρ →
      (Deformation.matrixRepresentation ρ).IsSemisimpleRepresentation →
      ∀ (S : Finset ℕ) (P : Finset (ZMod ℓ)[X]), P.card ≤ M →
        (∀ p : ℕ, p.Prime → p ∉ S →
          ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
            (∀ σ ∈ A.inertiaSubgroupIn ℚ, ρ σ = 1) ∧
            ∀ σ : Γℚ, A.IsFrobeniusAt σ p → p ∉ X →
              ((ρ σ : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly ∈ P) →
        Nat.card (MonoidHom.range ρ) ≤ A := by
  classical
  obtain ⟨A, hA⟩ :=
    Matrix.GeneralLinearGroup.exists_natCard_le_of_isSemisimpleRepresentation_of_card_image_charpoly_le
      η hη M
  refine ⟨A, ?_⟩
  intro ℓ _ ρ hfl hss S P hPM hdata

  set Q : Subgroup (GL (Fin 2) (ZMod ℓ)) := MonoidHom.range ρ with hQ
  let : Finite Q := GaloisRep.finite_range_of_factorsThroughFiniteLevel ρ hfl
  let : Fintype Q := Fintype.ofFinite Q
  let π : Γℚ →* Q := ρ.rangeRestrict
  have hπs : Function.Surjective π := MonoidHom.rangeRestrict_surjective ρ
  have hπρ : ∀ σ, ((π σ : Q) : GL (Fin 2) (ZMod ℓ)) = ρ σ := fun σ => rfl
  have hπfl : GaloisFactorsThroughFiniteLevel π := by
    obtain ⟨L, hL, hker⟩ := hfl
    exact ⟨L, hL, fun σ hσ => Subtype.ext (by rw [hπρ, hker σ hσ]; rfl)⟩

  let good : Q → Prop := fun g =>
    ((g : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly ∈ P
  let Hq : Finset Q := Finset.univ.filter good
  let Cq : Finset Q := Finset.univ.filter fun g => ¬ good g
  let H : Finset (GL (Fin 2) (ZMod ℓ)) := Hq.image Subtype.val
  let C : Set Q := ↑Cq
  have hHcard : H.card = Hq.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hHC : Hq.card + Cq.card = Nat.card Q := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_filter_add_card_filter_not good
  have hCcard : Nat.card C = Cq.card := Nat.card_eq_finsetCard Cq

  have hC : ∀ g h : Q, g ∈ C → h * g * h⁻¹ ∈ C := by
    intro g h hg
    simp only [C, Cq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, good] at hg ⊢
    intro hmem
    apply hg
    have : (((h * g * h⁻¹ : Q) : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
        (h : GL (Fin 2) (ZMod ℓ)).val * (g : GL (Fin 2) (ZMod ℓ)).val *
          ((h : GL (Fin 2) (ZMod ℓ)).val)⁻¹ := by
      rw [← Matrix.coe_units_inv]
      simp [Units.val_mul]
    rw [this, Matrix.charpoly_units_conj] at hmem
    exact hmem

  let AOf : Nat.Primes → ValuationSubring (AlgebraicClosure ℚ) := fun p =>
    Classical.choose (ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure p)
  have hAOf_ex : ∀ p : Nat.Primes, ∃ σ : Γℚ,
      (AOf p).LiesOverPrime (p : ℕ) ∧ (AOf p).IsFrobeniusAt σ (p : ℕ) := fun p =>
    Classical.choose_spec (ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure p)
  let σOf : Nat.Primes → Γℚ := fun p => Classical.choose (hAOf_ex p)
  have hσOf_spec : ∀ p : Nat.Primes,
      (AOf p).LiesOverPrime (p : ℕ) ∧ (AOf p).IsFrobeniusAt (σOf p) (p : ℕ) := fun p =>
    Classical.choose_spec (hAOf_ex p)
  let g : ℕ → Γℚ := fun n => if hn : n.Prime then σOf ⟨n, hn⟩ else 1
  let P : Set ℕ := {n | n.Prime}
  let T : Set ℕ := {n | n ∈ P ∧ π (g n) ∈ C}
  let Tc : Set ℕ := {p : ℕ | p.Prime ∧
      (∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
        ∀ σ ∈ A.inertiaSubgroupIn ℚ, π σ = 1) ∧
      ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p ∧
        ∃ σ : Γℚ, A.IsFrobeniusAt σ p ∧ π σ ∈ C}
  let X' : Set ℕ := {p : ℕ | p.Prime ∧ p ∈ X}
  have hTcT : Tc ⊆ T ∪ ↑S := by
    rintro p ⟨hp, hinertia, A, hA, σ, hσ, hσC⟩
    by_cases hpS : p ∈ S
    · exact Or.inr (Finset.mem_coe.mpr hpS)
    · left
      refine ⟨hp, ?_⟩
      have hIπ : ∀ B : ValuationSubring (AlgebraicClosure ℚ), B.LiesOverPrime p →
          ∀ τ ∈ B.inertiaSubgroupIn ℚ, π τ = 1 := by
        intro B hB τ hτ
        exact Subtype.ext (by simpa [π] using hinertia B hB τ hτ)
      have hAσ : (AOf ⟨p, hp⟩).LiesOverPrime p := (hσOf_spec ⟨p, hp⟩).1
      have hFrob : (AOf ⟨p, hp⟩).IsFrobeniusAt (σOf ⟨p, hp⟩) p :=
        (hσOf_spec ⟨p, hp⟩).2
      obtain ⟨q, hq⟩ :=
        hFrob.exists_conj_eq π hp hIπ hAσ hA hσ
      have hgC : π (g p) ∈ C := by
        have h1 := hC (π σ) q⁻¹ hσC
        have h2 : q⁻¹ * π σ * (q⁻¹)⁻¹ = π (σOf ⟨p, hp⟩) := by
          rw [hq]
          group
        rw [h2] at h1
        simpa [g, hp] using h1
      exact hgC
  have hTsub : T ⊆ X' ∪ ↑S := by
    rintro p ⟨hpP, hpgC⟩
    have hp : p.Prime := hpP
    by_cases hpS : p ∈ S
    · exact Or.inr (Finset.mem_coe.mpr hpS)
    · left
      refine ⟨hp, ?_⟩
      by_contra hpX
      have hdata_p := hdata p hp hpS
      have hAσ : (AOf ⟨p, hp⟩).LiesOverPrime p := (hσOf_spec ⟨p, hp⟩).1
      have hFrob : (AOf ⟨p, hp⟩).IsFrobeniusAt (σOf ⟨p, hp⟩) p :=
        (hσOf_spec ⟨p, hp⟩).2
      have hgood : good (π (g p)) := by
        have h := (hdata_p (AOf ⟨p, hp⟩) hAσ).2 (σOf ⟨p, hp⟩) hFrob hpX
        simp only [good]
        rw [hπρ]
        simpa [g, hp] using h
      have hnotgood : ¬ good (π (g p)) := by
        simpa [C, Cq, good] using hpgC
      exact hnotgood hgood
  have hlowTc : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ((Nat.card C : ℝ) / Nat.card Q - δ) * Real.log (1 / (s - 1)) ≤
        ∑' p : Tc, ((p : ℕ) : ℝ) ^ (-s) := fun δ hδ =>
    GaloisRep.sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective
      π hπs hπfl C hC δ hδ
  have hlowT := lower_bound_of_subset_union hTcT hlowTc
  have hX' : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ∑' p : X', ((p : ℕ) : ℝ) ^ (-s) ≤ (η + δ) * Real.log (1 / (s - 1)) := by
    intro δ hδ
    obtain ⟨s₀, hs₀, h⟩ := hX δ hδ
    exact ⟨s₀, hs₀, fun s hs hlt => h s hs hlt⟩
  have hdens : (Nat.card C : ℝ) / Nat.card Q ≤ η :=
    card_le_of_density π (p := fun n : ℕ => n) (hp := fun _ _ h => h)
      P g C (S := S) (X := X') hTsub hlowT hX'

  have hQpos : (0 : ℝ) < Nat.card Q := by
    have : 0 < Nat.card Q := Nat.card_pos
    exact_mod_cast this
  have hCle : (Cq.card : ℝ) ≤ η * Nat.card Q := by
    rw [← hCcard]
    rwa [div_le_iff₀ hQpos] at hdens
  have hHge : (1 - η) * (Nat.card Q : ℝ) ≤ H.card := by
    rw [hHcard]
    have : (Hq.card : ℝ) + Cq.card = Nat.card Q := by exact_mod_cast hHC
    linarith
  have hHsub : (↑H : Set (GL (Fin 2) (ZMod ℓ))) ⊆ Q := by
    intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact g'.2
  have hHimg : (H.image fun h : GL (Fin 2) (ZMod ℓ) =>
      (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly).card ≤ M := by
    refine (Finset.card_le_card ?_).trans hPM
    intro q hq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.mem_filter.mp hg').2

  have hssQ := isSemisimpleRepresentation_range ρ hss
  exact hA ℓ Q hssQ H hHsub hHge hHimg


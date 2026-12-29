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

  spec-pin: Theorems/Thm_DeligneSerre_exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le.lean
  spec-pin: P2M/Sol/S_DeligneSerre_exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le.lean
-/
module

public import FLTForHuman.DeligneSerre.Irreducibility
public import FLTForHuman.GaloisRep.Chebotarev
public import FLTForHuman.GaloisRep.Defs.MatrixRepresentation
public import FLTForHuman.ModularCurve.SerreImage.SemisimpleOrderBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Matrix Topology
open scoped MatrixGroups Polynomial

local notation "Γℚ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

namespace DeligneSerre

/-- Passing to the image of a two-dimensional representation does not change its lattice of
subrepresentations. -/
def subrepEquiv {k : Type} [Field k] (ρ : Γℚ →* GL (Fin 2) k) :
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
theorem isSemisimpleRepresentation_range {k : Type} [Field k] (ρ : Γℚ →* GL (Fin 2) k)
    (h : (Deformation.matrixRepresentation ρ).IsSemisimpleRepresentation) :
    (Deformation.matrixRepresentation (MonoidHom.range ρ).subtype).IsSemisimpleRepresentation := by
  let : ComplementedLattice (Subrepresentation (Deformation.matrixRepresentation ρ)) := h
  exact (subrepEquiv ρ).complementedLattice

/-- The Dirichlet mass of a set of primes lying outside `X` in a finite set `S` is bounded by
the mass of `X` plus the cardinality of `S`. -/
theorem tsum_subtype_le_of_subset_union {T X' : Set ℕ} {S : Finset ℕ} {s : ℝ} (hs : 1 < s)
    (hT : T ⊆ X' ∪ ↑S) :
    ∑' p : T, ((p : ℕ) : ℝ) ^ (-s) ≤ (∑' p : X', ((p : ℕ) : ℝ) ^ (-s)) + S.card := by
  classical
  set f : ℕ → ℝ := fun n => (n : ℝ) ^ (-s) with hf
  have hf0 : ∀ n, 0 ≤ f n := rpow_neg_nonneg s
  have hsum : Summable f := summable_rpow_neg hs
  rw [tsum_subtype T f, tsum_subtype X' f]
  have hle : ∀ n, T.indicator f n ≤ X'.indicator f n + (↑S : Set ℕ).indicator f n := by
    intro n
    by_cases hn : n ∈ T
    · rw [Set.indicator_of_mem hn]
      rcases hT hn with h | h
      · rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hf0 _) _)
      · rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => hf0 _) _)
    · rw [Set.indicator_of_notMem hn]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hf0 _) _)
        (Set.indicator_nonneg (fun _ _ => hf0 _) _)
  have hS : ∑' n, (↑S : Set ℕ).indicator f n = ∑ n ∈ S, f n := by
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (Finset.mem_coe.mpr hn) f
    · intro n hn
      exact Set.indicator_of_notMem (fun h => hn (Finset.mem_coe.mp h)) f
  calc ∑' n, T.indicator f n
      ≤ ∑' n, (X'.indicator f n + (↑S : Set ℕ).indicator f n) :=
        (hsum.indicator T).tsum_le_tsum hle ((hsum.indicator X').add (hsum.indicator _))
    _ = (∑' n, X'.indicator f n) + ∑' n, (↑S : Set ℕ).indicator f n :=
        (hsum.indicator X').tsum_add (hsum.indicator _)
    _ ≤ (∑' n, X'.indicator f n) + S.card := by
        rw [hS]
        gcongr
        calc ∑ n ∈ S, f n ≤ ∑ _n ∈ S, (1 : ℝ) :=
              Finset.sum_le_sum fun n _ => rpow_neg_le_one (by linarith) n
          _ = S.card := by simp

/-- A lower density bound `c` for the primes of `T` and an upper density bound `η` for `X`,
for primes outside a finite `S`, force `c ≤ η`. -/
theorem le_of_density {c η : ℝ} {T X' : Set ℕ} {S : Finset ℕ} (hT : T ⊆ X' ∪ ↑S)
    (hlow : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      (c - δ) * Real.log (1 / (s - 1)) ≤ ∑' p : T, ((p : ℕ) : ℝ) ^ (-s))
    (hX : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ∑' p : X', ((p : ℕ) : ℝ) ^ (-s) ≤ (η + δ) * Real.log (1 / (s - 1))) :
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
      have hC := tsum_subtype_le_of_subset_union hs1 hT
      have : (c - δ) * Real.log (1 / (s - 1)) ≤ (η + δ) * Real.log (1 / (s - 1)) + S.card :=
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

end DeligneSerre

/-- A semisimple mod-`ℓ` representation whose Frobenius characteristic polynomials avoid a
prescribed finite set outside a set `X` of upper density `η < 1/2` has image of order
bounded independently of `ℓ`. -/
theorem DeligneSerre.exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le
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

  set T : Set ℕ := {p : ℕ | p.Prime ∧
      (∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
        ∀ σ ∈ A.inertiaSubgroupIn ℚ, π σ = 1) ∧
      ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p ∧
        ∃ σ : Γℚ, A.IsFrobeniusAt σ p ∧ π σ ∈ C}
    with hT
  set X' : Set ℕ := {p : ℕ | p.Prime ∧ p ∈ X} with hX'
  have hTsub : T ⊆ X' ∪ ↑S := by
    rintro p ⟨hp, -, A, hA, σ, hσ, hσC⟩
    by_cases hpS : p ∈ S
    · exact Or.inr (Finset.mem_coe.mpr hpS)
    · left
      refine ⟨hp, ?_⟩
      by_contra hpX
      have hgood : good (π σ) := (hdata p hp hpS A hA).2 σ hσ hpX
      simp only [C, Cq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσC
      exact hσC hgood

  have hlow : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      ((Nat.card C : ℝ) / Nat.card Q - δ) * Real.log (1 / (s - 1)) ≤
        ∑' p : T, ((p : ℕ) : ℝ) ^ (-s) := fun δ hδ =>
    GaloisRep.sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective π hπs hπfl C hC δ hδ
  have hdens : (Nat.card C : ℝ) / Nat.card Q ≤ η := DeligneSerre.le_of_density hTsub hlow hX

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

  have hssQ := DeligneSerre.isSemisimpleRepresentation_range ρ hss
  exact hA ℓ Q hssQ H hHsub hHge hHimg

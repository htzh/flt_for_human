/-
  Hecke coset systems and the volume of a double coset.

  `IsHeckeCosetSystem U g reps` says that `reps` is a complete set of representatives
  for the right `U`-cosets inside the double coset `U g U`: each `reps i` lies in the
  double coset, every element is right-`U`-equivalent to some `reps i`, and the
  representatives are pairwise inequivalent (`mk_injective`). The lemmas show the
  double coset is the disjoint union of the cosets `reps i • U`, that `reps` is
  injective (`reps_injective`), and `canonical_isHeckeCosetSystem` produces such a
  system from finiteness of the double coset. On a measurable group with a
  left-invariant measure, the cosets are measurable, equiponderous, and the measure of
  the double coset is the cardinality of the system times `μ U`
  (`measure_doubleCoset`, `measurableSet_doubleCoset`).
  `heckeCosetSum_eq_of_isHeckeCosetSystem` is the well-definedness half: the coset sum
  `∑ i, φ (g * reps i)` of a right-`U`-invariant `φ` does not depend on which coset system is
  chosen, so it is a property of the double coset (and hence of the Hecke operator) rather than
  of the representatives.

  Transcribed verbatim from `Definitions/Def_LocalLanglands_HeckeCosetSystem.lean`
  (pinned `aa2d8b3`, 135 lines / 14 declarations). The pin's `import Mathlib` is
  replaced by specific mathlib modules and its
  `import Definitions.Def_LocalLanglands_HeckePair` by the port's
  `RepTheory/LocalLanglands/HeckePair`; the pin namespaces `HeckeIntegralSeam` /
  `IsHeckeCosetSystem` are kept. mathlib `v4.34.0` has no counterpart, so all
  declarations are residue; there is no proof-level drift.

  `heckeCosetSum_eq_of_isHeckeCosetSystem` is transcribed verbatim from
  `P2M/Sol/S_HeckeIntegralSeam_heckeCosetSum_eq_of_isHeckeCosetSystem.lean` (pinned `aa2d8b3`,
  39 lines); the pin splits it into a `P1RepIndep.…_impl` helper and a `solution` alias, which is
  `p2m` plumbing and is inlined here.

  Wired by its own `spec-pin:` header (the column's §6 protocol); the module was handed over from
  the frozen registry on 2026-10-20, when the coset-sum lemma was appended.

  spec-pin: Definitions/Def_LocalLanglands_HeckeCosetSystem.lean
  spec-pin: Theorems/Thm_HeckeIntegralSeam_heckeCosetSum_eq_of_isHeckeCosetSystem.lean
-/
module

public import FLTForHuman.RepTheory.LocalLanglands.HeckePair
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option autoImplicit false

open scoped Pointwise ENNReal
open MulAction MeasureTheory

namespace HeckeIntegralSeam

section CosetSystem

variable {G : Type*} [Group G]

structure IsHeckeCosetSystem (U : Subgroup G) (g : G) {ι : Type*} (reps : ι → G) : Prop where

  mem_doubleCoset : ∀ i, reps i ∈ HeckePair.doubleCoset U g

  covers : ∀ x ∈ HeckePair.doubleCoset U g,
    ∃ i, (QuotientGroup.mk x : G ⧸ U) = QuotientGroup.mk (reps i)

  mk_injective : Function.Injective fun i => (QuotientGroup.mk (reps i) : G ⧸ U)

variable {U : Subgroup G} {g : G}

theorem mem_smul_coe_iff {y x : G} :
    x ∈ y • (U : Set G) ↔ (QuotientGroup.mk y : G ⧸ U) = QuotientGroup.mk x := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, QuotientGroup.eq]

theorem mulSet_subset_doubleCoset : (U : Set G) * {g} ⊆ HeckePair.doubleCoset U g := by
  intro x hx
  obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.mp hx
  obtain rfl : w = g := hw
  exact HeckePair.mem_doubleCoset_iff.mpr ⟨u, hu, 1, one_mem U, by group⟩

theorem out_mk_mem_doubleCoset {x : G} (hx : x ∈ HeckePair.doubleCoset U g) :
    Quotient.out (QuotientGroup.mk x : G ⧸ U) ∈ HeckePair.doubleCoset U g := by
  have hmem : Quotient.out (QuotientGroup.mk x : G ⧸ U) ∈ x • (U : Set G) :=
    mem_smul_coe_iff.mpr (QuotientGroup.out_eq' _).symm
  obtain ⟨u, hu, hux⟩ := Set.mem_smul_set.mp hmem
  rw [← hux, smul_eq_mul]
  exact HeckePair.doubleCoset_mul_mem hx hu

namespace IsHeckeCosetSystem

variable {ι : Type*} {reps : ι → G}

theorem smul_subset (hsys : IsHeckeCosetSystem U g reps) (i : ι) :
    reps i • (U : Set G) ⊆ HeckePair.doubleCoset U g := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx
  rw [smul_eq_mul]
  exact HeckePair.doubleCoset_mul_mem (hsys.mem_doubleCoset i) hu

theorem doubleCoset_eq_iUnion (hsys : IsHeckeCosetSystem U g reps) :
    HeckePair.doubleCoset U g = ⋃ i, reps i • (U : Set G) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset fun i => hsys.smul_subset i)
  obtain ⟨i, hi⟩ := hsys.covers x hx
  exact Set.mem_iUnion.mpr ⟨i, mem_smul_coe_iff.mpr hi.symm⟩

theorem disjoint (hsys : IsHeckeCosetSystem U g reps) {i j : ι} (hij : i ≠ j) :
    Disjoint (reps i • (U : Set G)) (reps j • (U : Set G)) := by
  refine Set.disjoint_left.mpr fun x hxi hxj => hij ?_
  exact hsys.mk_injective ((mem_smul_coe_iff.mp hxi).trans (mem_smul_coe_iff.mp hxj).symm)

theorem reps_injective (hsys : IsHeckeCosetSystem U g reps) : Function.Injective reps :=
  fun i j hij => hsys.mk_injective (by simp only [hij])

end IsHeckeCosetSystem

theorem canonical_isHeckeCosetSystem
    (hfin : (QuotientGroup.mk '' ((U : Set G) * {g}) : Set (G ⧸ U)).Finite) :
    IsHeckeCosetSystem U g (fun q : ↥hfin.toFinset => Quotient.out (q : G ⧸ U)) := by
  constructor
  · rintro ⟨q, hq⟩
    rw [Set.Finite.mem_toFinset] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    exact out_mk_mem_doubleCoset (mulSet_subset_doubleCoset hz)
  · intro x hx
    have hmk : (QuotientGroup.mk x : G ⧸ U) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, ← HeckePair.image_mk_doubleCoset g]
      exact Set.mem_image_of_mem _ hx
    exact ⟨⟨QuotientGroup.mk x, hmk⟩, (QuotientGroup.out_eq' _).symm⟩
  · intro q q' h
    refine Subtype.ext ?_
    have h' : QuotientGroup.mk (Quotient.out (q : G ⧸ U))
        = QuotientGroup.mk (Quotient.out (q' : G ⧸ U)) := h
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h'

/-- **The coset sum does not depend on the representatives.**  For a right-`U`-invariant
`φ`, two `IsHeckeCosetSystem` families over the same double coset give the same sum
`∑ i, φ (g * reps i)` — the pin's
`HeckeIntegralSeam.heckeCosetSum_eq_of_isHeckeCosetSystem`, whose `P1RepIndep.…_impl` helper is
inlined. -/
theorem heckeCosetSum_eq_of_isHeckeCosetSystem
    {G : Type*} [Group G] {n : ℕ} {U : Subgroup G} {gv : G}
    {reps reps' : Fin n → G}
    (hsys : HeckeIntegralSeam.IsHeckeCosetSystem U gv reps)
    (hsys' : HeckeIntegralSeam.IsHeckeCosetSystem U gv reps')
    {φ : G → ℂ} (hinv : ∀ g : G, ∀ u ∈ U, φ (g * u) = φ g) (g : G) :
    ∑ i, φ (g * reps' i) = ∑ i, φ (g * reps i) := by
  have hchoice : ∀ i : Fin n, ∃ j : Fin n,
      (QuotientGroup.mk (reps i) : G ⧸ U) = QuotientGroup.mk (reps' j) :=
    fun i => hsys'.covers (reps i) (hsys.mem_doubleCoset i)
  choose e he using hchoice
  have hinj : Function.Injective e := fun i₁ i₂ h => hsys.mk_injective (by
    show (QuotientGroup.mk (reps i₁) : G ⧸ U) = QuotientGroup.mk (reps i₂)
    rw [he i₁, he i₂, h])
  have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp hinj
  have hpt : ∀ i : Fin n, φ (g * reps' (e i)) = φ (g * reps i) := by
    intro i
    have hu : (reps i)⁻¹ * reps' (e i) ∈ U := QuotientGroup.eq.mp (he i)
    have harg : g * reps' (e i) = g * reps i * ((reps i)⁻¹ * reps' (e i)) := by
      rw [mul_assoc, mul_inv_cancel_left]
    rw [harg]
    exact hinv (g * reps i) _ hu
  exact (Fintype.sum_bijective e hbij (fun i => φ (g * reps i))
    (fun j => φ (g * reps' j)) (fun i => (hpt i).symm)).symm

end CosetSystem

/-- **Left `U`-multiplication permutes a double-coset transversal.**  If `reps` enumerates the
right `U`-cosets of `U g U`, then multiplying the argument on the left by `u ∈ U` only permutes the
sum `∑ i, φ (x * u * reps i)` — the pin's
`Ws1.F3cH.sum_apply_mul_mul_reps_eq` (`:37`–`:62`), one home for the two `S_` files that re-prove it
(`Cusp/SpectrumLift.lean` and `RightConvCosetSum.lean` both import it from here). -/
theorem sum_apply_mul_mul_reps_eq {G : Type*} [Group G] (U : Subgroup G) (g : G) {n : ℕ}
    (reps : Fin n → G)
    (hreps : ∀ i, ∃ u ∈ U, ∃ u' ∈ U, reps i = u * g * u')
    (hcov : ∀ x : G, (∃ u ∈ U, ∃ u' ∈ U, x = u * g * u') → ∃ i, ∃ u ∈ U, x = reps i * u)
    (hinj : ∀ i j, (reps i)⁻¹ * reps j ∈ U → i = j)
    (φ : G → ℂ) (hφU : ∀ x : G, ∀ u ∈ U, φ (x * u) = φ x) (x : G) {u : G} (hu : u ∈ U) :
    ∑ i, φ (x * u * reps i) = ∑ i, φ (x * reps i) := by
  have hmem : ∀ i, ∃ u₁ ∈ U, ∃ u' ∈ U, u * reps i = u₁ * g * u' := by
    intro i
    obtain ⟨u₁, hu₁, u', hu', hi⟩ := hreps i
    exact ⟨u * u₁, mul_mem hu hu₁, u', hu', by rw [hi, ← mul_assoc, ← mul_assoc]⟩
  choose σ w hw hσ using fun i => hcov (u * reps i) (hmem i)
  have hσinj : Function.Injective σ := by
    intro i j hij
    apply hinj
    have e1 : (reps i)⁻¹ * reps j = (u * reps i)⁻¹ * (u * reps j) := by group
    rw [e1, hσ i, hσ j, hij]
    have e2 : (reps (σ j) * w i)⁻¹ * (reps (σ j) * w j) = (w i)⁻¹ * w j := by group
    rw [e2]
    exact mul_mem (inv_mem (hw i)) (hw j)
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  calc ∑ i, φ (x * u * reps i) = ∑ i, φ (x * reps (σ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, hσ i, ← mul_assoc, hφU _ _ (hw i)]
    _ = ∑ i, φ (x * reps i) :=
        Fintype.sum_bijective σ hσbij (fun i => φ (x * reps (σ i))) (fun j => φ (x * reps j)) fun _ => rfl

section Volume

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable {U : Subgroup G} {g : G}

omit [MeasurableSpace G] [MeasurableMul G] in
theorem smul_coe_eq_preimage (y : G) :
    y • (U : Set G) = (fun x => y⁻¹ * x) ⁻¹' (U : Set G) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  rfl

theorem measurableSet_smul_coe (hU : MeasurableSet (U : Set G)) (y : G) :
    MeasurableSet (y • (U : Set G)) := by
  rw [smul_coe_eq_preimage]
  exact (measurable_const_mul y⁻¹) hU

theorem measure_smul_coe (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) :
    μ (y • (U : Set G)) = μ (U : Set G) := by
  rw [smul_coe_eq_preimage]
  exact measure_preimage_mul μ y⁻¹ _

theorem IsHeckeCosetSystem.measure_doubleCoset {ι : Type*} [Fintype ι] {reps : ι → G}
    (hsys : IsHeckeCosetSystem U g reps) (μ : Measure G) [μ.IsMulLeftInvariant]
    (hU : MeasurableSet (U : Set G)) :
    μ (HeckePair.doubleCoset U g) = (Fintype.card ι : ℝ≥0∞) * μ (U : Set G) := by
  classical
  rw [hsys.doubleCoset_eq_iUnion]
  have hbU : (⋃ i, reps i • (U : Set G))
      = ⋃ i ∈ (Finset.univ : Finset ι), reps i • (U : Set G) := by
    simp
  rw [hbU, measure_biUnion_finset (fun i _ j _ hij => hsys.disjoint hij)
    (fun i _ => measurableSet_smul_coe hU (reps i))]
  rw [Finset.sum_congr rfl fun i _ => measure_smul_coe μ (reps i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem IsHeckeCosetSystem.measurableSet_doubleCoset {ι : Type*} [Fintype ι] {reps : ι → G}
    (hsys : IsHeckeCosetSystem U g reps) (hU : MeasurableSet (U : Set G)) :
    MeasurableSet (HeckePair.doubleCoset U g) := by
  rw [hsys.doubleCoset_eq_iUnion]
  exact MeasurableSet.iUnion fun i => measurableSet_smul_coe hU (reps i)

end Volume

end HeckeIntegralSeam

/-
  # Abel's necessity at `X_H`: a `Γ`-invariant function whose orders are the exponent's

  The forward direction of Abel's theorem for the modular curve, in the `ℍ` engine's own
  terms: if `F : ℍ → ℂ` is `Γ`-invariant and meromorphic and its order at `τ` is the
  orbifold index of `τ` times the exponent `c` read through the orbit projection, then the
  period sum of `c` is a period of `Γ`.  The two halves are the global constancy of the
  fibre sum off the countable set of cusp values
  (`abelFibreSum_sub_mem_of_not_mem_cuspValues`) and the degenerate case in which every
  level of `F` is locally constant (`mapDomain_eq_zero_of_order_eq_top`); the inverse
  `F ↦ F⁻¹` supplies the second level whose difference of fibre sums is the period sum
  (`abelFibreSum_zero_sub_abelFibreSum_inv_zero`).

  The statement is the pin's
  `ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`.
  The group-theoretic block it shares with its siblings (`finite_setOf_smul_eq`,
  `neg_one_mem_sup`, `two_le_card_stabilizer`, `orbifoldIndexOf_pos`) is already in the
  tree in `ModularCurve/Period/AbelFibreConstancy.lean`, and the local constancy of the
  fibre sum is `eventually_abelFibreSumOf_sub_mem_periodLatticeOf` there; both are used,
  not copied.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer.lean
  spec-pin: P2M/Sol/S_ModularCurve_abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer.lean
-/
module

public import FLTForHuman.ModularCurve.Period.AbelFibreConstancy
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open UpperHalfPlane Filter Topology
open scoped MatrixGroups

namespace ModularCurve
namespace AbelNecessityOf

open FibreSum FibreConstOf FibreConstOf.Bridge

section Shift

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

local notation "πq" => Quotient.mk (MulAction.orbitRel Γ ℍ)

/-- The period sum of an exponent of `ℍ` and the period sum of its orbit projection differ by a
period. -/
theorem sum_mapDomain_sub_sum_mem (c : ℍ →₀ ℤ) :
    ((Finsupp.mapDomain πq c).sum fun ξ n =>
        n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I ξ.out) -
      (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) ∈
        ModularCurve.periodLatticeOf Γ := by
  rw [Finsupp.sum_mapDomain_index
    (h := fun ξ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I (Quotient.out ξ))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simp only [Finsupp.sum]
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (periodAlong_out_sub_mem (Γ := Γ) τ)

end Shift

section Global

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

local notation "πq" => Quotient.mk (MulAction.orbitRel Γ ℍ)

/-- The set of cusp values of `F`: the limits of the conjugates of `F` at the cusp. -/
def cuspValues (F : ℍ → ℂ) : Set ℂ :=
  {t | ∃ σ : SL(2, ℤ), Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 t)}

/-- Only countably many complex numbers are cusp values of a function on `ℍ`. -/
theorem countable_cuspValues (F : ℍ → ℂ) : (cuspValues F).Countable := by
  have hcount : Countable SL(2, ℤ) := by
    have hmat : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by unfold Matrix; infer_instance
    exact Subtype.countable
  have hunion : cuspValues F =
      ⋃ σ : SL(2, ℤ), {t | Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 t)} := by
    ext t; simp [cuspValues]
  rw [hunion]
  refine Set.countable_iUnion fun σ => Set.Subsingleton.countable ?_
  intro t ht s hs
  exact tendsto_nhds_unique ht hs

/-- A level at which every conjugate of `F` has a finite limit different from it is not a cusp
value. -/
theorem not_mem_cuspValues_of_ne {F : ℍ → ℂ} {t : ℂ}
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ t ∧
      Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    t ∉ cuspValues F := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hL'⟩ := hcusp σ
  exact hL (tendsto_nhds_unique hL' hσ)

/-- **The global constancy of the fibre sum.** Off the cusp values the fibre sum of `F` at two
levels differs by a period: the complement of the cusp values is preconnected and the fibre sum is
locally constant on it. -/
theorem abelFibreSum_sub_mem_of_not_mem_cuspValues (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ)
    (hnc : ∀ (t : ℂ) (τ : ℍ),
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) ≠ ⊤)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    {t t' : ℂ} (ht : t ∉ cuspValues F) (ht' : t' ∉ cuspValues F) :
    abelFibreSumOf Γ F t - abelFibreSumOf Γ F t' ∈
      ModularCurve.periodLatticeOf Γ := by
  have hW : IsPreconnected (cuspValues F)ᶜ :=
    ((countable_cuspValues F).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  set Λ := ModularCurve.periodLatticeOf Γ with hΛ
  let g : ↥((cuspValues F)ᶜ) →
      (Module.Dual ℂ (CuspForm Γ 2)) ⧸ Λ :=
    fun s => Submodule.Quotient.mk (abelFibreSumOf Γ F s)
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hs : (s : ℂ) ∉ cuspValues F := s.2
    have hcusp' : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ (s : ℂ) ∧
        Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L) := by
      intro σ
      obtain ⟨L, hL⟩ := hcusp σ
      refine ⟨L, ?_, hL⟩
      rintro rfl
      exact hs ⟨σ, hL⟩
    have hLC := ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf Γ F hF hΓ hnc (s : ℂ)
      hcusp'
    have hpull : ∀ᶠ y : ↥((cuspValues F)ᶜ) in 𝓝 s, abelFibreSumOf Γ F (y : ℂ) -
        abelFibreSumOf Γ F (s : ℂ) ∈ Λ :=
      (continuous_subtype_val.continuousAt.tendsto).eventually hLC
    filter_upwards [hpull] with y hy
    exact (Submodule.Quotient.eq Λ).2 hy
  have hpc : PreconnectedSpace ↥((cuspValues F)ᶜ) := Subtype.preconnectedSpace hW
  have key := hg.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t', ht'⟩
  exact (Submodule.Quotient.eq Λ).1 key

end Global

section Degenerate

variable {Γ : Subgroup SL(2, ℤ)}

local notation "πq" => Quotient.mk (MulAction.orbitRel Γ ℍ)

/-- If some level of `F` is locally constant on `ℍ` then the exponent of `F`'s orders vanishes. -/
theorem mapDomain_eq_zero_of_order_eq_top (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (cq : Quotient (MulAction.orbitRel Γ ℍ) →₀ ℤ)
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((orbifoldIndexOf Γ τ : ℤ) * cq (πq τ) : ℤ) :
        WithTop ℤ))
    {t : ℂ} {τ₀ : ℍ}
    (hdeg : meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ₀ : ℂ) = ⊤) : cq = 0 := by
  have ht : t ≠ 0 := by
    rintro rfl
    have := hord τ₀
    simp only [sub_zero] at hdeg
    rw [hdeg] at this
    exact WithTop.top_ne_coe this
  have hall : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) = ⊤ := by
    intro τ
    by_contra hne
    have hmero : MeromorphicOn (fun z : ℂ => F (ofComplex z) - t) {z : ℂ | 0 < z.im} := by
      intro z hz
      exact (hF ⟨z, hz⟩).sub (MeromorphicAt.const t _)
    have hpre : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
    exact (hmero.meromorphicOrderAt_ne_top_of_isPreconnected hpre τ.im_pos τ₀.im_pos hne) hdeg
  have hzero : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = 0 := by
    intro τ
    have hev := meromorphicOrderAt_eq_top_iff.1 (hall τ)
    have hcongr : (fun z : ℂ => F (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)] fun _ => t := by
      filter_upwards [hev] with z hz
      exact sub_eq_zero.1 hz
    rw [meromorphicOrderAt_congr hcongr, meromorphicOrderAt_const]
    simp [ht]
  ext ξ
  have h := hord ξ.out
  rw [hzero, Quotient.out_eq] at h
  have h' : ((orbifoldIndexOf Γ ξ.out : ℤ) * cq ξ : ℤ) = 0 := by
    exact_mod_cast h.symm
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (by exact_mod_cast h1) (orbifoldIndexOf_pos Γ ξ.out).ne'
  · simpa using h1

end Degenerate

section Compare

variable {Γ : Subgroup SL(2, ℤ)}

local notation "πq" => Quotient.mk (MulAction.orbitRel Γ ℍ)

/-- The fibre sum at level zero of `F` minus that of `F⁻¹` is the period sum of `F`'s exponent. -/
theorem abelFibreSum_zero_sub_abelFibreSum_inv_zero (F : ℍ → ℂ)
    (cq : Quotient (MulAction.orbitRel Γ ℍ) →₀ ℤ)
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((orbifoldIndexOf Γ τ : ℤ) * cq (πq τ) : ℤ) :
        WithTop ℤ)) :
    abelFibreSumOf Γ F 0 - abelFibreSumOf Γ (fun τ => (F τ)⁻¹) 0 =
      cq.sum fun ξ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I ξ.out := by
  classical
  set e : Quotient (MulAction.orbitRel Γ ℍ) → ℕ :=
    fun ξ => orbifoldIndexOf Γ ξ.out with he
  set k : Quotient (MulAction.orbitRel Γ ℍ) → ℤ := fun ξ => (e ξ : ℤ) * cq ξ with hk
  set P : Quotient (MulAction.orbitRel Γ ℍ) → Module.Dual ℂ (CuspForm Γ 2) :=
    fun ξ => ModularCurve.periodAlongOf Γ UpperHalfPlane.I ξ.out with hP
  have he_pos : ∀ ξ, 0 < e ξ := fun ξ => orbifoldIndexOf_pos Γ ξ.out
  have hvF : ∀ ξ, valueMultiplicity F 0 ξ.out = (k ξ).toNat := by
    intro ξ
    unfold valueMultiplicity
    simp only [sub_zero]
    rw [hord ξ.out, Quotient.out_eq, WithTop.untop₀_coe]
  have hvG : ∀ ξ, valueMultiplicity (fun τ => (F τ)⁻¹) 0 ξ.out = (-k ξ).toNat := by
    intro ξ
    unfold valueMultiplicity
    simp only [sub_zero]
    rw [show (fun z : ℂ => (F (ofComplex z))⁻¹) = (fun z : ℂ => F (ofComplex z))⁻¹ from rfl,
      meromorphicOrderAt_inv, hord ξ.out, Quotient.out_eq, WithTop.untop₀_neg, WithTop.untop₀_coe]
  set sF : Quotient (MulAction.orbitRel Γ ℍ) → Module.Dual ℂ (CuspForm Γ 2) :=
    fun ξ => ((valueMultiplicity F 0 ξ.out : ℂ) /
      (orbifoldIndexOf Γ ξ.out : ℂ)) • P ξ with hsF
  set sG : Quotient (MulAction.orbitRel Γ ℍ) → Module.Dual ℂ (CuspForm Γ 2) :=
    fun ξ => ((valueMultiplicity (fun τ => (F τ)⁻¹) 0 ξ.out : ℂ) /
      (orbifoldIndexOf Γ ξ.out : ℂ)) • P ξ with hsG
  have hdiff : ∀ ξ, sF ξ - sG ξ = ((cq ξ : ℤ) : ℂ) • P ξ := by
    intro ξ
    simp only [hsF, hsG, hvF, hvG]
    rw [← sub_smul, ← sub_div]
    congr 1
    have h1 : ((k ξ).toNat : ℂ) - ((-k ξ).toNat : ℂ) = (k ξ : ℂ) := by
      have := Int.toNat_sub_toNat_neg (k ξ)
      exact_mod_cast this
    rw [h1]
    have hne : (orbifoldIndexOf Γ ξ.out : ℂ) ≠ 0 := by
      exact_mod_cast (he_pos ξ).ne'
    simp only [hk, he]
    push_cast
    rw [mul_div_cancel_left₀ _ hne]
  have hsuppF : Function.support sF ⊆ ↑cq.support := by
    intro ξ hξ
    by_contra h0
    have hc : cq ξ = 0 := by simpa [Finsupp.mem_support_iff] using h0
    apply hξ
    simp only [hsF, hvF, hk, hc, mul_zero, Int.toNat_zero, Nat.cast_zero, zero_div, zero_smul]
  have hsuppG : Function.support sG ⊆ ↑cq.support := by
    intro ξ hξ
    by_contra h0
    have hc : cq ξ = 0 := by simpa [Finsupp.mem_support_iff] using h0
    apply hξ
    simp only [hsG, hvG, hk, hc, mul_zero, neg_zero, Int.toNat_zero, Nat.cast_zero, zero_div,
      zero_smul]
  have hfinF : (Function.support sF).Finite := cq.support.finite_toSet.subset hsuppF
  have hfinG : (Function.support sG).Finite := cq.support.finite_toSet.subset hsuppG
  have hLHS : abelFibreSumOf Γ F 0 - abelFibreSumOf Γ (fun τ => (F τ)⁻¹) 0 =
      ∑ᶠ ξ, (sF ξ - sG ξ) := by
    rw [finsum_sub_distrib hfinF hfinG]
    rfl
  rw [hLHS, finsum_congr hdiff]
  have hsupp : Function.support
      (fun ξ : Quotient (MulAction.orbitRel Γ ℍ) => ((cq ξ : ℤ) : ℂ) • P ξ) ⊆ ↑cq.support := by
    intro ξ hξ
    by_contra h0
    have hc : cq ξ = 0 := by simpa [Finsupp.mem_support_iff] using h0
    apply hξ
    simp [hc]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finsupp.sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  exact Int.cast_smul_eq_zsmul ℂ (cq ξ) (P ξ)

end Compare

section Main

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

local notation "πq" => Quotient.mk (MulAction.orbitRel Γ ℍ)

/-- **Abel's necessity, in the `ℍ` engine's terms.** A `Γ`-invariant meromorphic `F` whose orders
are the exponent `c` read through the orbit projection has the period sum of `c` as a period. -/
theorem abel_necessity (c : UpperHalfPlane →₀ ℤ)
    (F : ℍ → ℂ) (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) / 2 : ℕ) *
        Finsupp.mapDomain
          (Quotient.mk (MulAction.orbitRel Γ ℍ)) c
          (Quotient.mk (MulAction.orbitRel Γ ℍ) τ) : ℤ) :
        WithTop ℤ)) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf Γ := by
  set Λ := ModularCurve.periodLatticeOf Γ with hΛ
  set cq := Finsupp.mapDomain (Quotient.mk (MulAction.orbitRel Γ ℍ)) c with hcq
  have hord' : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((orbifoldIndexOf Γ τ : ℤ) * cq (πq τ) : ℤ) :
        WithTop ℤ) := hord

  suffices key : (cq.sum fun ξ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I ξ.out) ∈ Λ by
    have hshift := sum_mapDomain_sub_sum_mem Γ c
    have := Λ.sub_mem key hshift
    simpa [hcq] using this
  by_cases hdeg : ∃ (t : ℂ) (τ : ℍ),
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) = ⊤
  · obtain ⟨t, τ₀, hdeg⟩ := hdeg
    have : cq = 0 := mapDomain_eq_zero_of_order_eq_top F hF cq hord' hdeg
    simp [this]
  push Not at hdeg

  set G : ℍ → ℂ := fun τ => (F τ)⁻¹ with hG
  have hGmero : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => G (ofComplex z)) (τ : ℂ) :=
    fun τ => (hF τ).inv
  have hGΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, G (γ • τ) = G τ := by
    intro γ hγ τ
    simp only [hG, hΓ γ hγ τ]
  have hncG : ∀ (s : ℂ) (τ : ℍ),
      meromorphicOrderAt (fun z : ℂ => G (ofComplex z) - s) (τ : ℂ) ≠ ⊤ := by
    intro s τ h
    have hev := meromorphicOrderAt_eq_top_iff.1 h
    apply hdeg s⁻¹ τ
    apply meromorphicOrderAt_eq_top_iff.2
    filter_upwards [hev] with z hz
    have hz' : (F (ofComplex z))⁻¹ = s := sub_eq_zero.1 hz
    rw [sub_eq_zero, ← inv_inv (F (ofComplex z)), hz']
  have hcuspF : ∀ σ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L) :=
    fun σ => (hcusp σ).imp fun _ h => h.2
  have hcuspG' : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ => G (σ • τ)) atImInfty (𝓝 L) := by
    intro σ
    obtain ⟨L, hL0, hL⟩ := hcusp σ
    exact ⟨L⁻¹, inv_ne_zero hL0, hL.inv₀ hL0⟩
  have hcuspG : ∀ σ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun τ : ℍ => G (σ • τ)) atImInfty (𝓝 L) :=
    fun σ => (hcuspG' σ).imp fun _ h => h.2
  have h0F : (0 : ℂ) ∉ cuspValues F := not_mem_cuspValues_of_ne hcusp
  have h0G : (0 : ℂ) ∉ cuspValues G := not_mem_cuspValues_of_ne hcuspG'

  obtain ⟨t, ht⟩ : (cuspValues F ∪ {0} ∪ Inv.inv '' cuspValues G)ᶜ.Nonempty := by
    have hcount : (cuspValues F ∪ {0} ∪ Inv.inv '' cuspValues G).Countable :=
      ((countable_cuspValues F).union (Set.countable_singleton 0)).union
        ((countable_cuspValues G).image _)
    exact (hcount.dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, not_or,
    not_exists, not_and] at ht
  obtain ⟨⟨htF, ht0⟩, htG⟩ := ht
  have htG' : t⁻¹ ∉ cuspValues G := fun h => htG t⁻¹ h (inv_inv t)

  have h1 : abelFibreSumOf Γ F 0 - abelFibreSumOf Γ F t ∈ Λ :=
    abelFibreSum_sub_mem_of_not_mem_cuspValues F hF hΓ hdeg hcuspF h0F htF
  have h2 : abelFibreSumOf Γ G t⁻¹ - abelFibreSumOf Γ G 0 ∈ Λ :=
    abelFibreSum_sub_mem_of_not_mem_cuspValues G hGmero hGΓ hncG hcuspG htG' h0G
  have h3 : abelFibreSumOf Γ G t⁻¹ = abelFibreSumOf Γ F t :=
    abelFibreSumOf_inv Γ F ht0
  have h4 : abelFibreSumOf Γ F 0 - abelFibreSumOf Γ G 0 ∈ Λ := by
    have := Λ.add_mem h1 h2
    rw [h3] at this
    convert this using 1
    abel
  rwa [abelFibreSum_zero_sub_abelFibreSum_inv_zero F cq hord'] at h4

end Main

end AbelNecessityOf

/-- **Abel's necessity at `X_H`.** For `Γ ≤ SL(2, ℤ)` of finite index, a `Γ`-invariant meromorphic
`F : ℍ → ℂ` whose order at `τ` is the orbifold index of `τ` times the exponent `c` at the orbit of
`τ` has the period sum of `c` as a period of `Γ`. -/
theorem abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (c : UpperHalfPlane →₀ ℤ)
    (F : UpperHalfPlane → ℂ)
    (hF : ∀ τ : UpperHalfPlane, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ τ : UpperHalfPlane, F (γ • τ) = F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : UpperHalfPlane => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : UpperHalfPlane, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((Nat.card (MulAction.stabilizer
            (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) / 2 : ℕ) *
        Finsupp.mapDomain (Quotient.mk (MulAction.orbitRel Γ UpperHalfPlane)) c
          (Quotient.mk (MulAction.orbitRel Γ UpperHalfPlane) τ) : ℤ) : WithTop ℤ)) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf Γ :=
  AbelNecessityOf.abel_necessity c F hF hΓ hcusp hord

end ModularCurve

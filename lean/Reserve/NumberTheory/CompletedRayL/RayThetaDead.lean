/-
  The θ-series of a narrow ray class character.

  For a modulus `𝔣` and a character `χ` of the narrow ray class group, the Dirichlet series
  `rayClassLSeries 𝔣 χ` is a finite sum of per-class series. This module builds the θ-side of the
  analytic continuation of the non-trivial characters:

  * the weight `χ_𝔞(x) = χ((x)𝔞⁻¹)` on the lattice of a fractional ideal `𝔞`, together with the
    sign character `signAt S` and the archimedean polynomial weight `∏_{v∈S} x_v`;
  * the θ-series
    `Θ(t) = ∑_{x ∈ 𝔞} χ_𝔞(x) · signAt S x · ∏_{v∈S} x_v · exp(-π t heckeForm x)`
    and its summability, by Gaussian domination;
  * the finite Fourier expansion on `𝓞 K ⧸ 𝔣`, the Gauss summand, and its independence of the
    Gauss datum;
  * the coset partition `(𝓞 K ⧸ 𝔣) ≃ (𝔞 ⧸ 𝔣𝔞)`, which turns the lattice sum into a finite sum of
    translates of the coset `x₀ + 𝔣𝔞`.

  The archimedean side is the port's: mathlib's `mixedEmbedding` and `normAtPlace`, the port's
  `placeParam`/`yParam`/`unitPart`, and the `multiIdealTheta`/`scaledGram` machinery. The pin's own
  `euclidean` layer is not used.

  Source (pinned `aa2d8b3`), the ray-class block of the pin's completed-L functional equation:
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_M4aTorus_completedRayL_fe.lean>.

-/
module

public import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData
public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.Places
public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.Mellin
public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.ThetaKernel
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units
  NumberField.Units.dirichletUnitTheorem NumberField.RayClass NumberField.RayClassCharacter
  NumberField.CompletedDedekindZeta
open Real MeasureTheory Set Filter Topology Complex
open scoped Classical nonZeroDivisors

noncomputable section

/- SHELF COPY -- imported by nothing.

Unused by the row and by every identified consumer of the row (the two cyclotomic density nodes consume
the headline only; the out-of-cone Artin-L consumer in `spec/` consumes the definitions only). These
declarations were reachable from no live declaration in the silo, so they were moved here to keep
`CompletedRayL` to what the row uses. -/

noncomputable section

namespace NumberField.RayClassLSeries

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
variable (S : Finset {w : InfinitePlace K // w.IsReal})
variable (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
variable (S : Finset {w : InfinitePlace K // w.IsReal})
variable (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-! ## §1. Sign, ideal and character algebra -/

theorem signAt_mul (x y : K) : signAt K S (x * y) = signAt K S x * signAt K S y := by
  unfold signAt
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by
    rw [map_mul, sign_mul, SignType.coe_mul, Int.cast_mul]

theorem signAt_mul_self {x : K} (hx : x ≠ 0) : signAt K S x * signAt K S x = 1 := by
  unfold signAt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ => ?_
  have hne : embedding_of_isReal v.2 x ≠ 0 := (map_ne_zero _).mpr hx
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num

theorem norm_signAt {x : K} (hx : x ≠ 0) : ‖signAt K S x‖ = 1 := by
  unfold signAt
  rw [Complex.norm_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  have hne : embedding_of_isReal v.2 x ≠ 0 := (map_ne_zero _).mpr hx
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num

theorem signAt_eq_one_of_totallyPositive {x : K} (h : ∀ τ : K →+* ℝ, 0 < τ x) :
    signAt K S x = 1 := by
  unfold signAt
  refine Finset.prod_eq_one fun v _ => ?_
  rw [sign_pos (h _)]; norm_num

abbrev prinFI (α : 𝓞 K) : FractionalIdeal (𝓞 K)⁰ K :=
  ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)

theorem prinFI_ne_zero {α : 𝓞 K} (hα : α ≠ 0) : prinFI K α ≠ 0 := by
  rw [prinFI, Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
  exact hα

private theorem prinFI_zero : prinFI K (0 : 𝓞 K) = 0 := by
  rw [prinFI, Ideal.span_singleton_eq_bot.mpr rfl, FractionalIdeal.coeIdeal_bot]

theorem chiIdeal_zero : chiIdeal K 𝔣 χ 0 = 0 := by
  rw [chiIdeal, dite_eq_right (not_not.mpr rfl)]

theorem prinFI_mul (α β : 𝓞 K) : prinFI K (α * β) = prinFI K α * prinFI K β := by
  rw [prinFI, ← Ideal.span_singleton_mul_span_singleton, FractionalIdeal.coeIdeal_mul]

theorem chiIdeal_mul_of_mem {I J : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (hIc : Units.mk0 I hI ∈ coprimeToModulus K 𝔣)
    (hJc : Units.mk0 J hJ ∈ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ (I * J) = chiIdeal K 𝔣 χ I * chiIdeal K 𝔣 χ J := by
  have hIJ : I * J ≠ 0 := mul_ne_zero hI hJ
  have hmk : Units.mk0 (I * J) hIJ = Units.mk0 I hI * Units.mk0 J hJ := Units.ext rfl
  have hIJc : Units.mk0 (I * J) hIJ ∈ coprimeToModulus K 𝔣 := by
    rw [hmk]; exact mul_mem hIc hJc
  rw [chiIdeal, dite_eq_left hIJ, dite_eq_left hIJc, chiIdeal, dite_eq_left hI, dite_eq_left hIc, chiIdeal, dite_eq_left hJ,
    dite_eq_left hJc, ← map_mul, ← map_mul]
  congr 2
  exact Subtype.ext hmk

theorem chiIdeal_ne_zero_of_mem {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    (hIc : Units.mk0 I hI ∈ coprimeToModulus K 𝔣) : chiIdeal K 𝔣 χ I ≠ 0 := by
  rw [chiIdeal, dite_eq_left hI, dite_eq_left hIc]
  set g := NarrowRayClassGroup.mk K 𝔣 ⟨Units.mk0 I hI, hIc⟩
  intro h
  have : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem chiIdeal_eq_zero_of_not_mem {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    (hIc : Units.mk0 I hI ∉ coprimeToModulus K 𝔣) : chiIdeal K 𝔣 χ I = 0 := by
  rw [chiIdeal, dite_eq_left hI, dite_eq_right hIc]

section RayThetaElementary

-- Shadow the top-level (explicit) section variables by implicit ones so that the ported proof
-- terms elaborate unchanged.
-- that the ported proof terms elaborate unchanged.  Inside this section calls to the *public*
-- lemmas declared above need their explicit `K 𝔣 χ` prefix.
variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

private theorem prin_mem_coprime_of_mul {α δ : 𝓞 K} (hα : α ≠ 0) (hδ : δ ≠ 0)
    (h : Units.mk0 (prinFI K (α * δ)) (prinFI_ne_zero K (mul_ne_zero hα hδ)) ∈
      coprimeToModulus K 𝔣) :
    Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 := by
  rw [mem_coprimeToModulus_iff] at h ⊢
  intro v hv
  have h2 := h v hv
  rw [Units.val_mk0, prinFI_mul,
    FractionalIdeal.count_mul K v (prinFI_ne_zero K hα) (prinFI_ne_zero K hδ)] at h2
  have ha : 0 ≤ FractionalIdeal.count K v (prinFI K α) := FractionalIdeal.count_coe_nonneg K v _
  have hd : 0 ≤ FractionalIdeal.count K v (prinFI K δ) := FractionalIdeal.count_coe_nonneg K v _
  rw [Units.val_mk0]
  linarith

private theorem prin_mem_coprime_of_sub_one_mem {γ : 𝓞 K} (hγ : γ ≠ 0) (h1 : γ - 1 ∈ 𝔣) :
    Units.mk0 (prinFI K γ) (prinFI_ne_zero K hγ) ∈ coprimeToModulus K 𝔣 := by
  have := principalUnit_mem_coprimeToModulus K hγ h1
  rw [mem_coprimeToModulus_iff] at this ⊢
  intro v hv
  rw [Units.val_mk0]
  have h := this v hv
  rwa [principalUnit_val] at h

private theorem chiFin_of_sub_mem_eq (hS : IsParity K 𝔣 χ S)
    (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) {α β : 𝓞 K} (h : α - β ∈ 𝔣) (hβ : β ≠ 0)
    (hβc : Units.mk0 (prinFI K β) (prinFI_ne_zero K hβ) ∈ coprimeToModulus K 𝔣) :
    chiFin K 𝔣 χ S α = chiFin K 𝔣 χ S β ∧
      ∃ hα : α ≠ 0, Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 := by
  obtain ⟨δ, hδ⟩ := exists_mul_sub_one_mem_of_counts_zero K h𝔣 hβ
    (fun v hv => by
      have := (mem_coprimeToModulus_iff K).mp hβc v hv
      rwa [Units.val_mk0] at this)
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_sub, neg_mem_iff] at hδ
    exact h𝔣' ((Ideal.eq_top_iff_one _).mpr hδ)
  have hαδ : α * δ - 1 ∈ 𝔣 := by
    have e : α * δ - 1 = (α - β) * δ + (β * δ - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ h) hδ
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_sub, neg_mem_iff] at hαδ
    exact h𝔣' ((Ideal.eq_top_iff_one _).mpr hαδ)
  have hαδc := prin_mem_coprime_of_sub_one_mem (mul_ne_zero hα0 hδ0) hαδ
  have hβδc := prin_mem_coprime_of_sub_one_mem (mul_ne_zero hβ hδ0) hδ
  have hαc := prin_mem_coprime_of_mul hα0 hδ0 hαδc
  have hδc : Units.mk0 (prinFI K δ) (prinFI_ne_zero K hδ0) ∈ coprimeToModulus K 𝔣 := by
    have hδβ : Units.mk0 (prinFI K (δ * β)) (prinFI_ne_zero K (mul_ne_zero hδ0 hβ)) ∈
        coprimeToModulus K 𝔣 := by
      convert hβδc using 2; rw [mul_comm]
    exact prin_mem_coprime_of_mul hδ0 hβ hδβ
  refine ⟨?_, hα0, hαc⟩
  have hPα := hS (α * δ) (mul_ne_zero hα0 hδ0) hαδ
  have hPβ := hS (β * δ) (mul_ne_zero hβ hδ0) hδ
  change chiIdeal K 𝔣 χ (prinFI K (α * δ)) = _ at hPα
  change chiIdeal K 𝔣 χ (prinFI K (β * δ)) = _ at hPβ
  rw [prinFI_mul, chiIdeal_mul_of_mem K 𝔣 χ (prinFI_ne_zero K hα0) (prinFI_ne_zero K hδ0) hαc hδc]
    at hPα
  rw [prinFI_mul, chiIdeal_mul_of_mem K 𝔣 χ (prinFI_ne_zero K hβ) (prinFI_ne_zero K hδ0) hβc hδc]
    at hPβ
  have cα : ((α * δ : 𝓞 K) : K) = (α : K) * (δ : K) := by push_cast; rfl
  have cβ : ((β * δ : 𝓞 K) : K) = (β : K) * (δ : K) := by push_cast; rfl
  rw [cα, signAt_mul] at hPα
  rw [cβ, signAt_mul] at hPβ
  have hD := chiIdeal_ne_zero_of_mem K 𝔣 χ (prinFI_ne_zero K hδ0) hδc
  have sα := signAt_mul_self K S (RingOfIntegers.coe_ne_zero_iff.mpr hα0 : (α : K) ≠ 0)
  have sβ := signAt_mul_self K S (RingOfIntegers.coe_ne_zero_iff.mpr hβ : (β : K) ≠ 0)
  have key : chiIdeal K 𝔣 χ (prinFI K δ) * (chiFin K 𝔣 χ S α - chiFin K 𝔣 χ S β) = 0 := by
    unfold chiFin
    change chiIdeal K 𝔣 χ (prinFI K δ)
      * (chiIdeal K 𝔣 χ (prinFI K α) * signAt K S (α : K)
        - chiIdeal K 𝔣 χ (prinFI K β) * signAt K S (β : K)) = 0
    linear_combination (signAt K S (α : K)) * hPα - (signAt K S (β : K)) * hPβ
      + (signAt K S (δ : K)) * sα - (signAt K S (δ : K)) * sβ
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 hD
  · exact sub_eq_zero.mp h0

end RayThetaElementary

theorem chiFin_congr (hS : IsParity K 𝔣 χ S) (h𝔣' : 𝔣 ≠ ⊤) {α β : 𝓞 K}
    (h : α - β ∈ 𝔣) (hβ : β ≠ 0)
    (hβc : Units.mk0 (prinFI K β) (prinFI_ne_zero K hβ) ∈ coprimeToModulus K 𝔣) :
    chiFin K 𝔣 χ S α = chiFin K 𝔣 χ S β := by
  by_cases h𝔣 : 𝔣 = ⊥
  · subst h𝔣
    rw [Ideal.mem_bot, sub_eq_zero] at h
    rw [h]
  exact (chiFin_of_sub_mem_eq hS h𝔣 h𝔣' h hβ hβc).1

theorem chiFin_zero : chiFin K 𝔣 χ S (0 : 𝓞 K) = 0 := by
  unfold chiFin
  change chiIdeal K 𝔣 χ (prinFI K 0) * _ = 0
  rw [prinFI_zero, chiIdeal_zero, zero_mul]

theorem chiFin_eq_zero_of_not_mem {α : 𝓞 K} (hα : α ≠ 0)
    (hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∉ coprimeToModulus K 𝔣) :
    chiFin K 𝔣 χ S α = 0 := by
  unfold chiFin
  change chiIdeal K 𝔣 χ (prinFI K α) * _ = 0
  rw [chiIdeal_eq_zero_of_not_mem K 𝔣 χ (prinFI_ne_zero K hα) hαc, zero_mul]

theorem chiFin_mul (α β : 𝓞 K) :
    chiFin K 𝔣 χ S (α * β) = chiFin K 𝔣 χ S α * chiFin K 𝔣 χ S β := by
  by_cases hα : α = 0
  · rw [hα, zero_mul, chiFin_zero, zero_mul]
  by_cases hβ : β = 0
  · rw [hβ, mul_zero, chiFin_zero, mul_zero]
  by_cases hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣
  · by_cases hβc : Units.mk0 (prinFI K β) (prinFI_ne_zero K hβ) ∈ coprimeToModulus K 𝔣
    · unfold chiFin
      change chiIdeal K 𝔣 χ (prinFI K (α * β)) * _ =
        chiIdeal K 𝔣 χ (prinFI K α) * _ * (chiIdeal K 𝔣 χ (prinFI K β) * _)
      rw [prinFI_mul,
        chiIdeal_mul_of_mem K 𝔣 χ (prinFI_ne_zero K hα) (prinFI_ne_zero K hβ) hαc hβc,
        show ((α * β : 𝓞 K) : K) = (α : K) * (β : K) from
          map_mul (algebraMap (𝓞 K) K) α β, signAt_mul]
      ring
    · rw [chiFin_eq_zero_of_not_mem K 𝔣 χ S hβ hβc, mul_zero]
      refine chiFin_eq_zero_of_not_mem K 𝔣 χ S (mul_ne_zero hα hβ) fun h => hβc ?_
      exact prin_mem_coprime_of_mul hβ hα (by simpa only [mul_comm α β] using h)
  · rw [chiFin_eq_zero_of_not_mem K 𝔣 χ S hα hαc, zero_mul]
    exact chiFin_eq_zero_of_not_mem K 𝔣 χ S (mul_ne_zero hα hβ) fun h =>
      hαc (prin_mem_coprime_of_mul hα hβ h)

/-! ## §2. The weight of the theta-series -/

section RayThetaAlgebra

-- The private lemmas below use implicit section variables, so the ported proof terms elaborate
-- unchanged; calls to the public lemmas need their explicit `K 𝔣 χ 𝔞` prefix.
variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

private theorem abs_discr_pos : 0 < |(discr K : ℝ)| :=
  abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

private theorem absNorm_units_pos :
    0 < ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
  have h : FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    fun h0 => Units.ne_zero 𝔞 (FractionalIdeal.absNorm_eq_zero_iff.mp h0)
  have hpos : (0 : ℚ) < FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm h)
  exact_mod_cast hpos

private theorem prod_embedding_unit_mul (u : (𝓞 K)ˣ) (x : K) :
    (∏ v ∈ S, ((embedding_of_isReal v.2 (((u : 𝓞 K) : K) * x) : ℝ) : ℂ))
      = (∏ v ∈ S, ((embedding_of_isReal v.2 ((u : 𝓞 K) : K) : ℝ) : ℂ))
        * (∏ v ∈ S, ((embedding_of_isReal v.2 x : ℝ) : ℂ)) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [map_mul, ofReal_mul]

private theorem signAt_mul_prod_embedding_eq_prod_place (u : (𝓞 K)ˣ) :
    signAt K S ((u : 𝓞 K) : K)
        * (∏ v ∈ S, ((embedding_of_isReal v.2 ((u : 𝓞 K) : K) : ℝ) : ℂ))
      = (∏ v ∈ S, (((v : InfinitePlace K) ((u : 𝓞 K) : K) : ℝ) : ℂ)) := by
  have hcast : ∀ s : SignType, ((s : ℤ) : ℂ) = ((s : ℝ) : ℂ) := fun s => by
    rcases s with _ | _ | _ <;> simp
  unfold signAt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs,
    ← sign_mul_self (embedding_of_isReal v.2 ((u : 𝓞 K) : K)), ofReal_mul, hcast]

private theorem norm_chiIdeal_of_mem (h𝔣 : 𝔣 ≠ ⊥) {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    (hIc : Units.mk0 I hI ∈ coprimeToModulus K 𝔣) : ‖chiIdeal K 𝔣 χ I‖ = 1 := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := NumberField.RayClass.finite K h𝔣
  rw [chiIdeal, dite_eq_left hI, dite_eq_left hIc]
  set g := NarrowRayClassGroup.mk K 𝔣 ⟨Units.mk0 I hI, hIc⟩
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpow : (χ g) ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow hfin.orderOf_pos.ne'

private theorem chiFin_congr_of_sub_mem (hS : IsParity K 𝔣 χ S) (h𝔣' : 𝔣 ≠ ⊤) {α β : 𝓞 K}
    (h : α - β ∈ 𝔣) : chiFin K 𝔣 χ S α = chiFin K 𝔣 χ S β := by
  by_cases h𝔣 : 𝔣 = ⊥
  · subst h𝔣
    rw [Ideal.mem_bot, sub_eq_zero] at h
    rw [h]
  have h' : β - α ∈ 𝔣 := by rw [← neg_sub]; exact neg_mem h
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [chiFin_zero]
    by_cases hα0 : α = 0
    · rw [hα0, chiFin_zero]
    by_cases hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα0) ∈ coprimeToModulus K 𝔣
    · obtain ⟨_, hβ0', _⟩ := chiFin_of_sub_mem_eq hS h𝔣 h𝔣' h' hα0 hαc
      exact absurd rfl hβ0'
    · exact chiFin_eq_zero_of_not_mem K 𝔣 χ S hα0 hαc
  by_cases hβc : Units.mk0 (prinFI K β) (prinFI_ne_zero K hβ0) ∈ coprimeToModulus K 𝔣
  · exact (chiFin_of_sub_mem_eq hS h𝔣 h𝔣' h hβ0 hβc).1
  rw [chiFin_eq_zero_of_not_mem K 𝔣 χ S hβ0 hβc]
  by_cases hα0 : α = 0
  · rw [hα0, chiFin_zero]
  by_cases hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα0) ∈ coprimeToModulus K 𝔣
  · obtain ⟨_, _, hβc'⟩ := chiFin_of_sub_mem_eq hS h𝔣 h𝔣' h' hα0 hαc
    exact absurd hβc' hβc
  · exact chiFin_eq_zero_of_not_mem K 𝔣 χ S hα0 hαc

private theorem exists_mem_sub_one_mem_of_coprime (h𝔣 : 𝔣 ≠ ⊥) {I : FractionalIdeal (𝓞 K)⁰ K}
    (hI1 : I ≤ 1) (hI0 : I ≠ 0)
    (hIc : Units.mk0 I hI0 ∈ coprimeToModulus K 𝔣) : ∃ a : 𝓞 K, (a : K) ∈ I ∧ a - 1 ∈ 𝔣 := by
  obtain ⟨I₀, hI₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hI1
  have hI₀0 : I₀ ≠ ⊥ := by
    rintro rfl
    exact hI0 (by rw [← hI₀, FractionalIdeal.coeIdeal_bot])
  have hsup : I₀ ⊔ 𝔣 = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hm𝔣 : 𝔣 ≤ m := le_trans le_sup_right hle
    have hmI : I₀ ≤ m := le_trans le_sup_left hle
    have hmbot : m ≠ ⊥ := fun h => h𝔣 (le_bot_iff.mp (h ▸ hm𝔣))
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨m, hm.isPrime, hmbot⟩
    have hvdvd : v.asIdeal ∣ 𝔣 := Ideal.dvd_iff_le.mpr hm𝔣
    have hvI : v.asIdeal ∣ I₀ := Ideal.dvd_iff_le.mpr hmI
    have hcnt := (mem_coprimeToModulus_iff K).mp hIc v hvdvd
    rw [Units.val_mk0, ← hI₀, FractionalIdeal.count_coe K v (show I₀ ≠ 0 from hI₀0)] at hcnt
    have hz : (Associates.mk v.asIdeal).count (Associates.mk I₀).factors = 0 := by
      exact_mod_cast hcnt
    exact ((Associates.count_ne_zero_iff_dvd (show I₀ ≠ 0 from hI₀0) v.irreducible).mpr hvI) hz
  have h1 : (1 : 𝓞 K) ∈ I₀ ⊔ 𝔣 := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨a, ha, f, hf, haf⟩ := Submodule.mem_sup.mp h1
  refine ⟨a, ?_, ?_⟩
  · rw [← hI₀, FractionalIdeal.mem_coeIdeal]
    exact ⟨a, ha, rfl⟩
  · have : a - 1 = -f := by linear_combination haf
    rw [this]
    exact neg_mem hf

end RayThetaAlgebra

/-- The covolume normalisation of the lattice `𝔞`: the scale the θ-series is summed at. It is the
pin's `c`, fixed by `c ^ (-nK) = |disc K| · N𝔣 · N𝔞² · 2 ^ (-2 r₂)`: the archimedean `2 ^ (-2 r₂)` is
exactly what the wide case's covolume comparison contributes (`covol ^ (-s) · |disc| ^ (s/2) =
N𝔞 ^ (-s) · 2 ^ (r₂ s)`), and it is what makes the Mellin transform of the kernel land on
`completedRayL` with its `Γ_ℂ` block rather than `Γ_ℂ · 2 ^ (s - 1)`. -/
def rayScale : ℝ :=
  (|(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ)
      * (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ 2
      * (4 : ℝ) ^ (-(nrComplexPlaces K) : ℤ))
    ^ (-(1 : ℝ) / (Module.finrank ℚ K : ℝ))

theorem rayScale_pos (h𝔣 : 𝔣 ≠ ⊥) : 0 < rayScale K 𝔣 𝔞 := by
  unfold rayScale
  refine Real.rpow_pos_of_pos ?_ _
  have hdiscr : (0:ℝ) < |(discr K : ℝ)| := abs_discr_pos
  have hnorm : (0:ℝ) < (Ideal.absNorm 𝔣 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔣))
  exact mul_pos (mul_pos (mul_pos hdiscr hnorm) (pow_pos absNorm_units_pos 2)) (by positivity)

def rayWeight (x : K) : ℂ :=
  if x = 0 then (if 𝔣 = ⊤ then 1 else 0)
  else chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
    * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))

def uWeight (x : K) : ℂ :=
  chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
    * signAt K S x

def rayPolyWeight (x : K) : ℂ :=
  ∏ v ∈ S, ((embedding_of_isReal v.2 x : ℝ) : ℂ)

theorem spanSingleton_unit (u : (𝓞 K)ˣ) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (((u : 𝓞 K) : K)) = 1 := by
  have h := FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 K)⁰) (P := K) (x := (u : 𝓞 K))
  rw [← h, Ideal.span_singleton_eq_top.mpr (Units.isUnit u), FractionalIdeal.coeIdeal_top]

theorem uWeight_unit_smul (u : (𝓞 K)ˣ) (x : K) :
    uWeight K 𝔣 χ S 𝔞 (((u : 𝓞 K) : K) * x)
      = signAt K S ((u : 𝓞 K) : K) * uWeight K 𝔣 χ S 𝔞 x := by
  unfold uWeight
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, spanSingleton_unit K u,
    one_mul, signAt_mul]
  ring

theorem uWeight_mul_prod_embedding_unit_smul (u : (𝓞 K)ˣ) (x : K) :
    uWeight K 𝔣 χ S 𝔞 (((u : 𝓞 K) : K) * x)
        * (∏ v ∈ S, ((embedding_of_isReal v.2 (((u : 𝓞 K) : K) * x) : ℝ) : ℂ))
      = (∏ v ∈ S, ((v.1 (((u : 𝓞 K) : K)) : ℝ) : ℂ))
          * (uWeight K 𝔣 χ S 𝔞 x * (∏ v ∈ S, ((embedding_of_isReal v.2 x : ℝ) : ℂ))) := by
  rw [uWeight_unit_smul K 𝔣 χ S 𝔞 u x, prod_embedding_unit_mul u x,
    ← signAt_mul_prod_embedding_eq_prod_place u]
  ring

theorem norm_rayWeight_le_one (h𝔣 : 𝔣 ≠ ⊥) (x : K) : ‖rayWeight K 𝔣 χ 𝔞 x‖ ≤ 1 := by
  rw [rayWeight]
  split_ifs with hx htop
  · simp
  · simp
  · rcases eq_or_ne (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) 0 with h0 | h0
    · rw [h0, chiIdeal_zero]
      simp
    · by_cases hc : Units.mk0 _ h0 ∈ coprimeToModulus K 𝔣
      · rw [norm_chiIdeal_of_mem h𝔣 h0 hc]
      · rw [chiIdeal_eq_zero_of_not_mem K 𝔣 χ h0 hc]
        simp

/-! ## §3. The theta-series and its summability -/

def heckeForm (x : K) : ℝ := ∑ w : InfinitePlace K, (mult w : ℝ) * (w x) ^ 2

def rayFoldSummand (t : ℝ) (x : K) : ℂ :=
  uWeight K 𝔣 χ S 𝔞 x * rayPolyWeight K S x
    * ((Real.exp (-π * rayScale K 𝔣 𝔞 * t * heckeForm K x) : ℝ) : ℂ)

-- The unit law of `rayFoldSummand` — the action of the units on the archimedean parameter — is
-- stated here through `uWeight_mul_prod_embedding_unit_smul`; in the `(t, u)` coordinates it is the
-- invariance of the integrand under `unitSMulLattice`, over the fundamental domain `unitBox`.
section RayThetaSummability

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

/-- Products of nonnegative real factors are monotone (`ℝ` has no `MulLeftMono` instance). -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    s.prod f ≤ s.prod g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hga : f a ≤ g a := h a (Finset.mem_insert_self _ _)
    have hfs : 0 ≤ s.prod f :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' : s.prod f ≤ s.prod g :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga ih' hfs (le_trans hfa hga)

/-- The one-variable bound `r · e^{-μ r²} ≤ 1 + 1/μ` used to absorb the polynomial weight. -/
theorem r_mul_exp_neg_mul_sq_le {μ : ℝ} (hμ : 0 < μ) {r : ℝ} (hr : 0 ≤ r) :
    r * Real.exp (-(μ * r ^ 2)) ≤ 1 + 1 / μ := by
  have hexp : 1 + μ * r ^ 2 ≤ Real.exp (μ * r ^ 2) := by
    have h := Real.add_one_le_exp (μ * r ^ 2); linarith
  have hpos : 0 < Real.exp (μ * r ^ 2) := Real.exp_pos _
  have hkey : r * Real.exp (-(μ * r ^ 2)) = r / Real.exp (μ * r ^ 2) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  have hCpos : (0 : ℝ) < 1 + 1 / μ := by positivity
  rw [hkey, div_le_iff₀ hpos]
  rcases le_total r 1 with h1 | h1
  · have he1 : (1 : ℝ) ≤ Real.exp (μ * r ^ 2) := by
      have hμr : 0 ≤ μ * r ^ 2 := mul_nonneg hμ.le (sq_nonneg r)
      linarith
    have hmono : (1 + 1 / μ) ≤ (1 + 1 / μ) * Real.exp (μ * r ^ 2) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left he1 hCpos.le
    have h1le : (1 : ℝ) ≤ 1 + 1 / μ := by linarith [show (0 : ℝ) < 1 / μ from by positivity]
    linarith
  · have hr2 : r ≤ r ^ 2 := by nlinarith
    have hmr : μ * r ≤ μ * r ^ 2 := mul_le_mul_of_nonneg_left hr2 hμ.le
    have h2 : r ≤ (1 / μ) * Real.exp (μ * r ^ 2) := by
      have hrw : (1 / μ) * Real.exp (μ * r ^ 2) = Real.exp (μ * r ^ 2) / μ := by
        rw [one_div, div_eq_inv_mul]
      rw [hrw, le_div_iff₀ hμ]
      nlinarith
    nlinarith [h2, hCpos]

/-- `∑_{v ∈ S} v(x)² ≤ heckeForm x`: the archimedean form dominates the polynomial weight. -/
private theorem sum_sq_le_heckeForm (x : K) :
    ∑ v ∈ S, (v.1 x) ^ 2 ≤ heckeForm K x := by
  have h1 : (∑ w ∈ S.image (Subtype.val : {w : InfinitePlace K // w.IsReal} → InfinitePlace K),
      (w x) ^ 2) = ∑ v ∈ S, (v.1 x) ^ 2 := by
    rw [Finset.sum_image]
    exact fun a _ b _ h => Subtype.ext h
  rw [← h1, heckeForm]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun w _ _ => by positivity)) ?_
  exact Finset.sum_le_sum fun w _ => by
    have h := one_le_mult (K := K) (w := w)
    nlinarith [sq_nonneg (w x)]

theorem norm_rayPolyWeight (x : K) : ‖rayPolyWeight K S x‖ = ∏ v ∈ S, (v.1 x) := by
  rw [rayPolyWeight, Complex.norm_prod]
  exact Finset.prod_congr rfl fun v _ => by
    rw [Complex.norm_real]
    exact norm_embedding_of_isReal v.2 x

theorem prod_place_le {μ C : ℝ}
    (hC : ∀ r : ℝ, 0 ≤ r → r * Real.exp (-(μ * r ^ 2)) ≤ C) (x : K) :
    ∏ v ∈ S, (v.1 x) ≤ C ^ S.card * Real.exp (μ * ∑ v ∈ S, (v.1 x) ^ 2) := by
  have hfac : ∀ v ∈ S, (v.1 x) ≤ C * Real.exp (μ * (v.1 x) ^ 2) := by
    intro v _
    have h := hC (v.1 x) (apply_nonneg _ _)
    have hsplit : ((v.1 x) * Real.exp (-(μ * (v.1 x) ^ 2))) * Real.exp (μ * (v.1 x) ^ 2)
        = (v.1 x) := by
      rw [mul_assoc, ← Real.exp_add]
      have hz : -(μ * (v.1 x) ^ 2) + μ * (v.1 x) ^ 2 = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    calc (v.1 x) = ((v.1 x) * Real.exp (-(μ * (v.1 x) ^ 2))) * Real.exp (μ * (v.1 x) ^ 2) :=
          hsplit.symm
      _ ≤ C * Real.exp (μ * (v.1 x) ^ 2) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  refine le_trans (prod_le_prod_nonneg S (fun v _ => apply_nonneg _ _) hfac) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]

theorem norm_uWeight_le_one (h𝔣 : 𝔣 ≠ ⊥) (x : K) :
    ‖uWeight K 𝔣 χ S 𝔞 x‖ ≤ 1 := by
  have hchi : ‖chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))‖ ≤ 1 := by
    rcases eq_or_ne (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) 0 with h0 | h0
    · rw [h0, chiIdeal_zero]; simp
    · by_cases hc : Units.mk0 _ h0 ∈ coprimeToModulus K 𝔣
      · rw [norm_chiIdeal_of_mem h𝔣 h0 hc]
      · rw [chiIdeal_eq_zero_of_not_mem K 𝔣 χ h0 hc]; simp
  by_cases hx : x = 0
  · subst hx
    have hzero : uWeight K 𝔣 χ S 𝔞 (0 : K) = 0 := by
      rw [uWeight, FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero, zero_mul]
    rw [hzero, norm_zero]; norm_num
  · rw [uWeight, norm_mul, norm_signAt K S hx, mul_one]
    exact hchi

private theorem summable_raySummand_of_norm_le (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    Summable fun a : nonzeroIdeal K 𝔞 => rayFoldSummand K 𝔣 χ S 𝔞 t (a : K) := by
  have hc : 0 < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hct : 0 < (rayScale K 𝔣 𝔞 * t) / 2 := half_pos (mul_pos hc ht)
  set C : ℝ := 1 + 1 / ((rayScale K 𝔣 𝔞 * t) / 2) with hCdef
  have hC : (0 : ℝ) ≤ C := by positivity
  have hbase : Summable fun a : nonzeroIdeal K 𝔞 =>
      Real.exp (-(π * ∑ w, (((rayScale K 𝔣 𝔞 * t) / 2) * (mult w : ℝ)) * (w (a : K)) ^ 2)) :=
    summable_exp_neg_pi_placeParam K 𝔞
      (fun w => mul_pos hct (Nat.cast_pos.mpr mult_pos))
  have hbase' : Summable fun a : nonzeroIdeal K 𝔞 =>
      Real.exp (-(π * (((rayScale K 𝔣 𝔞 * t) / 2) * heckeForm K (a : K)))) := by
    have hsum : ∀ a : nonzeroIdeal K 𝔞,
        (∑ w, (((rayScale K 𝔣 𝔞 * t) / 2) * (mult w : ℝ)) * (w (a : K)) ^ 2)
          = ((rayScale K 𝔣 𝔞 * t) / 2) * heckeForm K (a : K) := fun a => by
      rw [heckeForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    exact hbase.congr fun a => by rw [hsum a]
  have hbound : ∀ a : nonzeroIdeal K 𝔞,
      ‖rayFoldSummand K 𝔣 χ S 𝔞 t (a : K)‖
        ≤ C ^ S.card * Real.exp (-(π * (((rayScale K 𝔣 𝔞 * t) / 2) * heckeForm K (a : K)))) := by
    intro a
    have hW := norm_uWeight_le_one (χ := χ) (S := S) (𝔞 := 𝔞) h𝔣 (a : K)
    have hpoly := prod_place_le (S := S) (fun r hr => r_mul_exp_neg_mul_sq_le hct hr) (a : K)
    have hstep : ‖rayFoldSummand K 𝔣 χ S 𝔞 t (a : K)‖
        = ‖uWeight K 𝔣 χ S 𝔞 (a : K)‖ * (∏ v ∈ S, (v.1 (a : K)))
          * Real.exp (-π * rayScale K 𝔣 𝔞 * t * heckeForm K (a : K)) := by
      rw [rayFoldSummand, norm_mul, norm_mul, norm_rayPolyWeight]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hstep]
    have hH := sum_sq_le_heckeForm (S := S) (a : K)
    have hprod0 : (0 : ℝ) ≤ ∏ v ∈ S, (v.1 (a : K)) :=
      Finset.prod_nonneg fun v _ => apply_nonneg _ _
    have hCk : (0 : ℝ) ≤ C ^ S.card := pow_nonneg hC _
    have hE0 : (0 : ℝ) ≤ Real.exp (-π * rayScale K 𝔣 𝔞 * t * heckeForm K (a : K)) :=
      (Real.exp_pos _).le
    have hstep2 : ‖uWeight K 𝔣 χ S 𝔞 (a : K)‖ * (∏ v ∈ S, (v.1 (a : K)))
        ≤ 1 * (C ^ S.card * Real.exp (((rayScale K 𝔣 𝔞 * t) / 2)
            * ∑ v ∈ S, (v.1 (a : K)) ^ 2)) :=
      mul_le_mul hW hpoly hprod0 (by norm_num)
    refine (mul_le_mul_of_nonneg_right hstep2 hE0).trans ?_
    have hAB : (1 * (C ^ S.card * Real.exp (((rayScale K 𝔣 𝔞 * t) / 2)
            * ∑ v ∈ S, (v.1 (a : K)) ^ 2)))
          * Real.exp (-π * rayScale K 𝔣 𝔞 * t * heckeForm K (a : K))
        = C ^ S.card * Real.exp (((rayScale K 𝔣 𝔞 * t) / 2) * ∑ v ∈ S, (v.1 (a : K)) ^ 2
            + (-π * rayScale K 𝔣 𝔞 * t * heckeForm K (a : K))) := by
      rw [one_mul, mul_assoc, ← Real.exp_add]
    rw [hAB]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCk
    have hH0 : (0 : ℝ) ≤ heckeForm K (a : K) :=
      Finset.sum_nonneg fun w _ => by positivity
    have h1 : (rayScale K 𝔣 𝔞 * t) / 2 * ∑ v ∈ S, (v.1 (a : K)) ^ 2
        ≤ (rayScale K 𝔣 𝔞 * t) / 2 * heckeForm K (a : K) :=
      mul_le_mul_of_nonneg_left hH hct.le
    have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have h2 : (rayScale K 𝔣 𝔞 * t) / 2 * heckeForm K (a : K)
        ≤ π * ((rayScale K 𝔣 𝔞 * t) / 2 * heckeForm K (a : K)) := by
      have h := mul_le_mul_of_nonneg_right hpi (mul_nonneg hct.le hH0)
      simpa [one_mul] using h
    have hB0 : (0 : ℝ) ≤ π * ((rayScale K 𝔣 𝔞 * t) / 2 * heckeForm K (a : K)) :=
      mul_nonneg Real.pi_pos.le (mul_nonneg hct.le hH0)
    have hbridge : π * rayScale K 𝔣 𝔞 * t * heckeForm K (a : K)
        = 2 * (π * ((rayScale K 𝔣 𝔞 * t) / 2 * heckeForm K (a : K))) := by ring
    linarith [h1, h2, hB0, hbridge]
  exact Summable.of_norm ((hbase'.mul_left (C ^ S.card)).of_nonneg_of_le
    (fun a => by positivity) hbound)

private theorem summable_raySummand_subtype (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    Summable fun x : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) => rayFoldSummand K 𝔣 χ S 𝔞 t (x : K) := by
  have hF0 : rayFoldSummand K 𝔣 χ S 𝔞 t 0 = 0 := by
    rw [rayFoldSummand, uWeight, FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero]
    simp
  have hsum_nz : Summable fun a : nonzeroIdeal K 𝔞 => rayFoldSummand K 𝔣 χ S 𝔞 t (a : K) :=
    summable_raySummand_of_norm_le (χ := χ) h𝔣 ht
  have hind : (↑(𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
        (fun x => rayFoldSummand K 𝔣 χ S 𝔞 t x)
      = ({x : K | x ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ∧ x ≠ 0}).indicator
          (fun x => rayFoldSummand K 𝔣 χ S 𝔞 t x) := by
    funext x
    by_cases hx : x = 0
    · subst hx
      rw [Set.indicator_of_mem (show (0 : K) ∈ (↑(𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Set K) from
          FractionalIdeal.mem_coe.mpr (Submodule.zero_mem _)),
        Set.indicator_of_notMem (by simp), hF0]
    · by_cases hxm : x ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
      · have h1 : x ∈ (↑(𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Set K) := by simpa using hxm
        have h2 : x ∈ {y : K | y ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ∧ y ≠ 0} := by simp [hxm, hx]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : x ∉ (↑(𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Set K) := by simpa using hxm
        have h2 : x ∉ {y : K | y ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ∧ y ≠ 0} := by simp [hxm]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have h1 : Summable ((↑(𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
      (fun x => rayFoldSummand K 𝔣 χ S 𝔞 t x)) := by
    rw [hind]
    exact (summable_subtype_iff_indicator (f := fun x => rayFoldSummand K 𝔣 χ S 𝔞 t x)
      (s := {x : K | x ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ∧ x ≠ 0})).mp hsum_nz
  exact (summable_subtype_iff_indicator (f := fun x => rayFoldSummand K 𝔣 χ S 𝔞 t x)
    (s := (↑(𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Set K))).mpr h1

end RayThetaSummability

theorem raySummand_summable (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    Summable fun x : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) => rayFoldSummand K 𝔣 χ S 𝔞 t (x : K) :=
  summable_raySummand_subtype (χ := χ) h𝔣 ht

/-! ## §4. Finite Fourier expansion and the Gauss summand -/

abbrev diffFI : FractionalIdeal (𝓞 K)⁰ K :=
  ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)

abbrev datumFI (y : K) : FractionalIdeal (𝓞 K)⁰ K :=
  FractionalIdeal.spanSingleton (𝓞 K)⁰ y * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K

theorem diffFI_ne_zero : diffFI K ≠ 0 := by
  rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
  exact differentIdeal_ne_bot

theorem datumFI_le_one (h𝔣 : 𝔣 ≠ ⊥) {y : K} (hy : IsGaussDatum K 𝔣 χ y) :
    datumFI K 𝔣 y ≤ 1 := by
  have h𝔣0 : (𝔣 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣
  have hyd : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_dual h𝔣0]
    intro a ha
    obtain ⟨α, hα, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
    rw [Algebra.traceForm_apply, mul_comm]
    exact hy.2.1 α hα
  have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ y
      ≤ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hyd
  have hd0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hd : diffFI K = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
    coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K)
  calc datumFI K 𝔣 y
      ≤ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)
          * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K :=
        mul_le_mul_left (mul_le_mul_left h1 _) _
    _ = 1 := by
        rw [FractionalIdeal.dual_mul_self ℤ ℚ h𝔣0, hd, mul_inv_cancel₀ hd0]

theorem datumFI_mem_coprime {y : K} (hy : IsGaussDatum K 𝔣 χ y) (h0 : datumFI K 𝔣 y ≠ 0) :
    Units.mk0 (datumFI K 𝔣 y) h0 ∈ coprimeToModulus K 𝔣 := by
  have hne : chiIdeal K 𝔣 χ (datumFI K 𝔣 y) ≠ 0 := hy.2.2
  by_contra hc
  exact hne (chiIdeal_eq_zero_of_not_mem K 𝔣 χ h0 hc)

def gaussSummand (h𝔣 : 𝔣 ≠ ⊥) (y : K) : ℂ :=
  haveI := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
  haveI : Fintype (𝓞 K ⧸ 𝔣) := Fintype.ofFinite _
  ∑ r : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out r) * addChar K ((Quotient.out r : 𝓞 K) * y)

theorem gaussSumAt_eq_prefactor_mul_gaussSummand (h𝔣 : 𝔣 ≠ ⊥) (y : K) :
    gaussSumAt K 𝔣 χ h𝔣 S y
      = signAt K S y * chiIdeal K 𝔣 χ (datumFI K 𝔣 y) * gaussSummand K 𝔣 χ S h𝔣 y := rfl

theorem gaussSummand_congr (h𝔣 : 𝔣 ≠ ⊥) {y z : K}
    (h : ∀ β : 𝓞 K, addChar K ((β : K) * y) = addChar K ((β : K) * z)) :
    gaussSummand K 𝔣 χ S h𝔣 y = gaussSummand K 𝔣 χ S h𝔣 z := by
  unfold gaussSummand
  exact Finset.sum_congr rfl fun r _ => by rw [h]

section RayThetaGauss

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}

private theorem datumFI_isCoprime {y : K} (hy : IsGaussDatum K 𝔣 χ y) :
    ∃ h0 : datumFI K 𝔣 y ≠ 0, Units.mk0 (datumFI K 𝔣 y) h0 ∈ coprimeToModulus K 𝔣 := by
  have hne : chiIdeal K 𝔣 χ (datumFI K 𝔣 y) ≠ 0 := hy.2.2
  by_cases h0 : datumFI K 𝔣 y = 0
  · rw [h0, chiIdeal_zero] at hne
    exact absurd rfl hne
  by_cases hc : Units.mk0 (datumFI K 𝔣 y) h0 ∈ coprimeToModulus K 𝔣
  · exact ⟨h0, hc⟩
  · exact absurd (chiIdeal_eq_zero_of_not_mem K 𝔣 χ h0 hc) hne

private theorem exists_torsor_transport (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) {y y' : K}
    (hy : IsGaussDatum K 𝔣 χ y) (hy' : IsGaussDatum K 𝔣 χ y') :
    ∃ a c : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ 𝔣 ∧ y' * (a : K) = (c : K) * y ∧
      prinFI K c * datumFI K 𝔣 y = datumFI K 𝔣 y' * prinFI K a ∧
      ∃ hc : c ≠ 0, Units.mk0 (prinFI K c) (prinFI_ne_zero K hc) ∈ coprimeToModulus K 𝔣 := by
  have hy0 : y ≠ 0 := hy.1
  have hy'0 : y' ≠ 0 := hy'.1
  obtain ⟨hU0, hUc⟩ := datumFI_isCoprime hy
  obtain ⟨hU'0, hU'c⟩ := datumFI_isCoprime hy'

  obtain ⟨a, haI, ha1⟩ := exists_mem_sub_one_mem_of_coprime h𝔣 (datumFI_le_one K 𝔣 χ h𝔣 hy) hU0 hUc

  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_sub, neg_mem_iff] at ha1
    exact h𝔣' ((Ideal.eq_top_iff_one _).mpr ha1)

  have hay : y⁻¹ * (a : K) ∈ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K := by
    have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ y⁻¹) haI
    have e : FractionalIdeal.spanSingleton (𝓞 K)⁰ y⁻¹ * datumFI K 𝔣 y
        = (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K := by
      rw [datumFI, ← mul_assoc, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hy0,
        FractionalIdeal.spanSingleton_one, one_mul]
    rwa [e] at h
  have hc₀ : y' * (y⁻¹ * (a : K)) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ y') hay
    rw [← mul_assoc] at h
    exact datumFI_le_one K 𝔣 χ h𝔣 hy' h
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).mp hc₀
  have hcK : (c : K) = y' * (y⁻¹ * (a : K)) := hc
  have hrel : y' * (a : K) = (c : K) * y := by
    rw [hcK]; field_simp
  have haK : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha0
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, show ((0 : 𝓞 K) : K) = 0 from map_zero (algebraMap (𝓞 K) K), zero_mul] at hrel
    exact (mul_ne_zero hy'0 haK) hrel

  have hval : prinFI K c * datumFI K 𝔣 y = datumFI K 𝔣 y' * prinFI K a := by
    rw [prinFI, prinFI, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton, datumFI, datumFI]
    have e1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) c) * FractionalIdeal.spanSingleton (𝓞 K)⁰ y
        = FractionalIdeal.spanSingleton (𝓞 K)⁰ y' * FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) a) := by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
      congr 1
      rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, ← hrel, mul_comm]
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) c)
          * (FractionalIdeal.spanSingleton (𝓞 K)⁰ y * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K)
        = (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) c) * FractionalIdeal.spanSingleton (𝓞 K)⁰ y)
          * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K := by ring
      _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ y' * FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) a))
          * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K := by rw [e1]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ y' * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * diffFI K
          * FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) a) := by ring
  refine ⟨a, c, ha0, ha1, hrel, hval, hc0, ?_⟩

  have hAc := prin_mem_coprime_of_sub_one_mem ha0 ha1
  have key : Units.mk0 (prinFI K c) (prinFI_ne_zero K hc0)
      = Units.mk0 (datumFI K 𝔣 y') hU'0 * Units.mk0 (prinFI K a) (prinFI_ne_zero K ha0)
          * (Units.mk0 (datumFI K 𝔣 y) hU0)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact Units.ext (by simp only [Units.val_mul, Units.val_mk0]; exact hval)
  rw [key]
  exact mul_mem (mul_mem hU'c hAc) (inv_mem hUc)

private theorem addChar_add (x z : K) : addChar K (x + z) = addChar K x * addChar K z := by
  unfold addChar
  rw [map_add, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem addChar_eq_one_of_trace {x : K} (h : (Algebra.trace ℚ K x : ℚ) ∈ (algebraMap ℤ ℚ).range) : addChar K x = 1 := by
  obtain ⟨n, hn⟩ := h
  unfold addChar
  rw [← hn, eq_intCast, Rat.cast_intCast,
    show (2 * π * Complex.I * (n : ℂ) : ℂ) = n * (2 * π * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private theorem addChar_mul_datum_eq {y' : K} (hy' : IsGaussDatum K 𝔣 χ y') {a : 𝓞 K} (ha1 : a - 1 ∈ 𝔣) (β : 𝓞 K) :
    addChar K ((β : K) * y') = addChar K ((β : K) * (y' * (a : K))) := by
  have hmem : β * (1 - a) ∈ 𝔣 := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [← neg_sub]
    exact neg_mem ha1
  have h1 := addChar_eq_one_of_trace (hy'.2.1 _ hmem)
  have e : (β : K) * y' = (β : K) * (y' * (a : K)) + ((β * (1 - a) : 𝓞 K) : K) * y' := by
    push_cast
    ring
  rw [e, addChar_add, h1, mul_one]

private theorem isUnit_mk_of_coprime (h𝔣 : 𝔣 ≠ ⊥) {c : 𝓞 K} (hc : c ≠ 0)
    (hcc : Units.mk0 (prinFI K c) (prinFI_ne_zero K hc) ∈ coprimeToModulus K 𝔣) : IsUnit (Ideal.Quotient.mk 𝔣 c) := by
  obtain ⟨d, hd⟩ := exists_mul_sub_one_mem_of_counts_zero K h𝔣 hc
    (fun v hv => by
      have := (mem_coprimeToModulus_iff K).mp hcc v hv
      rwa [Units.val_mk0] at this)
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔣 d) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔣), Ideal.Quotient.eq]
  exact hd

private theorem gaussSummand_eq_chiFin_mul (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) (S : Finset {w : InfinitePlace K // IsReal w})
    (hS : IsParity K 𝔣 χ S) {y : K} (hy : ∀ g : 𝓞 K, g ∈ 𝔣 → addChar K ((g : K) * y) = 1) {c : 𝓞 K} (hc : c ≠ 0)
    (hcc : Units.mk0 (prinFI K c) (prinFI_ne_zero K hc) ∈ coprimeToModulus K 𝔣) :
    gaussSummand K 𝔣 χ S h𝔣 y = chiFin K 𝔣 χ S c * gaussSummand K 𝔣 χ S h𝔣 ((c : K) * y) := by
  obtain ⟨u, hu⟩ := isUnit_mk_of_coprime h𝔣 hc hcc
  letI := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
  letI : Fintype (𝓞 K ⧸ 𝔣) := Fintype.ofFinite _
  unfold gaussSummand
  rw [Finset.mul_sum]

  refine (Fintype.sum_equiv (Units.mulRight u) _ _ fun s => ?_).symm
  rw [Units.mulRight_apply]

  have hg : Quotient.out (s * (u : 𝓞 K ⧸ 𝔣)) - Quotient.out s * c ∈ 𝔣 := by
    rw [← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, hu]
  rw [chiFin_congr_of_sub_mem hS h𝔣' hg, chiFin_mul]

  have h1 := hy _ hg
  have e : ((Quotient.out (s * (u : 𝓞 K ⧸ 𝔣)) : 𝓞 K) : K) * y
      = ((Quotient.out s : 𝓞 K) : K) * ((c : K) * y)
        + (((Quotient.out (s * (u : 𝓞 K ⧸ 𝔣)) - Quotient.out s * c : 𝓞 K)) : K) * y := by
    push_cast
    ring
  rw [e, addChar_add, h1, mul_one]
  ring

private theorem prefactor_transport (S : Finset {w : InfinitePlace K // IsReal w}) (hS : IsParity K 𝔣 χ S) {y y' : K}
    (hy : IsGaussDatum K 𝔣 χ y) (hy' : IsGaussDatum K 𝔣 χ y') {a c : 𝓞 K} (ha0 : a ≠ 0) (ha1 : a - 1 ∈ 𝔣)
    (hrel : y' * (a : K) = (c : K) * y) (hval : prinFI K c * datumFI K 𝔣 y = datumFI K 𝔣 y' * prinFI K a)
    (hc : c ≠ 0) (hcc : Units.mk0 (prinFI K c) (prinFI_ne_zero K hc) ∈ coprimeToModulus K 𝔣) :
    signAt K S y' * chiIdeal K 𝔣 χ (datumFI K 𝔣 y')
      = chiFin K 𝔣 χ S c * (signAt K S y * chiIdeal K 𝔣 χ (datumFI K 𝔣 y)) := by
  obtain ⟨hU0, hUc⟩ := datumFI_isCoprime hy
  obtain ⟨hU'0, hU'c⟩ := datumFI_isCoprime hy'
  have hAc := prin_mem_coprime_of_sub_one_mem ha0 ha1

  have E1 : chiIdeal K 𝔣 χ (datumFI K 𝔣 y') * chiIdeal K 𝔣 χ (prinFI K a)
      = chiIdeal K 𝔣 χ (prinFI K c) * chiIdeal K 𝔣 χ (datumFI K 𝔣 y) := by
    rw [← chiIdeal_mul_of_mem K 𝔣 χ hU'0 (prinFI_ne_zero K ha0) hU'c hAc,
      ← chiIdeal_mul_of_mem K 𝔣 χ (prinFI_ne_zero K hc) hU0 hcc hUc, hval]

  have E2 : chiIdeal K 𝔣 χ (prinFI K a) = signAt K S (a : K) := hS a ha0 ha1

  have E3 : signAt K S y' * signAt K S (a : K) = signAt K S (c : K) * signAt K S y := by
    rw [← signAt_mul, ← signAt_mul, hrel]

  have E4 := signAt_mul_self K S (RingOfIntegers.coe_ne_zero_iff.mpr ha0 : (a : K) ≠ 0)
  unfold chiFin
  change _ = chiIdeal K 𝔣 χ (prinFI K c) * signAt K S (c : K) * _
  linear_combination (-(signAt K S y' * chiIdeal K 𝔣 χ (datumFI K 𝔣 y'))) * E4
    + (signAt K S (c : K) * signAt K S y) * E1
    - (signAt K S (c : K) * signAt K S y * chiIdeal K 𝔣 χ (datumFI K 𝔣 y')) * E2
    + (chiIdeal K 𝔣 χ (datumFI K 𝔣 y') * signAt K S (a : K)) * E3

private theorem gaussSummand_top {h𝔣 : (⊤ : Ideal (𝓞 K)) ≠ ⊥} (χT : NarrowRayClassGroup K ⊤ →* ℂ)
    (S : Finset {w : InfinitePlace K // IsReal w}) {y y' : K}
    (hy : IsGaussDatum K ⊤ χT y) (hy' : IsGaussDatum K ⊤ χT y') : gaussSummand K ⊤ χT S h𝔣 y = gaussSummand K ⊤ χT S h𝔣 y' := by
  refine gaussSummand_congr K ⊤ χT S h𝔣 fun β => ?_
  rw [addChar_eq_one_of_trace (hy.2.1 β Submodule.mem_top), addChar_eq_one_of_trace (hy'.2.1 β Submodule.mem_top)]

private theorem mem_coprime_top (U : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : U ∈ coprimeToModulus K (⊤ : Ideal (𝓞 K)) := by
  rw [coprimeToModulus_top]; exact Subgroup.mem_top U

private theorem prefactor_top (χT : NarrowRayClassGroup K ⊤ →* ℂ) (S : Finset {w : InfinitePlace K // IsReal w})
    (hS : IsParity K ⊤ χT S) {y : K} (hy : y ≠ 0) :
    signAt K S y * chiIdeal K ⊤ χT (datumFI K ⊤ y) = chiIdeal K ⊤ χT (diffFI K) := by
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hy
    rw [← hnd, map_zero, zero_div]
  have hnK : (n : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hn0
  change (n : K) / (d : K) = y at hnd

  have htop : ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = 1 := FractionalIdeal.coeIdeal_top _
  have hD : datumFI K ⊤ y = FractionalIdeal.spanSingleton (𝓞 K)⁰ y * diffFI K := by
    rw [datumFI, htop, mul_one]
  have hDd : datumFI K ⊤ y * prinFI K d = prinFI K n * diffFI K := by
    rw [hD, prinFI, prinFI, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      mul_right_comm, FractionalIdeal.spanSingleton_mul_spanSingleton]
    congr 2
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, ← hnd, div_mul_cancel₀ _ hdK]
  have hy0' : FractionalIdeal.spanSingleton (𝓞 K)⁰ y ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy
  have hD0 : datumFI K ⊤ y ≠ 0 := by rw [hD]; exact mul_ne_zero hy0' (diffFI_ne_zero K)

  have E1 : chiIdeal K ⊤ χT (datumFI K ⊤ y) * chiIdeal K ⊤ χT (prinFI K d)
      = chiIdeal K ⊤ χT (prinFI K n) * chiIdeal K ⊤ χT (diffFI K) := by
    rw [← chiIdeal_mul_of_mem K ⊤ χT hD0 (prinFI_ne_zero K hd0) (mem_coprime_top _) (mem_coprime_top _),
      ← chiIdeal_mul_of_mem K ⊤ χT (prinFI_ne_zero K hn0) (diffFI_ne_zero K) (mem_coprime_top _) (mem_coprime_top _), hDd]
  have E2 : chiIdeal K ⊤ χT (prinFI K n) = signAt K S (n : K) := hS n hn0 Submodule.mem_top
  have E3 : chiIdeal K ⊤ χT (prinFI K d) = signAt K S (d : K) := hS d hd0 Submodule.mem_top
  have E4 : signAt K S y * signAt K S (d : K) = signAt K S (n : K) := by
    rw [← signAt_mul, ← hnd, div_mul_cancel₀ _ hdK]
  have E5 := signAt_mul_self K S hnK
  have E6 := signAt_mul_self K S hdK
  linear_combination (-(signAt K S y * chiIdeal K ⊤ χT (datumFI K ⊤ y))) * E6
    + (-(signAt K S y * signAt K S (d : K) * chiIdeal K ⊤ χT (datumFI K ⊤ y))) * E3
    + (signAt K S y * signAt K S (d : K)) * E1
    + (chiIdeal K ⊤ χT (prinFI K n) * chiIdeal K ⊤ χT (diffFI K)) * E4
    + (signAt K S (n : K) * chiIdeal K ⊤ χT (diffFI K)) * E2
    + (chiIdeal K ⊤ χT (diffFI K)) * E5

variable (K 𝔣)

end RayThetaGauss

theorem gaussSumAt_indep (hS : IsParity K 𝔣 χ S) (h𝔣 : 𝔣 ≠ ⊥) {y y' : K}
    (hy : IsGaussDatum K 𝔣 χ y) (hy' : IsGaussDatum K 𝔣 χ y') :
    gaussSumAt K 𝔣 χ h𝔣 S y = gaussSumAt K 𝔣 χ h𝔣 S y' := by
  rw [gaussSumAt_eq_prefactor_mul_gaussSummand K 𝔣 χ S h𝔣 y, gaussSumAt_eq_prefactor_mul_gaussSummand K 𝔣 χ S h𝔣 y']
  by_cases h𝔣' : 𝔣 = ⊤
  · subst h𝔣'
    rw [prefactor_top χ S hS hy.1, prefactor_top χ S hS hy'.1, gaussSummand_top χ S hy hy']
  · obtain ⟨a, c, ha0, ha1, hrel, hval, hc0, hcc⟩ := exists_torsor_transport h𝔣 h𝔣' hy hy'
    have hG : gaussSummand K 𝔣 χ S h𝔣 y = chiFin K 𝔣 χ S c * gaussSummand K 𝔣 χ S h𝔣 y' := by
      rw [gaussSummand_eq_chiFin_mul h𝔣 h𝔣' S hS (fun g hg => addChar_eq_one_of_trace (hy.2.1 g hg))
        hc0 hcc, ← hrel]
      congr 1
      exact (gaussSummand_congr K 𝔣 χ S h𝔣 (addChar_mul_datum_eq hy' ha1)).symm
    rw [hG, prefactor_transport S hS hy hy' ha0 ha1 hrel hval hc0 hcc]
    ring

/-! ## §5. The coset partition -/

/-! ### The coset partition

The χ-weighted lattice sum is a sum over the finite quotient `𝓞 K ⧸ 𝔣` of translates of the
coset `x₀ + 𝔣𝔞`, with the index given by `cosetIndexEquiv`. -/

end NumberField.RayClassLSeries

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

def IsCoprimeGenerator (x₀ : K) : Prop :=
  x₀ ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ∧
    chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0

theorem IsCoprimeGenerator.exists_scaled_unit (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    ∃ (g : K) (a : 𝓞 K), g ∈ ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
      ∧ (a : K) = x₀ * g ∧ a - 1 ∈ 𝔣 := by
  obtain ⟨hmem, hne⟩ := hx₀
  by_cases h0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 0
  · rw [h0, chiIdeal_zero] at hne
    exact absurd rfl hne
  by_cases hc : Units.mk0 _ h0 ∈ coprimeToModulus K 𝔣
  swap
  · exact absurd (chiIdeal_eq_zero_of_not_mem K 𝔣 χ h0 hc) hne
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
        ≤ (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
          mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem) _
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨a, haI, ha1⟩ := exists_mem_sub_one_mem_of_coprime h𝔣 hle h0 hc
  obtain ⟨g, hg, hag⟩ := FractionalIdeal.mem_singleton_mul.mp haI
  exact ⟨g, a, hg, hag, ha1⟩

section RayThetaWeight

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

private theorem spanFI_coprime {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    ∃ h0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0,
      Units.mk0 _ h0 ∈ coprimeToModulus K 𝔣 := by
  obtain ⟨-, hne⟩ := hx₀
  by_cases h0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 0
  · rw [h0, chiIdeal_zero] at hne
    exact absurd rfl hne
  by_cases hc : Units.mk0 _ h0 ∈ coprimeToModulus K 𝔣
  · exact ⟨h0, hc⟩
  · exact absurd (chiIdeal_eq_zero_of_not_mem K 𝔣 χ h0 hc) hne

private theorem chiIdeal_mul_coprime_right {X C : FractionalIdeal (𝓞 K)⁰ K} (hX : X ≠ 0)
    (hC : C ≠ 0) (hCc : Units.mk0 C hC ∈ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ (X * C) = chiIdeal K 𝔣 χ X * chiIdeal K 𝔣 χ C := by
  by_cases hXc : Units.mk0 X hX ∈ coprimeToModulus K 𝔣
  · exact chiIdeal_mul_of_mem K 𝔣 χ hX hC hXc hCc
  · have hXC : X * C ≠ 0 := mul_ne_zero hX hC
    have hXCc : Units.mk0 (X * C) hXC ∉ coprimeToModulus K 𝔣 := by
      intro hmem
      apply hXc
      have hmk : Units.mk0 (X * C) hXC = Units.mk0 X hX * Units.mk0 C hC := Units.ext rfl
      rw [hmk] at hmem
      exact (mul_mem_cancel_right hCc).mp hmem
    rw [chiIdeal_eq_zero_of_not_mem K 𝔣 χ hXC hXCc,
      chiIdeal_eq_zero_of_not_mem K 𝔣 χ hX hXc, zero_mul]

private theorem chiIdeal_eq_zero_of_le_coe (h𝔣' : 𝔣 ≠ ⊤) {J : FractionalIdeal (𝓞 K)⁰ K}
    (hJ0 : J ≠ 0) (hle : J ≤ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    chiIdeal K 𝔣 χ J = 0 := by
  by_cases hc : Units.mk0 J hJ0 ∈ coprimeToModulus K 𝔣
  swap
  · exact chiIdeal_eq_zero_of_not_mem K 𝔣 χ hJ0 hc
  exfalso
  have h𝔣0 : 𝔣 ≠ ⊥ := by
    rintro rfl
    apply hJ0
    rw [le_antisymm_iff]
    constructor
    · simpa using hle
    · exact FractionalIdeal.zero_le _
  have hle1 : J ≤ 1 := le_trans hle (by
    rw [← FractionalIdeal.coeIdeal_top]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr le_top)
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hJ₀0 : J₀ ≠ ⊥ := by
    rintro rfl
    exact hJ0 (by rw [← hJ₀, FractionalIdeal.coeIdeal_bot])
  have hJ₀le : J₀ ≤ 𝔣 := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, hJ₀]
    exact hle
  obtain ⟨mx, hmx, hlemx⟩ := Ideal.exists_le_maximal 𝔣 h𝔣'
  have hmbot : mx ≠ ⊥ := fun h => h𝔣0 (le_bot_iff.mp (h ▸ hlemx))
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨mx, hmx.isPrime, hmbot⟩
  have hvdvd : v.asIdeal ∣ 𝔣 := Ideal.dvd_iff_le.mpr hlemx
  have hvJ : v.asIdeal ∣ J₀ := Ideal.dvd_iff_le.mpr (le_trans hJ₀le hlemx)
  have hcnt := (mem_coprimeToModulus_iff K).mp hc v hvdvd
  rw [Units.val_mk0, ← hJ₀, FractionalIdeal.count_coe K v (show J₀ ≠ 0 from hJ₀0)] at hcnt
  have hz : (Associates.mk v.asIdeal).count (Associates.mk J₀).factors = 0 := by
    exact_mod_cast hcnt
  exact ((Associates.count_ne_zero_iff_dvd (show J₀ ≠ 0 from hJ₀0) v.irreducible).mpr hvJ) hz

theorem coset_inj (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀)
    (α β : 𝓞 K) :
    (x₀ * (α : K) - x₀ * (β : K)
        ∈ ((𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K)))
      ↔ α - β ∈ 𝔣 := by
  obtain ⟨g, a, hg, hag, ha1⟩ :=
    IsCoprimeGenerator.exists_scaled_unit K 𝔣 χ 𝔞 h𝔣 hx₀
  constructor
  · intro hm
    have hK : ((α - β : 𝓞 K) : K) * (a : K)
        ∈ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 := FractionalIdeal.mul_mem_mul hm hg
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h1
      have heq : ((α - β : 𝓞 K) : K) * (a : K) = (x₀ * (α : K) - x₀ * (β : K)) * g := by
        rw [hag]; push_cast; ring
      rwa [heq]
    rw [FractionalIdeal.mem_coeIdeal] at hK
    obtain ⟨c, hc𝔣, hcK⟩ := hK
    have hca : c = (α - β) * a := by
      apply IsFractionRing.injective (𝓞 K) K
      rw [hcK, map_mul]
    have hstep : α - β = (α - β) * a - (α - β) * (a - 1) := by ring
    rw [hstep]
    exact sub_mem (hca ▸ hc𝔣) (Ideal.mul_mem_left _ _ ha1)
  · intro hd
    have hdK : (α : K) - (β : K) ∈ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mem_coeIdeal]
      exact ⟨α - β, hd, by push_cast; ring⟩
    have h := FractionalIdeal.mul_mem_mul hdK hx₀.1
    have hshape : x₀ * (α : K) - x₀ * (β : K) = ((α : K) - (β : K)) * x₀ := by ring
    rwa [hshape]

theorem uWeight_add_of_mem_eq_chiFin_mul (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) (hP : IsParity K 𝔣 χ S)
    {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) (α : 𝓞 K) {m : K}
    (hm : m ∈ ((𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K))) :
    uWeight K 𝔣 χ S 𝔞 (x₀ * (α : K) + m) = chiFin K 𝔣 χ S α * uWeight K 𝔣 χ S 𝔞 x₀ := by
  obtain ⟨g, a, hg, hag, ha1⟩ := IsCoprimeGenerator.exists_scaled_unit K 𝔣 χ 𝔞 h𝔣 hx₀
  obtain ⟨hI₀0, hI₀c⟩ := spanFI_coprime hx₀
  have hx₀mem := hx₀.1
  have hx₀ne : x₀ ≠ 0 := by
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero, zero_mul] at hI₀0
    exact hI₀0 rfl
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply h𝔣'
    rw [Ideal.eq_top_iff_one]
    have h := 𝔣.neg_mem ha1
    rwa [neg_sub, sub_zero] at h
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hag
    exact ha0 (by exact_mod_cast hag)
  have hbridge : ∀ β : 𝓞 K, ((Ideal.span {β} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ (β : K) := fun β => by
    rw [FractionalIdeal.coeIdeal_span_singleton]

  have hmgmem : m * g ∈ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := FractionalIdeal.mul_mem_mul hm hg
    rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h
  rw [FractionalIdeal.mem_coeIdeal] at hmgmem
  obtain ⟨μ, hμ𝔣, hμK'⟩ := hmgmem
  have hμK : (μ : K) = m * g := hμK'
  have hagK : (a : K) = x₀ * g := hag

  by_cases hα0 : α = 0
  · subst hα0
    have harg : x₀ * ((0 : 𝓞 K) : K) + m = m := by push_cast; ring
    rw [uWeight, harg, chiFin, show ((Ideal.span {(0 : 𝓞 K)} : Ideal (𝓞 K))
        : FractionalIdeal (𝓞 K)⁰ K) = 0 by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]
      exact FractionalIdeal.coeIdeal_bot, chiIdeal_zero, zero_mul, zero_mul]
    by_cases hm0 : m = 0
    · rw [hm0, FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero, zero_mul]
    · have hJ0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ m
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hm0) (Units.ne_zero 𝔞⁻¹)
      have hJle : FractionalIdeal.spanSingleton (𝓞 K)⁰ m
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
            ≤ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ m
            ≤ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :=
          FractionalIdeal.spanSingleton_le_iff_mem.mpr hm
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ m
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
            ≤ (((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K))
                * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
              mul_le_mul_left h1 _
          _ = ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
              rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [chiIdeal_eq_zero_of_le_coe h𝔣' hJ0 hJle, zero_mul]

  set X : K := x₀ * (α : K) + m with hXdef
  by_cases hX0 : X = 0
  · have hαin : α ∈ 𝔣 := by
      have hmem𝔣𝔞 : x₀ * (α : K) - x₀ * ((0 : 𝓞 K) : K)
          ∈ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
        have hxm : x₀ * (α : K) = -m := by
          have h := hX0
          rw [hXdef] at h
          linear_combination h
        rw [show x₀ * (α : K) - x₀ * ((0 : 𝓞 K) : K) = x₀ * (α : K) by push_cast; ring, hxm]
        rw [← FractionalIdeal.mem_coe] at hm ⊢
        exact neg_mem hm
      have h := (coset_inj h𝔣 hx₀ α 0).mp hmem𝔣𝔞
      simpa using h
    have hspanle : (Ideal.span {α} : Ideal (𝓞 K)) ≤ 𝔣 := by
      rw [Ideal.span_le]
      simpa using hαin
    rw [uWeight, hX0, FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero,
      zero_mul, chiFin]
    rcases eq_or_ne ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) 0 with hz | hz
    · rw [hz, chiIdeal_zero, zero_mul, zero_mul]
    · rw [chiIdeal_eq_zero_of_le_coe h𝔣' hz
        ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hspanle), zero_mul, zero_mul]

  have hXspan0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ X ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hX0
  have hA₀K : ((a * α + μ : 𝓞 K) : K) = X * g := by
    push_cast [hμK, hagK, hXdef]
    ring
  have hA₀Kne : ((a * α + μ : 𝓞 K) : K) ≠ 0 := by
    rw [hA₀K]; exact mul_ne_zero hX0 hg0
  have hαKne : (α : K) ≠ 0 := by exact_mod_cast hα0

  have haspan0 : ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [hbridge]
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr (by exact_mod_cast ha0)
  have haspanc : Units.mk0 _ haspan0 ∈ coprimeToModulus K 𝔣 := by
    have hmk : Units.mk0 _ haspan0 = principalUnit K a ha0 := by
      apply Units.ext
      rw [Units.val_mk0, principalUnit_val]
    rw [hmk]
    exact principalUnit_mem_coprimeToModulus K ha0 ha1
  have hχa : chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    chiIdeal_ne_zero_of_mem K 𝔣 χ haspan0 haspanc

  have hJ0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ X
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    mul_ne_zero hXspan0 (Units.ne_zero 𝔞⁻¹)
  have hA₀span0 : ((Ideal.span {a * α + μ} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [hbridge]
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr hA₀Kne
  have heq1 : ((Ideal.span {a * α + μ} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      * (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      = (FractionalIdeal.spanSingleton (𝓞 K)⁰ X
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hbridge, hbridge, hA₀K, hagK, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← FractionalIdeal.spanSingleton_mul_spanSingleton]
    ring
  have hM1 : chiIdeal K 𝔣 χ ((Ideal.span {a * α + μ} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ X
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← chiIdeal_mul_coprime_right hA₀span0 hI₀0 hI₀c,
      ← chiIdeal_mul_coprime_right hJ0 haspan0 haspanc, heq1]
  have hαspan0 : ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [hbridge]
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr hαKne
  have hM2 : chiIdeal K 𝔣 χ ((Ideal.span {a * α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      = chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        * chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [show (Ideal.span {a * α} : Ideal (𝓞 K)) = Ideal.span {α} * Ideal.span {a} by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm],
      FractionalIdeal.coeIdeal_mul, chiIdeal_mul_coprime_right hαspan0 haspan0 haspanc]

  have hIII : chiIdeal K 𝔣 χ ((Ideal.span {a * α + μ} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        * signAt K S ((a * α + μ : 𝓞 K) : K)
      = chiIdeal K 𝔣 χ ((Ideal.span {a * α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        * signAt K S ((a * α : 𝓞 K) : K) :=
    chiFin_congr_of_sub_mem hP h𝔣' (show (a * α + μ : 𝓞 K) - a * α ∈ 𝔣 by simpa using hμ𝔣)

  have hsgnA : signAt K S ((a * α + μ : 𝓞 K) : K) = signAt K S X * signAt K S g := by
    rw [hA₀K, signAt_mul]
  have hsgna : signAt K S (a : K) = signAt K S x₀ * signAt K S g := by
    rw [hagK, signAt_mul]
  have hsgnaα : signAt K S ((a * α : 𝓞 K) : K) = signAt K S (a : K) * signAt K S (α : K) := by
    rw [show ((a * α : 𝓞 K) : K) = (a : K) * (α : K) by push_cast; ring, signAt_mul]
  have hsX2 : signAt K S X * signAt K S X = 1 := signAt_mul_self K S hX0
  have hsg2 : signAt K S g * signAt K S g = 1 := signAt_mul_self K S hg0
  have hsA2 : signAt K S ((a * α + μ : 𝓞 K) : K) * signAt K S ((a * α + μ : 𝓞 K) : K) = 1 :=
    signAt_mul_self K S hA₀Kne
  have hsAne : signAt K S ((a * α + μ : 𝓞 K) : K) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsA2
    exact one_ne_zero hsA2.symm

  have hkey : uWeight K 𝔣 χ S 𝔞 X
        * (chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          * signAt K S ((a * α + μ : 𝓞 K) : K))
      = (chiFin K 𝔣 χ S α * uWeight K 𝔣 χ S 𝔞 x₀)
        * (chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          * signAt K S ((a * α + μ : 𝓞 K) : K)) := by
    have hchiFinα : chiFin K 𝔣 χ S α
        = chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          * signAt K S (α : K) := rfl
    rw [uWeight, uWeight, hchiFinα]
    calc (chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ X
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) * signAt K S X)
          * (chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * signAt K S ((a * α + μ : 𝓞 K) : K))
        = (chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ X
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
            * chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
            * (signAt K S X * signAt K S ((a * α + μ : 𝓞 K) : K)) := by ring
      _ = (chiIdeal K 𝔣 χ ((Ideal.span {a * α + μ} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)))
            * (signAt K S X * signAt K S ((a * α + μ : 𝓞 K) : K)) := by rw [hM1]
      _ = (chiIdeal K 𝔣 χ ((Ideal.span {a * α + μ} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * signAt K S ((a * α + μ : 𝓞 K) : K))
            * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
            * signAt K S X := by ring
      _ = (chiIdeal K 𝔣 χ ((Ideal.span {a * α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * signAt K S ((a * α : 𝓞 K) : K))
            * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
            * signAt K S X := by rw [hIII]
      _ = (chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
            * (signAt K S (a : K) * signAt K S (α : K))
            * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
            * signAt K S X := by rw [hM2, hsgnaα]
      _ = (chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
            * ((signAt K S x₀ * signAt K S g) * signAt K S (α : K))
            * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
            * signAt K S X := by rw [hsgna]
      _ = (chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
            * signAt K S (α : K)
            * (chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
              * signAt K S x₀))
            * (chiIdeal K 𝔣 χ ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
              * (signAt K S X * signAt K S g)) := by ring
      _ = _ := by rw [← hsgnA]
  exact mul_right_cancel₀ (mul_ne_zero hχa hsAne) hkey

end RayThetaWeight

theorem uWeight_add_mem (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) (hP : IsParity K 𝔣 χ S)
    {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) (α : 𝓞 K) {m : K}
    (hm : m ∈ ((𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K))) :
    uWeight K 𝔣 χ S 𝔞 (x₀ * (α : K) + m) = uWeight K 𝔣 χ S 𝔞 (x₀ * (α : K)) := by
  have h0 : uWeight K 𝔣 χ S 𝔞 (x₀ * (α : K)) = chiFin K 𝔣 χ S α * uWeight K 𝔣 χ S 𝔞 x₀ := by
    simpa using uWeight_add_of_mem_eq_chiFin_mul (𝔞 := 𝔞) h𝔣 h𝔣' hP hx₀ α (m := (0 : K)) (FractionalIdeal.mem_coe.mpr (Submodule.zero_mem _))
  rw [uWeight_add_of_mem_eq_chiFin_mul (𝔞 := 𝔞) h𝔣 h𝔣' hP hx₀ α hm, h0]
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

end RayThetaSummability

def rayMellinWeight (s : ℂ) (p : ℝ × logSpace K) : ℂ :=
  ((p.1 : ℝ) : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) *
    ∏ v ∈ S, ((Real.sqrt (placeParam K p v.1) : ℝ) : ℂ)

def gaussSummand (h𝔣 : 𝔣 ≠ ⊥) (y : K) : ℂ :=
  haveI := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
  haveI : Fintype (𝓞 K ⧸ 𝔣) := Fintype.ofFinite _
  ∑ r : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out r) * addChar K ((Quotient.out r : 𝓞 K) * y)

section RayThetaGauss

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}

private theorem isUnit_mk_of_coprime (h𝔣 : 𝔣 ≠ ⊥) {c : 𝓞 K} (hc : c ≠ 0)
    (hcc : Units.mk0 (prinFI K c) (prinFI_ne_zero K hc) ∈ coprimeToModulus K 𝔣) : IsUnit (Ideal.Quotient.mk 𝔣 c) := by
  obtain ⟨d, hd⟩ := exists_mul_sub_one_mem_of_counts_zero K h𝔣 hc
    (fun v hv => by
      have := (mem_coprimeToModulus_iff K).mp hcc v hv
      rwa [Units.val_mk0] at this)
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔣 d) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔣), Ideal.Quotient.eq]
  exact hd

variable (K 𝔣)

end RayThetaGauss

section RayThetaOrthogonality

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}

private theorem ne_bot_of_fintype_quotient [Fintype (𝓞 K ⧸ 𝔣)] : 𝔣 ≠ ⊥ := by
  intro h
  subst h
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (𝓞 K))) := by
    intro x y hxy
    have := Ideal.Quotient.eq.mp hxy
    rwa [Ideal.mem_bot, sub_eq_zero] at this
  haveI : Finite (𝓞 K) := Finite.of_injective _ hinj
  exact not_finite (𝓞 K)

private theorem isUnit_mk_of_chiFin_ne_zero (h𝔣 : 𝔣 ≠ ⊥) {α : 𝓞 K}
    (h : chiFin K 𝔣 χ S α ≠ 0) : IsUnit (Ideal.Quotient.mk 𝔣 α) := by
  have hα : α ≠ 0 := by
    rintro rfl
    exact h (chiFin_zero K 𝔣 χ S)
  by_cases hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣
  · exact isUnit_mk_of_coprime h𝔣 hα hαc
  · exact absurd (chiFin_eq_zero_of_not_mem K 𝔣 χ S hα hαc) h

end RayThetaOrthogonality

theorem sum_chiFin_eq_zero [Fintype (𝓞 K ⧸ 𝔣)] (hS : IsParity K 𝔣 χ S) (h𝔣' : 𝔣 ≠ ⊤)
    (hne : ∃ α : 𝓞 K, chiFin K 𝔣 χ S α ≠ 0 ∧ chiFin K 𝔣 χ S α ≠ 1) :
    ∑ a : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out a) = 0 := by
  have h𝔣 : 𝔣 ≠ ⊥ := ne_bot_of_fintype_quotient
  obtain ⟨c, hc0, hc1⟩ := hne
  obtain ⟨u, hu⟩ := isUnit_mk_of_chiFin_ne_zero h𝔣 hc0
  have hkey : ∀ a : 𝓞 K ⧸ 𝔣,
      chiFin K 𝔣 χ S (Quotient.out ((u : 𝓞 K ⧸ 𝔣) * a))
        = chiFin K 𝔣 χ S c * chiFin K 𝔣 χ S (Quotient.out a) := by
    intro a
    rw [← chiFin_mul K 𝔣 χ S]
    refine chiFin_congr_of_sub_mem hS h𝔣' ?_
    rw [← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, hu]
  have hsum : ∑ a : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S c * chiFin K 𝔣 χ S (Quotient.out a)
      = ∑ a : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out a) :=
    Fintype.sum_equiv u.mulLeft _ _ fun a => by
      show _ = chiFin K 𝔣 χ S (Quotient.out ((u : 𝓞 K ⧸ 𝔣) * a))
      exact (hkey a).symm
  rw [← Finset.mul_sum] at hsum
  have h0 : (chiFin K 𝔣 χ S c - 1) * ∑ a : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out a) = 0 := by
    rw [sub_mul, one_mul, hsum, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h) hc1
  · exact h

theorem indicator_coset [Fintype (𝓞 K ⧸ 𝔣)] (a : 𝓞 K ⧸ 𝔣) :
    (if a = 0 then (1 : ℂ) else 0)
      = ((Fintype.card (𝓞 K ⧸ 𝔣) : ℂ))⁻¹ *
        ∑ ψ : AddChar (𝓞 K ⧸ 𝔣) ℂ, ψ a := by
  classical
  rw [AddChar.sum_apply_eq_ite]
  split_ifs with h
  · rw [mul_comm]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  · rw [mul_zero]

/-! ## §5. The coset partition -/

/-! ### The coset partition

The χ-weighted lattice sum is a sum over the finite quotient `𝓞 K ⧸ 𝔣` of translates of the
coset `x₀ + 𝔣𝔞`, with the index given by `cosetIndexEquiv`. -/

section CosetPartition

variable {α : Type} [AddCommGroup α] (H : AddSubgroup α)

theorem tsum_partition_quotient {f : α → ℂ} (hf : Summable f) :
    ∑' v : α, f v = ∑' c : α ⧸ H, ∑' v : (QuotientAddGroup.mk ⁻¹' {c} : Set α), f v := by
  rw [← (Equiv.sigmaFiberEquiv
    (QuotientAddGroup.mk (s := H) : α → α ⧸ H)).tsum_eq f]
  exact ((Equiv.sigmaFiberEquiv _).summable_iff.mpr hf).tsum_sigma

def fiberShiftEquiv (c : α ⧸ H) (r : α) (hr : (QuotientAddGroup.mk r : α ⧸ H) = c) :
    (H : Type _) ≃ (QuotientAddGroup.mk ⁻¹' {c} : Set α) where
  toFun u := ⟨(u : α) + r, by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [show (QuotientAddGroup.mk ((u : α) + r) : α ⧸ H)
        = QuotientAddGroup.mk r from QuotientAddGroup.eq.mpr (by
      have h : -((u : α) + r) + r = -(u : α) := by abel
      rw [h]; exact H.neg_mem u.2), hr]⟩
  invFun v := ⟨(v : α) - r, by
    have hv : (QuotientAddGroup.mk (v : α) : α ⧸ H) = c := v.2
    have hm := QuotientAddGroup.eq.mp (hr.trans hv.symm)
    have h : -r + (v : α) = (v : α) - r := by abel
    rwa [h] at hm⟩
  left_inv u := by ext; simp
  right_inv v := by ext; simp

theorem tsum_fiber_eq_tsum_translate {f : α → ℂ} (c : α ⧸ H) (r : α)
    (hr : (QuotientAddGroup.mk r : α ⧸ H) = c) :
    ∑' v : (QuotientAddGroup.mk ⁻¹' {c} : Set α), f v = ∑' u : H, f ((u : α) + r) :=
  ((fiberShiftEquiv H c r hr).tsum_eq fun v => f (v : α)).symm

end CosetPartition

theorem coset_cover (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) {x : K}
    (hx : x ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) :
    ∃ α : 𝓞 K, x - x₀ * (α : K)
      ∈ ((𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) := by
  obtain ⟨g, a, hg, hag, ha1⟩ := IsCoprimeGenerator.exists_scaled_unit K 𝔣 χ 𝔞 h𝔣 hx₀
  have hgx : g * x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := FractionalIdeal.mul_mem_mul hg hx
    rwa [← Units.val_mul, inv_mul_cancel, Units.val_one] at h
  rw [FractionalIdeal.mem_one_iff] at hgx
  obtain ⟨α, hα⟩ := hgx
  refine ⟨α, ?_⟩
  have hxa : x - x₀ * (α : K) = x * (1 - (a : K)) := by
    have hαK : (α : K) = g * x := hα
    rw [hαK, hag]; ring
  rw [hxa]
  have h1a : (1 : 𝓞 K) - a ∈ 𝔣 := by
    have h := 𝔣.neg_mem ha1
    rwa [neg_sub] at h
  have h1aK : (1 : K) - (a : K) ∈ ((𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨1 - a, h1a, by push_cast; ring⟩
  have h := FractionalIdeal.mul_mem_mul hx h1aK
  rwa [mul_comm ((𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)] at h

def rayModIdeal (h𝔣 : 𝔣 ≠ ⊥) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 ((𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣) * 𝔞

theorem coe_rayModIdeal (h𝔣 : 𝔣 ≠ ⊥) :
    ((rayModIdeal K 𝔣 𝔞 h𝔣 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
      = (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := rfl

def raySub : AddSubgroup ↥((𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) where
  carrier := {u | (u : K) ∈ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K)}
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, ← FractionalIdeal.mem_coe] at ha hb ⊢
    exact add_mem ha hb
  zero_mem' := by
    rw [Set.mem_ofPred_eq, ← FractionalIdeal.mem_coe]
    exact zero_mem _
  neg_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, ← FractionalIdeal.mem_coe] at ha ⊢
    exact neg_mem ha

theorem mem_raySub {u : ↥((𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)} :
    u ∈ raySub K 𝔣 𝔞
      ↔ (u : K) ∈ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :=
  Iff.rfl

def genPoint {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) (a : 𝓞 K ⧸ 𝔣) :
    ↥((𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
  ⟨x₀ * ((Quotient.out a : 𝓞 K) : K), by
    rw [FractionalIdeal.mem_coe]
    have h := Submodule.smul_mem ((𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
      (Quotient.out a) (by rw [FractionalIdeal.mem_coe]; exact hx₀.1)
    rw [← FractionalIdeal.mem_coe]
    have heq : (Quotient.out a : 𝓞 K) • x₀ = x₀ * ((Quotient.out a : 𝓞 K) : K) := by
      rw [Algebra.smul_def]; ring
    rwa [heq] at h⟩

/-- The weight at a coset representative: `genPoint a` is `x₀` times the class representative, so the
weight splits as `chiFin` of the representative times the weight at `x₀`. This is the form the coset
assembly of the pointwise inversion consumes. -/
theorem uWeight_genPoint (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) (hP : IsParity K 𝔣 χ S)
    {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) (a : 𝓞 K ⧸ 𝔣) :
    uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
      = chiFin K 𝔣 χ S (Quotient.out a) * uWeight K 𝔣 χ S 𝔞 x₀ := by
  have h0 := uWeight_add_of_mem_eq_chiFin_mul (𝔞 := 𝔞) h𝔣 h𝔣' hP hx₀ (Quotient.out a)
    (m := (0 : K)) (FractionalIdeal.mem_coe.mpr (Submodule.zero_mem _))
  rwa [add_zero, show x₀ * ((Quotient.out a : 𝓞 K) : K) = (genPoint K 𝔣 χ 𝔞 hx₀ a : K) from rfl]
    at h0

noncomputable def cosetIndexEquiv (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    (𝓞 K ⧸ 𝔣) ≃ (↥((𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
      ⧸ raySub K 𝔣 𝔞) :=
  Equiv.ofBijective (fun a => QuotientAddGroup.mk (genPoint K 𝔣 χ 𝔞 hx₀ a))
    ⟨fun a b hab => by
        rw [QuotientAddGroup.eq] at hab
        rw [mem_raySub] at hab
        have hK : x₀ * ((Quotient.out b : 𝓞 K) : K) - x₀ * ((Quotient.out a : 𝓞 K) : K)
            ∈ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
          have hcast : ((↑(-(genPoint K 𝔣 χ 𝔞 hx₀ a) + genPoint K 𝔣 χ 𝔞 hx₀ b) : K))
              = x₀ * ((Quotient.out b : 𝓞 K) : K) - x₀ * ((Quotient.out a : 𝓞 K) : K) := by
            push_cast [genPoint]
            ring
          rwa [hcast] at hab
        have hd := (coset_inj h𝔣 hx₀ (Quotient.out b) (Quotient.out a)).mp hK
        have : (Ideal.Quotient.mk 𝔣) (Quotient.out b) = (Ideal.Quotient.mk 𝔣) (Quotient.out a) :=
          Ideal.Quotient.eq.mpr hd
        rw [Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at this
        exact this.symm,
     fun c => by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
        have hy : (y : K) ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [← FractionalIdeal.mem_coe]; exact y.2
        obtain ⟨α, hα⟩ := coset_cover K 𝔣 χ 𝔞 h𝔣 hx₀ hy
        refine ⟨Ideal.Quotient.mk 𝔣 α, ?_⟩
        rw [QuotientAddGroup.eq, mem_raySub]
        have houtα : (Quotient.out (Ideal.Quotient.mk 𝔣 α) : 𝓞 K) - α ∈ 𝔣 := by
          rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
        have hx₀out : x₀ * ((Quotient.out (Ideal.Quotient.mk 𝔣 α) : 𝓞 K) : K) - x₀ * (α : K)
            ∈ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :=
          (coset_inj h𝔣 hx₀ _ _).mpr houtα
        have hsplit : ((↑(-(genPoint K 𝔣 χ 𝔞 hx₀ (Ideal.Quotient.mk 𝔣 α)) + y) : K))
            = -((x₀ * ((Quotient.out (Ideal.Quotient.mk 𝔣 α) : 𝓞 K) : K) - x₀ * (α : K))
                + ((x₀ * (α : K)) - (y : K))) := by
          push_cast [genPoint]
          ring
        rw [hsplit, ← FractionalIdeal.mem_coe]
        refine neg_mem (add_mem ?_ ?_)
        · rw [FractionalIdeal.mem_coe]; exact hx₀out
        · have h := neg_mem (FractionalIdeal.mem_coe.mpr hα)
          rw [neg_sub] at h
          exact h⟩

end NumberField.RayClassLSeries

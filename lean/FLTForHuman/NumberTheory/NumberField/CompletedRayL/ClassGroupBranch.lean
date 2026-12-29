/-
  The branch of the row in which `χ` is read through the ideal class group.

  The inversion's polar term is `rayPolyWeight K S 0 * gaussSummand K 𝔣 χ S h𝔣 0`. When it does *not*
  vanish — `S = ∅` and `χ` nontrivial on `(𝓞 K ⧸ 𝔣)ˣ` — the kernel pair is unavailable, but `χ` is then
  trivial on every principal ideal coprime to `𝔣`, so it factors through the ordinary class group
  (`exists_classCharacter_of_trivial_on_principal`). The `L`-series is then a finite Euler factor times a
  class-group `L`-series:

    `rayClassLSeries K 𝔣 χ s = (∏_{p | 𝔣} (1 - χ₀ p · (N p)^{-s})) · ∑_C χ₀ C · partialDedekindZeta K C s`

  whose second factor is entire for `χ₀ ≠ 1` (`ClassGroupLSeries`). The finite product is entire as well,
  so the row follows. This module carries the branch's two halves — the factorisation C and the
  Euler-factor identity D, with the row assembled from them — and the three lemmas D still needs.

-/
module

public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.ClassGroupLSeries
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayCoefficients
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayKernel
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayTheta
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

open NumberField NumberField.InfinitePlace NumberField.RayClass
  NumberField.RayClassCharacter NumberField.RayClassLSeries
  NumberField.CompletedDedekindZeta Complex NumberField.Units

open IsDedekindDomain
open scoped Classical
open scoped nonZeroDivisors

noncomputable section

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

variable {K : Type} [Field K] [NumberField K]

/-! ### Target (2): the polar-term hypothesis forces an empty parity set -/

section WideCase

variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
  {S : Finset {w : InfinitePlace K // w.IsReal}} {h𝔣 : 𝔣 ≠ ⊥}

omit [NumberField K] in
/-- The polynomial weight vanishes at the origin on a nonempty parity set. -/
theorem rayPolyWeight_zero_eq_zero (hS : S.Nonempty) : rayPolyWeight K S (0 : K) = 0 := by
  rw [rayPolyWeight]
  exact Finset.prod_eq_zero hS.choose_spec (by simp)

omit [NumberField K] in
/-- The polynomial weight at the origin is `1` on the empty parity set. -/
theorem rayPolyWeight_empty (x : K) : rayPolyWeight K ∅ x = 1 := by
  rw [rayPolyWeight, Finset.prod_empty]

/-- A nonzero inversion polar term forces the parity set to be empty. -/
theorem paritySet_eq_empty
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) ≠ 0) : S = ∅ := by
  by_contra h
  exact hpol (by rw [rayPolyWeight_zero_eq_zero (Finset.nonempty_iff_ne_empty.mpr h),
    zero_mul])

/-- The vanishing hypothesis of the row leaves a nonzero Gauss summand at the origin on the empty
parity set. -/
theorem gaussSummand_zero_ne_zero
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) ≠ 0) :
    gaussSummand K 𝔣 χ ∅ h𝔣 (0 : K) ≠ 0 := by
  have hS := paritySet_eq_empty hpol
  subst hS
  rwa [rayPolyWeight_empty, one_mul] at hpol

/-- The finite character is the ideal character of the principal ideal times the sign. -/
theorem chiFin_eq_chiIdeal (α : 𝓞 K) :
    chiFin K 𝔣 χ S α = chiIdeal K 𝔣 χ (prinFI K α) * signAt K S (α : K) := rfl

omit [NumberField K] in
/-- The sign at the empty parity set is trivial. -/
theorem signAt_empty (x : K) : signAt K ∅ x = 1 := by
  rw [signAt, Finset.prod_empty]

/-- The sign of a nonzero element is nonzero. -/
theorem signAt_ne_zero {x : K} (hx : x ≠ 0) : signAt K S x ≠ 0 := by
  have h := signAt_mul_self K S hx
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- If every value of the finite character is `0` or `1`, then it is `1` at every nonzero integer
coprime to the modulus. -/
theorem chiFin_eq_one_of_orthogonality
    (horth : ∀ α : 𝓞 K, chiFin K 𝔣 χ S α = 0 ∨ chiFin K 𝔣 χ S α = 1)
    {α : 𝓞 K} (hα : α ≠ 0)
    (hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣) :
    chiFin K 𝔣 χ S α = 1 := by
  rcases horth α with h | h
  · rw [chiFin_eq_chiIdeal] at h
    exact absurd h (mul_ne_zero
      (chiIdeal_ne_zero_of_mem K 𝔣 χ (prinFI_ne_zero K hα) hαc)
      (signAt_ne_zero (by exact_mod_cast hα)))
  · exact h

/-- With empty parity set the ideal character is trivial on every nonzero principal ideal coprime
to the modulus. -/
theorem chiIdeal_prinFI_eq_one_of_orthogonality
    (horth : ∀ α : 𝓞 K, chiFin K 𝔣 χ ∅ α = 0 ∨ chiFin K 𝔣 χ ∅ α = 1)
    {α : 𝓞 K} (hα : α ≠ 0)
    (hαc : Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ (prinFI K α) = 1 := by
  have h := chiFin_eq_one_of_orthogonality horth hα hαc
  rwa [chiFin_eq_chiIdeal, signAt_empty, mul_one] at h

/-- Target (2) reduces to a finite Euler factor times the class-group sum: if the ray class
`L`-series is an entire factor times the `χ₀`-weighted class sum, it is entire. -/
theorem exists_differentiable_eq_rayClassLSeries_of_mul_classSum (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (χ₀ : ClassGroup (𝓞 K) →* ℂ) (hχ₀ : χ₀ ≠ 1)
    (h : ∀ s : ℂ, 1 < s.re → rayClassLSeries K 𝔣 χ s
        = f s * ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K 𝔣 χ s := by
  obtain ⟨g₁, hg₁, hv₁⟩ := exists_differentiable_eq_sum_partialDedekindZeta K χ₀ hχ₀
  exact ⟨fun s => f s * g₁ s, hf.mul hg₁, fun s hs => by
    simp only [h s hs, hv₁ s hs]⟩

/-- Nonvanishing of the Gauss summand at the origin makes every value of the finite character
trivial-or-vanishing, by orthogonality. -/
theorem forall_chiFin_eq_zero_or_one [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣' : 𝔣 ≠ ⊤)
    (hpar : IsParity K 𝔣 χ S)
    (hne : (∑ r : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out r)) ≠ 0) :
    ∀ α : 𝓞 K, chiFin K 𝔣 χ S α = 0 ∨ chiFin K 𝔣 χ S α = 1 := by
  by_contra h
  simp only [not_forall, not_or] at h
  obtain ⟨α, h0, h1⟩ := h
  exact hne (sum_chiFin_eq_zero (K := K) (𝔣 := 𝔣) (χ := χ) (S := S) hpar h𝔣' ⟨α, h0, h1⟩)

/-! ### The pinned residue-ring `Fintype` instance and the Gauss-summand bridge -/

/-- The `Fintype` instance on the residue ring that `gaussSummand` installs internally. -/
noncomputable abbrev resFintype (h𝔣 : 𝔣 ≠ ⊥) : Fintype (𝓞 K ⧸ 𝔣) :=
  letI := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
  Fintype.ofFinite _

/-- The Gauss summand at the origin is the sum of the finite character, over the pinned residue-ring
instance. -/
theorem gaussSummand_zero_eq_sum_chiFin :
    gaussSummand K 𝔣 χ S h𝔣 (0 : K)
      = (@Finset.univ (𝓞 K ⧸ 𝔣) (resFintype h𝔣)).sum
          (fun r : 𝓞 K ⧸ 𝔣 => chiFin K 𝔣 χ S (Quotient.out r)) := by
  unfold gaussSummand
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show ((Quotient.out r : 𝓞 K) : K) * (0 : K) = 0 from by ring, addChar,
    show Algebra.trace ℚ K (0 : K) = 0 from map_zero _]
  simp

/-- Nonvanishing of the Gauss summand at the origin makes every value of the finite character
trivial-or-vanishing. -/
theorem forall_chiFin_eq_zero_or_one_of_gaussSummand (h𝔣' : 𝔣 ≠ ⊤)
    (hpar : IsParity K 𝔣 χ S) (hne : gaussSummand K 𝔣 χ S h𝔣 (0 : K) ≠ 0) :
    ∀ α : 𝓞 K, chiFin K 𝔣 χ S α = 0 ∨ chiFin K 𝔣 χ S α = 1 := by
  letI : Fintype (𝓞 K ⧸ 𝔣) := resFintype h𝔣
  rw [gaussSummand_zero_eq_sum_chiFin] at hne
  exact forall_chiFin_eq_zero_or_one h𝔣' hpar hne

/-- In the wide case `χ` is trivial on every principal ideal coprime to the modulus. -/
theorem chiIdeal_prinFI_eq_one_of_polarTerm
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) ≠ 0)
    (hpar : IsParity K 𝔣 χ S) :
    ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1 := by
  have hS := paritySet_eq_empty hpol
  subst hS
  by_cases htop : 𝔣 = ⊤
  · subst htop
    intro α hα _
    have h := hpar α hα (by simp)
    rwa [signAt_empty] at h
  · intro α hα hαc
    exact chiIdeal_prinFI_eq_one_of_orthogonality
      (forall_chiFin_eq_zero_or_one_of_gaussSummand htop hpar
        (gaussSummand_zero_ne_zero hpol)) hα hαc

end WideCase

/-! ### The class-group character of a character trivial on the principal ideals -/

variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}

/-! ### Coprimality in counting form -/

/-- Coprimality of a fractional ideal to the modulus, bundled with nonzeroness. Being a `Prop` about
the ideal alone, it does not mention the nonzero witness that `Units.mk0` requires. -/
def IsCoprimeFrac (I : FractionalIdeal (𝓞 K)⁰ K) : Prop :=
  I ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔣 → FractionalIdeal.count K v I = 0

/-- The counting form of coprimality agrees with membership in the subgroup of ideals coprime to the
modulus. -/
theorem isCoprimeFrac_iff_mem {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) :
    IsCoprimeFrac (𝔣 := 𝔣) I ↔ Units.mk0 I hI ∈ coprimeToModulus K 𝔣 := by
  rw [mem_coprimeToModulus_iff]
  simp only [Units.val_mk0]
  exact ⟨fun h => h.2, fun h => ⟨hI, h⟩⟩

/-- Coprimality to the modulus is preserved by products. -/
theorem IsCoprimeFrac.mul {I J : FractionalIdeal (𝓞 K)⁰ K}
    (hI : IsCoprimeFrac (𝔣 := 𝔣) I) (hJ : IsCoprimeFrac (𝔣 := 𝔣) J) :
    IsCoprimeFrac (𝔣 := 𝔣) (I * J) := by
  refine ⟨mul_ne_zero hI.1 hJ.1, fun v hv => ?_⟩
  rw [FractionalIdeal.count_mul K v hI.1 hJ.1, hI.2 v hv, hJ.2 v hv, add_zero]

/-- Coprimality to the modulus is preserved by inverses. -/
theorem IsCoprimeFrac.inv {I : FractionalIdeal (𝓞 K)⁰ K} (hI : IsCoprimeFrac (𝔣 := 𝔣) I) :
    IsCoprimeFrac (𝔣 := 𝔣) I⁻¹ := by
  refine ⟨inv_ne_zero hI.1, fun v hv => ?_⟩
  rw [FractionalIdeal.count_inv, hI.2 v hv, neg_zero]

/-- A principal ideal generated by an element congruent to `1` at the modulus is coprime to it. -/
theorem isCoprimeFrac_prinFI {α : 𝓞 K} (hα : α ≠ 0) (hα1 : α - 1 ∈ 𝔣) :
    IsCoprimeFrac (𝔣 := 𝔣) (prinFI K α) :=
  ⟨prinFI_ne_zero K hα, fun _ hv => count_span_singleton_eq_zero_of_sub_one_mem K hα hα1 hv⟩

/-- The character value of the zero fractional ideal is zero. -/
theorem chiIdeal_zero_eq_zero : chiIdeal K 𝔣 χ (0 : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  rw [chiIdeal, dite_eq_right (not_not.mpr rfl)]

/-! ### Coprimality of the ratio of a principal fractional ideal -/

/-- The moving lemma in the form used here: a coprime principal fractional ideal `(z)` divides a
coprime principal integral ideal `(a)`. -/
theorem exists_coprime_ratio (h𝔣 : 𝔣 ≠ ⊥) {z : K} (hz : z ≠ 0)
    (hzc : IsCoprimeFrac (𝔣 := 𝔣) (FractionalIdeal.spanSingleton (𝓞 K)⁰ z)) :
    ∃ a β : 𝓞 K, a ≠ 0 ∧ β ≠ 0 ∧ IsCoprimeFrac (𝔣 := 𝔣) (prinFI K a) ∧
      IsCoprimeFrac (𝔣 := 𝔣) (prinFI K β) ∧
      prinFI K a = prinFI K β * FractionalIdeal.spanSingleton (𝓞 K)⁰ z := by
  obtain ⟨β, hβ0, hβ1, a, ha⟩ := movingLemma (K := K) (𝔣 := 𝔣) h𝔣 z hz hzc.2
  have hβK : (algebraMap (𝓞 K) K) β ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hβ0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact mul_ne_zero hβK hz ha.symm
  have hspan : prinFI K a = prinFI K β * FractionalIdeal.spanSingleton (𝓞 K)⁰ z := by
    rw [prinFI, prinFI, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton, ha]
  have hβc : IsCoprimeFrac (𝔣 := 𝔣) (prinFI K β) := isCoprimeFrac_prinFI hβ0 hβ1
  refine ⟨a, β, ha0, hβ0, ?_, hβc, hspan⟩
  rw [hspan]; exact hβc.mul hzc

/-- The character value of a coprime principal fractional ideal is `1`. -/
theorem chiIdeal_spanSingleton_eq_one (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1)
    {z : K} (hz : z ≠ 0)
    (hzc : IsCoprimeFrac (𝔣 := 𝔣) (FractionalIdeal.spanSingleton (𝓞 K)⁰ z)) :
    chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ z) = 1 := by
  obtain ⟨a, β, ha0, hβ0, hac, hβc, hspan⟩ := exists_coprime_ratio h𝔣 hz hzc
  have ha1 : chiIdeal K 𝔣 χ (prinFI K a) = 1 :=
    htriv a ha0 ((isCoprimeFrac_iff_mem hac.1).mp hac)
  have hβ1 : chiIdeal K 𝔣 χ (prinFI K β) = 1 :=
    htriv β hβ0 ((isCoprimeFrac_iff_mem hβc.1).mp hβc)
  have hmul : chiIdeal K 𝔣 χ (prinFI K a)
      = chiIdeal K 𝔣 χ (prinFI K β) * chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ z) := by
    rw [hspan, chiIdeal_mul_of_mem K 𝔣 χ hβc.1 hzc.1
      ((isCoprimeFrac_iff_mem hβc.1).mp hβc) ((isCoprimeFrac_iff_mem hzc.1).mp hzc)]
  rw [ha1, hβ1, one_mul] at hmul
  exact hmul.symm

/-! ### Well-definedness of the character on the ideal class group -/

/-- Coprime fractional ideals in the same ideal class have the same `chiIdeal` value: their ratio is
a coprime principal fractional ideal, whose value is `1` by the moving lemma. -/
theorem chiIdeal_eq_of_mk_eq (h𝔣 : 𝔣 ≠ ⊥) {A B : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1)
    (hA : IsCoprimeFrac (𝔣 := 𝔣) (A : FractionalIdeal (𝓞 K)⁰ K))
    (hB : IsCoprimeFrac (𝔣 := 𝔣) (B : FractionalIdeal (𝓞 K)⁰ K))
    (hAB : ClassGroup.mk K A = ClassGroup.mk K B) :
    chiIdeal K 𝔣 χ (A : FractionalIdeal (𝓞 K)⁰ K)
      = chiIdeal K 𝔣 χ (B : FractionalIdeal (𝓞 K)⁰ K) := by
  have h1 : ClassGroup.mk K (B * A⁻¹) = 1 := by
    rw [map_mul, map_inv, hAB, mul_inv_cancel]
  have hprin : Submodule.IsPrincipal
      (((B * A⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K) :=
    ClassGroup.mk_eq_one_iff.mp h1
  obtain ⟨z, hz⟩ := (FractionalIdeal.isPrincipal_iff _).mp hprin
  have hexp : ((B * A⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
      = (B : FractionalIdeal (𝓞 K)⁰ K) * (A : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
  have hzval : (B : FractionalIdeal (𝓞 K)⁰ K) * (A : FractionalIdeal (𝓞 K)⁰ K)⁻¹
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ z := by
    rw [← hexp]; exact hz
  have hz0 : z ≠ 0 := by
    intro h0
    rw [show FractionalIdeal.spanSingleton (𝓞 K)⁰ z = 0 from by
      rw [h0, FractionalIdeal.spanSingleton_zero]] at hzval
    exact mul_ne_zero hB.1 (inv_ne_zero hA.1) hzval
  have hzc : IsCoprimeFrac (𝔣 := 𝔣) (FractionalIdeal.spanSingleton (𝓞 K)⁰ z) := by
    rw [← hzval]; exact hB.mul hA.inv
  have hBeq : (B : FractionalIdeal (𝓞 K)⁰ K)
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ z * (A : FractionalIdeal (𝓞 K)⁰ K) := by
    calc (B : FractionalIdeal (𝓞 K)⁰ K)
        = ((B : FractionalIdeal (𝓞 K)⁰ K) * (A : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
            * (A : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [mul_assoc, inv_mul_cancel₀ hA.1, mul_one]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ z * (A : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [hzval]
  rw [hBeq, chiIdeal_mul_of_mem K 𝔣 χ hzc.1 hA.1
      ((isCoprimeFrac_iff_mem hzc.1).mp hzc) ((isCoprimeFrac_iff_mem hA.1).mp hA),
    chiIdeal_spanSingleton_eq_one h𝔣 htriv hz0 hzc, one_mul]

/-! ### A coprime integral representative of every ideal class -/

/-- Every ideal class has a coprime integral representative. -/
theorem exists_coprime_mk0_eq (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧
      IsCoprimeFrac (𝔣 := 𝔣) (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) := by
  obtain ⟨x₀, hx₀mem, hx₀ne⟩ := exists_isCoprimeGenerator K 𝔣 χ (classRepr K C) h𝔣
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero_eq_zero] at hx₀ne
    exact hx₀ne rfl
  set 𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ := classRepr K C with h𝔞
  let J₀ : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀ * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K)
  have hspan0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀ ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx₀0
  have hprodne : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
      * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    intro h0
    exact hx₀ne (by rw [h0]; exact chiIdeal_zero_eq_zero)
  have hJ₀ne : J₀ ≠ 0 := hprodne
  have hle : J₀ ≤ 1 := by
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
        ≤ (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
          mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx₀mem) _
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨J, hJ⟩ : ∃ J : Ideal (𝓞 K),
      ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = J₀ :=
    FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hJne : J ≠ ⊥ := by
    rw [← FractionalIdeal.coeIdeal_ne_zero (K := K), hJ]
    exact hJ₀ne
  have hmem : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJne
  have hprincipal : ClassGroup.mk K (Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀) hspan0)
      = 1 := by
    rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
    exact ⟨x₀, by rw [Units.val_mk0]⟩
  have hUX : Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀) hspan0 * 𝔞⁻¹
      = Units.mk0 J₀ hJ₀ne :=
    Units.ext (by rw [Units.val_mul, Units.val_mk0, Units.val_mk0])
  refine ⟨⟨J, hmem⟩, ?_, ?_⟩
  · rw [← ClassGroup.mk_mk0 K ⟨J, hmem⟩,
      show FractionalIdeal.mk0 K ⟨J, hmem⟩ = Units.mk0 J₀ hJ₀ne from Units.ext hJ,
      ← hUX, map_mul, hprincipal, one_mul, map_inv, mk_classRepr, inv_inv]
  · rw [hJ]
    refine ⟨hJ₀ne, fun v hv => ?_⟩
    by_contra hc
    refine hx₀ne (chiIdeal_eq_zero_of_not_mem K 𝔣 χ hJ₀ne ?_)
    rw [mem_coprimeToModulus_iff]
    intro hforall
    exact hc (hforall v hv)

/-! ### The class-group character -/

/-- The chosen coprime integral representative of an ideal class. -/
noncomputable def cpr (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (exists_coprime_mk0_eq χ h𝔣 C).choose

/-- The chosen representative, as a fractional ideal. -/
noncomputable abbrev cprI (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (C : ClassGroup (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K :=
  (((cpr χ h𝔣 C : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)

/-- The chosen representative, as a unit of the fractional ideals. -/
noncomputable abbrev cprU (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (C : ClassGroup (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K (cpr χ h𝔣 C)

/-- The value of the chosen representative as a unit. -/
theorem cprU_val (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥) (C : ClassGroup (𝓞 K)) :
    (cprU χ h𝔣 C : FractionalIdeal (𝓞 K)⁰ K) = cprI χ h𝔣 C := rfl

/-- The chosen representative lies in its class. -/
theorem cprU_mk (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥) (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk K (cprU χ h𝔣 C) = C := by
  rw [cprU, ClassGroup.mk_mk0]
  exact (exists_coprime_mk0_eq χ h𝔣 C).choose_spec.1

/-- The chosen representative is coprime to the modulus. -/
theorem cpr_coprime (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥) (C : ClassGroup (𝓞 K)) :
    IsCoprimeFrac (𝔣 := 𝔣) (cprI χ h𝔣 C) :=
  (exists_coprime_mk0_eq χ h𝔣 C).choose_spec.2

/-- The character value of the chosen representative, as a function of the ideal class. -/
noncomputable def classCharFun (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (C : ClassGroup (𝓞 K)) : ℂ :=
  chiIdeal K 𝔣 χ (cprI χ h𝔣 C)

/-- The class function is multiplicative, by the well-definedness of the character on the class
group. -/
theorem classCharFun_mul (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1)
    (C C' : ClassGroup (𝓞 K)) :
    classCharFun χ h𝔣 (C * C') = classCharFun χ h𝔣 C * classCharFun χ h𝔣 C' := by
  have hcls : ClassGroup.mk K (cprU χ h𝔣 (C * C'))
      = ClassGroup.mk K (cprU χ h𝔣 C * cprU χ h𝔣 C') := by
    rw [cprU_mk, map_mul, cprU_mk, cprU_mk]
  have hB : IsCoprimeFrac (𝔣 := 𝔣)
      ((cprU χ h𝔣 C * cprU χ h𝔣 C' : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    rw [Units.val_mul, cprU_val, cprU_val]
    exact (cpr_coprime χ h𝔣 C).mul (cpr_coprime χ h𝔣 C')
  have hstep : chiIdeal K 𝔣 χ (cprI χ h𝔣 (C * C'))
      = chiIdeal K 𝔣 χ (cprI χ h𝔣 C * cprI χ h𝔣 C') := by
    rw [← cprU_val χ h𝔣 (C * C'), ← cprU_val χ h𝔣 C, ← cprU_val χ h𝔣 C', ← Units.val_mul]
    exact chiIdeal_eq_of_mk_eq h𝔣 htriv ((cprU_val χ h𝔣 (C * C')) ▸ cpr_coprime χ h𝔣 (C * C')) hB hcls
  rw [classCharFun, hstep]
  exact chiIdeal_mul_of_mem K 𝔣 χ (cpr_coprime χ h𝔣 C).1 (cpr_coprime χ h𝔣 C').1
    ((isCoprimeFrac_iff_mem (cpr_coprime χ h𝔣 C).1).mp (cpr_coprime χ h𝔣 C))
    ((isCoprimeFrac_iff_mem (cpr_coprime χ h𝔣 C').1).mp (cpr_coprime χ h𝔣 C'))

/-- The class function does not vanish. -/
theorem classCharFun_ne_zero (h𝔣 : 𝔣 ≠ ⊥) (C : ClassGroup (𝓞 K)) :
    classCharFun χ h𝔣 C ≠ 0 :=
  chiIdeal_ne_zero_of_mem K 𝔣 χ (cpr_coprime χ h𝔣 C).1
    ((isCoprimeFrac_iff_mem (cpr_coprime χ h𝔣 C).1).mp (cpr_coprime χ h𝔣 C))

/-- The class-group character as a character with values in the units. -/
noncomputable def classCharUnit (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1) :
    ClassGroup (𝓞 K) →* ℂˣ :=
  MonoidHom.mk' (fun C => Units.mk0 (classCharFun χ h𝔣 C) (classCharFun_ne_zero (χ := χ) h𝔣 C))
    (fun C C' => Units.ext (classCharFun_mul h𝔣 htriv C C'))

/-- The class-group character of a narrow ray class character trivial on the principal ideals
coprime to the modulus. -/
noncomputable def classChar (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1) :
    ClassGroup (𝓞 K) →* ℂ :=
  (Units.coeHom ℂ).comp (classCharUnit χ h𝔣 htriv)

/-- The defining equation of the class-group character. -/
theorem classChar_apply (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1)
    (C : ClassGroup (𝓞 K)) :
    classChar χ h𝔣 htriv C = chiIdeal K 𝔣 χ (cprI χ h𝔣 C) := by
  rw [classChar, MonoidHom.comp_apply, classCharUnit, MonoidHom.mk'_apply, Units.coeHom_apply,
    Units.val_mk0, classCharFun]

/-- The character value of a fractional ideal coprime to the modulus is the value on its ray
class. -/
theorem chiIdeal_eq_apply {y : ↥(coprimeToModulus K 𝔣)} :
    chiIdeal K 𝔣 χ ((y : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
      = χ (NarrowRayClassGroup.mk K 𝔣 y) := by
  rw [chiIdeal]
  split_ifs with h0 hc
  · exact congrArg χ (congrArg (NarrowRayClassGroup.mk K 𝔣) (Subtype.ext (Units.ext rfl)))
  · exact absurd y.2 hc
  · exact absurd (Units.ne_zero (y : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) h0

/-- The class-group character reads the ray class character on every fractional ideal coprime to the
modulus. -/
theorem chiIdeal_eq_classChar (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1)
    {y : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hy : y ∈ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ (y : FractionalIdeal (𝓞 K)⁰ K)
      = classChar χ h𝔣 htriv (ClassGroup.mk K y) := by
  have hy0 : (y : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := Units.ne_zero y
  have hyc : IsCoprimeFrac (𝔣 := 𝔣) (y : FractionalIdeal (𝓞 K)⁰ K) :=
    (isCoprimeFrac_iff_mem hy0).mpr hy
  rw [classChar_apply]
  exact chiIdeal_eq_of_mk_eq h𝔣 htriv hyc
    ((cprU_val χ h𝔣 (ClassGroup.mk K y)) ▸ cpr_coprime χ h𝔣 (ClassGroup.mk K y))
    (cprU_mk χ h𝔣 (ClassGroup.mk K y)).symm

/-- The class-group character is nontrivial whenever the ray class character is. -/
theorem classChar_ne_one (h𝔣 : 𝔣 ≠ ⊥)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1)
    (hχ : χ ≠ 1) : classChar χ h𝔣 htriv ≠ 1 := by
  intro h1
  apply hχ
  ext g
  show χ (NarrowRayClassGroup.mk K 𝔣 g) = 1
  rw [← chiIdeal_eq_apply (χ := χ) (y := g), chiIdeal_eq_classChar h𝔣 htriv g.2, h1,
    MonoidHom.one_apply]

/-- **The class-group factorisation of a narrow ray class character trivial on the principal ideals
coprime to the modulus.** Such a `χ` reads through the ideal class group, and the resulting class
character is nontrivial whenever `χ` is. -/
theorem exists_classCharacter_of_trivial_on_principal (h𝔣 : 𝔣 ≠ ⊥) (hχ : χ ≠ 1)
    (htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
      Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (prinFI K α) = 1) :
    ∃ χ₀ : ClassGroup (𝓞 K) →* ℂ, χ₀ ≠ 1 ∧
      ∀ (y : (FractionalIdeal (𝓞 K)⁰ K)ˣ), y ∈ coprimeToModulus K 𝔣 →
        chiIdeal K 𝔣 χ (y : FractionalIdeal (𝓞 K)⁰ K) = χ₀ (ClassGroup.mk K y) :=
  ⟨classChar χ h𝔣 htriv, classChar_ne_one h𝔣 htriv hχ,
    fun _ hy => chiIdeal_eq_classChar h𝔣 htriv hy⟩

/-! ### The Euler factor at the primes over the modulus, and the row up to it -/

/-- The primes over the modulus. -/
noncomputable def modulusPrimes (h𝔣 : 𝔣 ≠ ⊥) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors (I := 𝔣) (by rwa [Ne, Ideal.zero_eq_bot])).toFinset

/-- The Euler factor at the primes over the modulus. -/
noncomputable def wideEulerFactor (χ₀ : ClassGroup (𝓞 K) →* ℂ) (h𝔣 : 𝔣 ≠ ⊥) (s : ℂ) : ℂ :=
  ∏ v ∈ modulusPrimes (K := K) h𝔣,
    (1 - χ₀ (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
      * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))

theorem differentiable_wideEulerFactor (χ₀ : ClassGroup (𝓞 K) →* ℂ) (h𝔣 : 𝔣 ≠ ⊥) :
    Differentiable ℂ (wideEulerFactor (K := K) χ₀ h𝔣) := by
  have hne : ∀ v : HeightOneSpectrum (𝓞 K), ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    intro v
    have h : Ideal.absNorm v.asIdeal ≠ 0 := by
      intro h0
      exact v.ne_bot ((Ideal.absNorm_eq_zero_iff).mp h0)
    exact_mod_cast h
  rw [show wideEulerFactor (K := K) χ₀ h𝔣 = fun s => ∏ v ∈ modulusPrimes (K := K) h𝔣,
      (1 - χ₀ (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
        * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) from rfl]
  fun_prop (disch := exact Or.inl (hne _))

/-- **The wide case of the row, reduced to the Euler-factor identity.** The row's `hpol ≠ 0`
hypothesis makes `χ` trivial on the principal ideals coprime to `𝔣`, so `χ` reads through the ideal
class group (`exists_classCharacter_of_trivial_on_principal`); the entire continuation is then the
Euler factor at the primes over `𝔣` times the class-group sum, which is entire
(`exists_differentiable_eq_sum_partialDedekindZeta`). -/
theorem exists_differentiable_eq_rayClassLSeries_of_polarTerm_ne_zero_of_euler
    (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K 𝔣 χ S)
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) ≠ 0)
    (hD : ∀ s : ℂ, 1 < s.re → rayClassLSeries K 𝔣 χ s
      = wideEulerFactor (K := K)
          (classChar χ h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar)) h𝔣 s
        * ∑ C : ClassGroup (𝓞 K),
            classChar χ h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar) C
              * partialDedekindZeta K C s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K 𝔣 χ s :=
  exists_differentiable_eq_rayClassLSeries_of_mul_classSum
    (wideEulerFactor (K := K) (classChar χ h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar)) h𝔣)
    (differentiable_wideEulerFactor _ h𝔣)
    (classChar χ h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar))
    (classChar_ne_one h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar) hχ) hD

/-! ### The weight of the class-group `L`-series, and the reindexing over multiples -/

section EulerRemoval

/-- The weight of the class-group `L`-series, as a function on the nonzero integral ideals. -/
noncomputable def wideWeight (χ₀ : ClassGroup (𝓞 K) →* ℂ) (s : ℂ)
    (J : (Ideal (𝓞 K))⁰) : ℂ :=
  χ₀ (ClassGroup.mk0 J) * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)

/-- The weight is completely multiplicative. -/
theorem wideWeight_mul (χ₀ : ClassGroup (𝓞 K) →* ℂ) (s : ℂ) (I J : (Ideal (𝓞 K))⁰) :
    wideWeight χ₀ s (I * J) = wideWeight χ₀ s I * wideWeight χ₀ s J := by
  have hN : (((Ideal.absNorm ((I * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ)) : ℂ) ^ (-s)
      = (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ)) : ℂ) ^ (-s)
        * (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ)) : ℂ) ^ (-s) := by
    rw [show Ideal.absNorm (((I * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
        = Ideal.absNorm (I : Ideal (𝓞 K)) * Ideal.absNorm (J : Ideal (𝓞 K)) from by
      rw [show (((I * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
          = (I : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) from rfl, map_mul],
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [wideWeight, wideWeight, wideWeight, hN, map_mul, map_mul]
  ring

/-- The values of a character of a finite group have norm one. -/
theorem norm_apply_eq_one (h𝔣 : 𝔣 ≠ ⊥) (g : NarrowRayClassGroup K 𝔣) : ‖χ g‖ = 1 := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := NumberField.RayClass.finite K h𝔣
  haveI : Fintype (NarrowRayClassGroup K 𝔣) := Fintype.ofFinite _
  have h1 : χ g ^ Fintype.card (NarrowRayClassGroup K 𝔣) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : ‖χ g‖ ^ Fintype.card (NarrowRayClassGroup K 𝔣) = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hn0 : Fintype.card (NarrowRayClassGroup K 𝔣) ≠ 0 := Fintype.card_ne_zero
  rcases lt_trichotomy ‖χ g‖ 1 with h | h | h
  · have hlt : ‖χ g‖ ^ Fintype.card (NarrowRayClassGroup K 𝔣) < 1 :=
      pow_lt_one₀ (norm_nonneg _) h hn0
    rw [h2] at hlt
    exact absurd hlt (lt_irrefl 1)
  · exact h
  · have hlt : 1 < ‖χ g‖ ^ Fintype.card (NarrowRayClassGroup K 𝔣) := one_lt_pow₀ h hn0
    rw [h2] at hlt
    exact absurd hlt (lt_irrefl 1)

omit [NumberField K] in
/-- Any pointwise-truncated weight is summable. -/
theorem summable_indicator {A : (Ideal (𝓞 K))⁰ → ℂ} (hA : Summable A)
    (p : (Ideal (𝓞 K))⁰ → Prop) [DecidablePred p] :
    Summable fun J => (if p J then A J else (0 : ℂ)) := by
  refine hA.norm.of_norm_bounded fun J => ?_
  by_cases h : p J
  · simp [h]
  · simp [h]

/-- A height-one spectrum, as a nonzero integral ideal. -/
noncomputable def primeIdeal (v : HeightOneSpectrum (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- The zero-one indicator of the multiples of a nonzero ideal is the reindexing along `d * ·`. -/
theorem tsum_dvd_eq (g : (Ideal (𝓞 K))⁰ → ℂ) (d : (Ideal (𝓞 K))⁰)
    (hd : (d : Ideal (𝓞 K)) ≠ 0) :
    ∑' J : (Ideal (𝓞 K))⁰,
        (if (d : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K)) then g J else (0 : ℂ))
      = ∑' J : (Ideal (𝓞 K))⁰, g (d * J) := by
  have hinj : Function.Injective (fun J : (Ideal (𝓞 K))⁰ => d * J) := by
    intro a b hab
    have h' : ((d : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          * ((a : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        = ((d : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          * ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]
      exact congrArg (fun X : (Ideal (𝓞 K))⁰ =>
        (((X : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)) hab
    have h2 : ((a : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        = ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
      mul_left_cancel₀ (by simpa using hd) h'
    exact Subtype.ext (FractionalIdeal.coeIdeal_injective h2)
  have hdvd : ∀ J : (Ideal (𝓞 K))⁰,
      ((d : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K))) ↔ ∃ J' : (Ideal (𝓞 K))⁰, d * J' = J := by
    intro J
    constructor
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hc
        exact (mem_nonZeroDivisors_iff_ne_zero.mp J.2) hc
      exact ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, Subtype.ext hc.symm⟩
    · rintro ⟨J', rfl⟩
      exact ⟨J', rfl⟩
  have hrange : {J : (Ideal (𝓞 K))⁰ | (d : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K))}
      = Set.range (fun J : (Ideal (𝓞 K))⁰ => d * J) := by
    ext J
    exact hdvd J
  have hind : ∑' J : (Ideal (𝓞 K))⁰,
        (if (d : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K)) then g J else (0 : ℂ))
      = ∑' J : {J : (Ideal (𝓞 K))⁰ | (d : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K))}, g J := by
    rw [tsum_subtype]
    exact tsum_congr fun J => if_congr Iff.rfl rfl rfl
  rw [hind, hrange]
  refine (Equiv.tsum_eq (Equiv.ofInjective (fun J : (Ideal (𝓞 K))⁰ => d * J) hinj)
    (fun x : ↑(Set.range (fun J : (Ideal (𝓞 K))⁰ => d * J)) => g ↑x)).symm.trans ?_
  exact tsum_congr fun J => by rw [Equiv.ofInjective_apply]

end EulerRemoval

/-! ### The Euler-factor identity -/

section EulerFactorIdentity

/-- The nonzero integral ideals avoiding a finite set of height-one primes. -/
private def Avoids (P : Finset (HeightOneSpectrum (𝓞 K))) (J : (Ideal (𝓞 K))⁰) : Prop :=
  ∀ v ∈ P, ¬ v.asIdeal ∣ (J : Ideal (𝓞 K))

/-- A prime belongs to the set of primes over the modulus exactly when it divides the modulus. -/
private theorem mem_modulusPrimes (h𝔣 : 𝔣 ≠ ⊥) {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ modulusPrimes (K := K) h𝔣 ↔ v.asIdeal ∣ 𝔣 :=
  Set.Finite.mem_toFinset _

/-- A prime divides a nonzero integral ideal exactly when its multiplicity in that ideal is
nonzero. -/
private theorem count_coe_eq_zero_iff (v : HeightOneSpectrum (𝓞 K)) (J : (Ideal (𝓞 K))⁰) :
    FractionalIdeal.count K v ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = 0
      ↔ ¬ v.asIdeal ∣ (J : Ideal (𝓞 K)) := by
  have hJ : (J : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp J.2
  rw [FractionalIdeal.count_coe K v hJ, Nat.cast_eq_zero]
  constructor
  · rintro h hd
    exact ((Associates.count_ne_zero_iff_dvd hJ v.irreducible).mpr hd) h
  · intro h
    by_contra h'
    exact h ((Associates.count_ne_zero_iff_dvd hJ v.irreducible).mp h')

/-- Avoiding a finite set of primes is invariant under multiplication by a prime outside it. -/
private theorem avoids_mul_primeIdeal_iff (P : Finset (HeightOneSpectrum (𝓞 K)))
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ P) (J : (Ideal (𝓞 K))⁰) :
    Avoids P (primeIdeal w * J) ↔ Avoids P J := by
  constructor
  · rintro h v hv hd
    exact h v hv (dvd_mul_of_dvd_right hd w.asIdeal)
  · rintro h v hv hd
    have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    rcases hprime.dvd_or_dvd hd with hvw | hvJ
    · have hwv : v = w :=
        HeightOneSpectrum.ext
          (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvw)).symm
      exact hw (hwv ▸ hv)
    · exact h v hv hvJ

/-- Peeling a prime outside a finite set off the indicator of the ideals avoiding it multiplies the
sum by the local factor at that prime. -/
private theorem tsum_avoid_insert {A : (Ideal (𝓞 K))⁰ → ℂ} (hA : Summable A)
    (hmul : ∀ I J : (Ideal (𝓞 K))⁰, A (I * J) = A I * A J)
    (P : Finset (HeightOneSpectrum (𝓞 K))) {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ P) :
    ∑' J : (Ideal (𝓞 K))⁰, (if Avoids (insert w P) J then A J else (0 : ℂ))
      = (1 - A (primeIdeal w))
        * ∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A J else (0 : ℂ)) := by
  have hf : Summable fun J : (Ideal (𝓞 K))⁰ => (if Avoids P J then A J else (0 : ℂ)) :=
    summable_indicator hA (Avoids P)
  have hg : Summable fun J : (Ideal (𝓞 K))⁰ =>
      (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ)) :=
    summable_indicator hA fun J => (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J
  have hsplit : ∀ J : (Ideal (𝓞 K))⁰,
      (if Avoids (insert w P) J then A J else (0 : ℂ))
        = (if Avoids P J then A J else (0 : ℂ))
          - (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ)) := by
    intro J
    by_cases hwJ : w.asIdeal ∣ (J : Ideal (𝓞 K))
    · have hins : ¬ Avoids (insert w P) J := fun h => h w (Finset.mem_insert_self w P) hwJ
      have hgJ : (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ))
          = (if Avoids P J then A J else (0 : ℂ)) :=
        if_congr ⟨fun h => h.2, fun h => ⟨hwJ, h⟩⟩ rfl rfl
      rw [ite_eq_right hins, hgJ, sub_self]
    · have hins : Avoids (insert w P) J ↔ Avoids P J := by
        constructor
        · intro h v hv
          exact h v (Finset.mem_insert_of_mem hv)
        · intro h v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hwJ
          · exact h v hv'
      have hgJ : ¬ ((w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J) := fun h => hwJ h.1
      rw [if_congr hins rfl rfl, ite_eq_right hgJ, sub_zero]
  have hd : ((primeIdeal w : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≠ 0 := by
    show w.asIdeal ≠ 0
    rw [Ideal.zero_eq_bot]
    exact w.ne_bot
  have hpeel : ∑' J : (Ideal (𝓞 K))⁰,
        (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ))
      = A (primeIdeal w)
        * ∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A J else (0 : ℂ)) := by
    have hdv : ∀ J : (Ideal (𝓞 K))⁰,
        (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ))
          = (if ((primeIdeal w : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K))
              then (if Avoids P J then A J else (0 : ℂ)) else (0 : ℂ)) := by
      intro J
      by_cases hc : ((primeIdeal w : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K))
      · rw [ite_eq_left hc]
        by_cases ha : Avoids P J
        · rw [ite_eq_left ha, ite_eq_left ⟨hc, ha⟩]
        · rw [ite_eq_right ha,
            ite_eq_right (fun h : (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J => ha h.2)]
      · rw [ite_eq_right hc,
          ite_eq_right (fun h : (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J => hc h.1)]
    calc ∑' J : (Ideal (𝓞 K))⁰,
          (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ))
        = ∑' J : (Ideal (𝓞 K))⁰,
            (if ((primeIdeal w : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K))
              then (if Avoids P J then A J else (0 : ℂ)) else (0 : ℂ)) :=
          tsum_congr hdv
      _ = ∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A (primeIdeal w * J) else (0 : ℂ)) := by
          rw [tsum_dvd_eq (fun J => if Avoids P J then A J else (0 : ℂ)) (primeIdeal w) hd]
          exact tsum_congr fun J => if_congr (avoids_mul_primeIdeal_iff P hw J) rfl rfl
      _ = ∑' J : (Ideal (𝓞 K))⁰,
            (if Avoids P J then A (primeIdeal w) * A J else (0 : ℂ)) :=
          tsum_congr fun J => if_congr Iff.rfl (hmul (primeIdeal w) J) rfl
      _ = A (primeIdeal w)
            * ∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A J else (0 : ℂ)) := by
          rw [← Summable.tsum_mul_left (A (primeIdeal w)) hf]
          exact tsum_congr fun J => by
            by_cases h : Avoids P J <;> simp [h]
  calc ∑' J : (Ideal (𝓞 K))⁰, (if Avoids (insert w P) J then A J else (0 : ℂ))
      = ∑' J : (Ideal (𝓞 K))⁰,
          ((if Avoids P J then A J else (0 : ℂ))
            - (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ))) :=
        tsum_congr hsplit
    _ = (∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A J else (0 : ℂ)))
          - ∑' J : (Ideal (𝓞 K))⁰,
              (if (w.asIdeal ∣ (J : Ideal (𝓞 K))) ∧ Avoids P J then A J else (0 : ℂ)) :=
        Summable.tsum_sub hf hg
    _ = (1 - A (primeIdeal w))
          * ∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A J else (0 : ℂ)) := by
        rw [hpeel]
        ring

/-- Removing the primes of a finite set from the weight multiplies the sum by the product of the
local factors over that set. -/
private theorem tsum_avoid_eq_prod {A : (Ideal (𝓞 K))⁰ → ℂ} (hA : Summable A)
    (hmul : ∀ I J : (Ideal (𝓞 K))⁰, A (I * J) = A I * A J)
    (P : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑' J : (Ideal (𝓞 K))⁰, (if Avoids P J then A J else (0 : ℂ))
      = (∏ v ∈ P, (1 - A (primeIdeal v))) * ∑' J : (Ideal (𝓞 K))⁰, A J := by
  induction P using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, one_mul]
      exact tsum_congr fun J => by simp [Avoids]
  | insert w P hw ih =>
      rw [tsum_avoid_insert hA hmul P hw, ih, Finset.prod_insert hw]
      ring

/-- The values of a character of the ideal class group have norm one. -/
private theorem norm_classGroup_apply_eq_one (χ₀ : ClassGroup (𝓞 K) →* ℂ) (C : ClassGroup (𝓞 K)) :
    ‖χ₀ C‖ = 1 := by
  have h1 : χ₀ C ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : ‖χ₀ C‖ ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hn0 : Fintype.card (ClassGroup (𝓞 K)) ≠ 0 := Fintype.card_ne_zero
  rcases lt_trichotomy ‖χ₀ C‖ 1 with h | h | h
  · have hlt : ‖χ₀ C‖ ^ Fintype.card (ClassGroup (𝓞 K)) < 1 :=
      pow_lt_one₀ (norm_nonneg _) h hn0
    rw [h2] at hlt
    exact absurd hlt (lt_irrefl 1)
  · exact h
  · have hlt : 1 < ‖χ₀ C‖ ^ Fintype.card (ClassGroup (𝓞 K)) := one_lt_pow₀ h hn0
    rw [h2] at hlt
    exact absurd hlt (lt_irrefl 1)

/-- The weight of the class-group `L`-series is summable on the convergence half-plane. -/
private theorem summable_wideWeight_of_re (χ₀ : ClassGroup (𝓞 K) →* ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (wideWeight χ₀ s) := by
  refine (summable_idealNorm_cpow_neg K hs).norm.of_norm_bounded fun J => ?_
  rw [wideWeight, norm_mul, norm_classGroup_apply_eq_one, one_mul]

/-- The class-group sum is the `L`-series over all nonzero integral ideals. -/
private theorem sum_classSum_eq_tsum (χ₀ : ClassGroup (𝓞 K) →* ℂ) {s : ℂ} (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s
      = ∑' J : (Ideal (𝓞 K))⁰, wideWeight χ₀ s J := by
  have hSumm : Summable (wideWeight χ₀ s) := summable_wideWeight_of_re χ₀ hs
  have hfiber : ∀ C : ClassGroup (𝓞 K),
      (∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}, wideWeight χ₀ s J)
        = χ₀ C * partialDedekindZeta K C s := by
    intro C
    rw [partialDedekindZeta, ← tsum_mul_left]
    exact tsum_congr fun J => by rw [wideWeight, J.2]
  have hSig : HasSum
      ((fun J : (Ideal (𝓞 K))⁰ => wideWeight χ₀ s J) ∘
        (Equiv.sigmaFiberEquiv (ClassGroup.mk0 : (Ideal (𝓞 K))⁰ → ClassGroup (𝓞 K))))
      (∑' J : (Ideal (𝓞 K))⁰, wideWeight χ₀ s J) :=
    (Equiv.sigmaFiberEquiv (ClassGroup.mk0 : (Ideal (𝓞 K))⁰ → ClassGroup (𝓞 K))).hasSum_iff.mpr
      hSumm.hasSum
  have hOuter : HasSum (fun C : ClassGroup (𝓞 K) => χ₀ C * partialDedekindZeta K C s)
      (∑' J : (Ideal (𝓞 K))⁰, wideWeight χ₀ s J) :=
    hSig.sigma fun C => by
      rw [← hfiber C]
      exact (hSumm.subtype _).hasSum
  exact (hasSum_fintype _).unique hOuter

/-- On a nonzero integral ideal not coprime to the modulus, `chiIdeal` vanishes. -/
private theorem chiIdeal_coeIdeal_of_not_coprime (J : (Ideal (𝓞 K))⁰)
    (hc : FractionalIdeal.mk0 K J ∉ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have hne : ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact mem_nonZeroDivisors_iff_ne_zero.mp J.2
  have hunit : Units.mk0 ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) hne
      = FractionalIdeal.mk0 K J :=
    Units.ext (by rw [Units.val_mk0, FractionalIdeal.coe_mk0])
  rw [chiIdeal, dite_eq_left hne, hunit, dite_eq_right hc]

/-- The character value on a nonzero integral ideal, read through the ideal class group. -/
private theorem chiIdeal_coeIdeal_eq (χ₀ : ClassGroup (𝓞 K) →* ℂ)
    (hχ₀ : ∀ (y : (FractionalIdeal (𝓞 K)⁰ K)ˣ), y ∈ coprimeToModulus K 𝔣 →
      chiIdeal K 𝔣 χ (y : FractionalIdeal (𝓞 K)⁰ K) = χ₀ (ClassGroup.mk K y))
    (J : (Ideal (𝓞 K))⁰) :
    chiIdeal K 𝔣 χ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      = if FractionalIdeal.mk0 K J ∈ coprimeToModulus K 𝔣 then χ₀ (ClassGroup.mk0 J)
        else (0 : ℂ) := by
  by_cases hc : FractionalIdeal.mk0 K J ∈ coprimeToModulus K 𝔣
  · rw [ite_eq_left hc]
    calc chiIdeal K 𝔣 χ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        = chiIdeal K 𝔣 χ
            ((FractionalIdeal.mk0 K J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by
          rw [FractionalIdeal.coe_mk0]
      _ = χ₀ (ClassGroup.mk K (FractionalIdeal.mk0 K J)) := hχ₀ _ hc
      _ = χ₀ (ClassGroup.mk0 J) := by rw [ClassGroup.mk_mk0]
  · rw [ite_eq_right hc]
    exact chiIdeal_coeIdeal_of_not_coprime J hc

/-- Coprimality of a nonzero integral ideal to the modulus is avoidance of the primes over the
modulus. -/
private theorem mem_coprimeToModulus_mk0 (h𝔣 : 𝔣 ≠ ⊥) (J : (Ideal (𝓞 K))⁰) :
    FractionalIdeal.mk0 K J ∈ coprimeToModulus K 𝔣 ↔ Avoids (modulusPrimes h𝔣) J := by
  rw [mem_coprimeToModulus_iff]
  constructor
  · intro h v hv
    rw [← count_coe_eq_zero_iff v J, ← FractionalIdeal.coe_mk0 K J]
    exact h v ((mem_modulusPrimes h𝔣).mp hv)
  · intro h v hv
    rw [FractionalIdeal.coe_mk0 K J, count_coe_eq_zero_iff]
    exact h v ((mem_modulusPrimes h𝔣).mpr hv)

/-- The ray class `L`-series is the class-group `L`-series with the primes over the modulus
removed. -/
private theorem rayClassLSeries_eq_tsum_avoid (χ₀ : ClassGroup (𝓞 K) →* ℂ)
    (hχ₀ : ∀ (y : (FractionalIdeal (𝓞 K)⁰ K)ˣ), y ∈ coprimeToModulus K 𝔣 →
      chiIdeal K 𝔣 χ (y : FractionalIdeal (𝓞 K)⁰ K) = χ₀ (ClassGroup.mk K y))
    (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    rayClassLSeries K 𝔣 χ s
      = ∑' J : (Ideal (𝓞 K))⁰,
          (if Avoids (modulusPrimes h𝔣) J then wideWeight χ₀ s J else (0 : ℂ)) := by
  rw [rayClassLSeries_eq_tsum_chiIdeal K 𝔣 χ h𝔣 hs]
  refine tsum_congr fun J => ?_
  rw [chiIdeal_coeIdeal_eq χ₀ hχ₀ J]
  by_cases hc : FractionalIdeal.mk0 K J ∈ coprimeToModulus K 𝔣
  · rw [ite_eq_left hc, ite_eq_left ((mem_coprimeToModulus_mk0 h𝔣 J).mp hc), wideWeight]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((mem_coprimeToModulus_mk0 h𝔣 J).mpr h)),
      zero_mul]

/-- The Euler factor over the modulus is the product of the local factors at the primes over the
modulus. -/
private theorem wideEulerFactor_eq_prod (χ₀ : ClassGroup (𝓞 K) →* ℂ) (h𝔣 : 𝔣 ≠ ⊥) (s : ℂ) :
    wideEulerFactor χ₀ h𝔣 s
      = ∏ v ∈ modulusPrimes (K := K) h𝔣, (1 - wideWeight χ₀ s (primeIdeal v)) :=
  rfl

end EulerFactorIdentity

/-- **The Euler-factor identity.** A character read through the ideal class group has an `L`-series that
is the finite Euler factor over the primes dividing `𝔣` times the class-group `L`-series: the product
`∏_{p | 𝔣} (1 - χ₀ p · (N p)^{-s})` comes from peeling the primes dividing `𝔣` out of the ideal sum, and
the remaining sum is the class-group `L`-series. With `exists_classCharacter_of_trivial_on_principal` this
is the whole of the row's `¬hpol` branch. -/
theorem rayClassLSeries_eq_eulerFactor_mul_classSum (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
    (χ₀ : ClassGroup (𝓞 K) →* ℂ)
    (hχ₀ : ∀ (y : (FractionalIdeal (𝓞 K)⁰ K)ˣ), y ∈ coprimeToModulus K 𝔣 →
      chiIdeal K 𝔣 χ (y : FractionalIdeal (𝓞 K)⁰ K) = χ₀ (ClassGroup.mk K y))
    (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    rayClassLSeries K 𝔣 χ s
      = wideEulerFactor χ₀ h𝔣 s
        * ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s := by
  calc rayClassLSeries K 𝔣 χ s
      = ∑' J : (Ideal (𝓞 K))⁰,
          (if Avoids (modulusPrimes h𝔣) J then wideWeight χ₀ s J else (0 : ℂ)) :=
        rayClassLSeries_eq_tsum_avoid χ₀ hχ₀ h𝔣 hs
    _ = (∏ v ∈ modulusPrimes (K := K) h𝔣, (1 - wideWeight χ₀ s (primeIdeal v)))
          * ∑' J : (Ideal (𝓞 K))⁰, wideWeight χ₀ s J :=
        tsum_avoid_eq_prod (summable_wideWeight_of_re χ₀ hs) (wideWeight_mul χ₀ s)
          (modulusPrimes h𝔣)
    _ = wideEulerFactor χ₀ h𝔣 s
          * ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s := by
        rw [wideEulerFactor_eq_prod, sum_classSum_eq_tsum χ₀ hs]
end NumberField

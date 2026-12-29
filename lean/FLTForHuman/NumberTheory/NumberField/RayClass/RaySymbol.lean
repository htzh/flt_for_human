/-
  The Ray symbol on the ideals of a number field, and its descent to the narrow ray class group.

  `𝔣` is an ideal of `𝓞 K`. An assignment `f` of a value in a commutative monoid `M` to every height-one
  prime extends to the fractional ideals by

    `raySymbol f I = ∏ᶠ v, f v ^ (count v I)`,

  a finitely supported product (`hasFiniteMulSupport_raySymbol_factors`), multiplicative in `I`
  (`raySymbol_mul`) and hence a monoid homomorphism on the ideal group (`raySymbolUnitsHom`). On the
  ideals coprime to `𝔣` it is `raySymbolHom 𝔣 f`, and it descends to a character of the narrow ray class
  group as soon as it kills the narrow ray subgroup:
  `raySymbolDescend f hkill : NarrowRayClassGroup K 𝔣 →* M`
  (`narrowRaySubgroupOf_le_ker_raySymbolHom`). Its value on a prime class is `f v`
  (`raySymbolDescend_primeClass`), which is what makes it computable.

  This module is the `Symbol`/`Packaging` part of the pin's `Def_NarrowRayClassGroup`; the group, its
  finiteness and the comparison with the ideal class group are in `RayClass/NarrowRayClassGroup.lean`.
  It is separated because it is a different mathematical role: that module is the *carrier*, this one is
  the *symbol* on it, and the symbol is what the norm residue character is built from
  (`RayClass/NormClassCharacter.lean`).

  Also carried here, because they are the two inclusions that place `raySet` among the ideals coprime to
  the modulus: `narrowRaySet_subset_raySet` and `raySet_subset_coprimeToModulus`, with
  `mem_narrowRaySet_iff` and `one_mem_narrowRaySet`.

  Source (pinned `aa2d8b3`, transcribed): the `Symbol` and `Packaging` sections of
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_NarrowRayClassGroup.lean>

  spec-pin: Definitions/Def_NarrowRayClassGroup.lean
-/
module

public import FLTForHuman.NumberTheory.NumberField.RayClass.NarrowRayClassGroup
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

set_option autoImplicit false
-- The pin declares `(K) [Field K] [NumberField K]` as section variables over the whole module, so the
-- two set lemmas carry an instance argument they do not use. Dropping it would change the signature
-- away from the pin's, so the linter is off for the pin's reason (the pin sets the same option).
set_option linter.unusedSectionVars false

open NumberField nonZeroDivisors IsDedekindDomain
open scoped Classical

noncomputable section

namespace NumberField.RayClass

variable (K : Type*) [Field K] [NumberField K]

section Sets

theorem mem_narrowRaySet_iff {𝔣 : Ideal (𝓞 K)} {I : (FractionalIdeal ((𝓞 K)⁰) K)ˣ} :
    I ∈ narrowRaySet K 𝔣 ↔ ∃ α : 𝓞 K, α ≠ 0 ∧ α - 1 ∈ 𝔣 ∧
      (∀ τ : K →+* ℝ, 0 < τ (algebraMap (𝓞 K) K α)) ∧
      (I : FractionalIdeal ((𝓞 K)⁰) K) =
        ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) :=
  Iff.rfl

theorem one_mem_narrowRaySet (𝔣 : Ideal (𝓞 K)) :
    (1 : (FractionalIdeal ((𝓞 K)⁰) K)ˣ) ∈ narrowRaySet K 𝔣 := by
  refine ⟨1, one_ne_zero, by simp, ?_, ?_⟩
  · intro τ
    rw [map_one, map_one]
    exact one_pos
  · rw [Units.val_one, Ideal.span_singleton_one, FractionalIdeal.coeIdeal_top]

theorem narrowRaySet_subset_raySet (𝔣 : Ideal (𝓞 K)) : narrowRaySet K 𝔣 ⊆ raySet K 𝔣 := by
  rintro I ⟨α, hα0, hα1, -, hI⟩
  exact ⟨α, hα0, hα1, hI⟩

theorem raySet_subset_coprimeToModulus (𝔣 : Ideal (𝓞 K)) :
    raySet K 𝔣 ⊆ (coprimeToModulus K 𝔣 : Set (FractionalIdeal ((𝓞 K)⁰) K)ˣ) := by
  rintro I ⟨α, hα0, hα1, hI⟩
  rw [SetLike.mem_coe, mem_coprimeToModulus_iff]
  intro v hv
  rw [hI]
  exact count_span_singleton_eq_zero_of_sub_one_mem K hα0 hα1 hv

end Sets

section Symbol

variable {M : Type*} [CommGroup M]

/-- The Ray symbol: the finitely supported product `∏ᶠ v, f v ^ (count v I)`. -/
def raySymbol (f : HeightOneSpectrum (𝓞 K) → M) (I : FractionalIdeal ((𝓞 K)⁰) K) : M :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), f v ^ FractionalIdeal.count K v I

theorem hasFiniteMulSupport_raySymbol_factors (f : HeightOneSpectrum (𝓞 K) → M)
    (I : FractionalIdeal ((𝓞 K)⁰) K) :
    Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) => f v ^ FractionalIdeal.count K v I) := by
  show (Function.mulSupport _).Finite
  refine (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)).subset ?_
  intro v hv
  simp only [Function.mem_mulSupport, ne_eq] at hv
  simp only [Set.mem_ofPred_eq]
  intro h
  exact hv (by rw [h, zpow_zero])

theorem raySymbol_mul (f : HeightOneSpectrum (𝓞 K) → M) {I J : FractionalIdeal ((𝓞 K)⁰) K}
    (hI : I ≠ 0) (hJ : J ≠ 0) :
    raySymbol K f (I * J) = raySymbol K f I * raySymbol K f J := by
  unfold raySymbol
  rw [← finprod_mul_distrib (hasFiniteMulSupport_raySymbol_factors K f I)
    (hasFiniteMulSupport_raySymbol_factors K f J)]
  refine finprod_congr fun v => ?_
  rw [FractionalIdeal.count_mul K v hI hJ, zpow_add]

/-- The Ray symbol as a monoid homomorphism on the group of fractional ideals. -/
def raySymbolUnitsHom (f : HeightOneSpectrum (𝓞 K) → M) : (FractionalIdeal ((𝓞 K)⁰) K)ˣ →* M where
  toFun I := raySymbol K f (I : FractionalIdeal ((𝓞 K)⁰) K)
  map_one' := by simp [raySymbol, FractionalIdeal.count_one]
  map_mul' I J := by
    simp only [Units.val_mul]
    exact raySymbol_mul K f I.ne_zero J.ne_zero

/-- The Ray symbol restricted to the ideals coprime to the modulus. -/
def raySymbolHom (𝔣 : Ideal (𝓞 K)) (f : HeightOneSpectrum (𝓞 K) → M) :
    ↥(coprimeToModulus K 𝔣) →* M :=
  (raySymbolUnitsHom K f).comp (coprimeToModulus K 𝔣).subtype

theorem raySymbolHom_apply (𝔣 : Ideal (𝓞 K)) (f : HeightOneSpectrum (𝓞 K) → M)
    (I : ↥(coprimeToModulus K 𝔣)) :
    raySymbolHom K 𝔣 f I =
      raySymbol K f ((I : (FractionalIdeal ((𝓞 K)⁰) K)ˣ) : FractionalIdeal ((𝓞 K)⁰) K) :=
  rfl

end Symbol

section Packaging

variable {M : Type*} [CommGroup M]

/-- The height-one prime `v` as a unit fractional ideal. -/
def primeUnit (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal ((𝓞 K)⁰) K)ˣ :=
  FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Submodule.zero_eq_bot]
    exact v.ne_bot)⟩

theorem primeUnit_val (v : HeightOneSpectrum (𝓞 K)) :
    ((primeUnit K v : (FractionalIdeal ((𝓞 K)⁰) K)ˣ) : FractionalIdeal ((𝓞 K)⁰) K) =
      (v.asIdeal : FractionalIdeal ((𝓞 K)⁰) K) :=
  FractionalIdeal.coe_mk0 K _

theorem primeUnit_mem_coprimeToModulus {𝔣 : Ideal (𝓞 K)} {v : HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ 𝔣) : primeUnit K v ∈ coprimeToModulus K 𝔣 := by
  rw [mem_coprimeToModulus_iff]
  intro w hw
  rw [primeUnit_val]
  exact FractionalIdeal.count_maximal_coprime K w (fun h => hv (h ▸ hw))

/-- The class of the height-one prime `v` in the narrow ray class group, for `v ∤ 𝔣`. -/
def primeClass (𝔣 : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) (hv : ¬ v.asIdeal ∣ 𝔣) :
    NarrowRayClassGroup K 𝔣 :=
  NarrowRayClassGroup.mk K 𝔣 ⟨primeUnit K v, primeUnit_mem_coprimeToModulus K hv⟩

theorem raySymbol_primeUnit (f : HeightOneSpectrum (𝓞 K) → M) (v : HeightOneSpectrum (𝓞 K)) :
    raySymbol K f ((primeUnit K v : (FractionalIdeal ((𝓞 K)⁰) K)ˣ) :
      FractionalIdeal ((𝓞 K)⁰) K) = f v := by
  rw [primeUnit_val, raySymbol, finprod_eq_single _ v]
  · rw [FractionalIdeal.count_self, zpow_one]
  · intro w hw
    rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hw), zpow_zero]

theorem raySymbolHom_prime (𝔣 : Ideal (𝓞 K)) (f : HeightOneSpectrum (𝓞 K) → M)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔣) :
    raySymbolHom K 𝔣 f ⟨primeUnit K v, primeUnit_mem_coprimeToModulus K hv⟩ = f v := by
  rw [raySymbolHom_apply]
  exact raySymbol_primeUnit K f v

theorem narrowRaySubgroupOf_le_ker_raySymbolHom {𝔣 : Ideal (𝓞 K)}
    (f : HeightOneSpectrum (𝓞 K) → M)
    (hkill : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔣 →
      (∀ τ : K →+* ℝ, 0 < τ (algebraMap (𝓞 K) K α)) →
      raySymbol K f ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) = 1) :
    (narrowRaySubgroup K 𝔣).subgroupOf (coprimeToModulus K 𝔣) ≤ (raySymbolHom K 𝔣 f).ker := by
  intro y hy
  rw [Subgroup.mem_subgroupOf] at hy
  rw [MonoidHom.mem_ker, raySymbolHom_apply]
  have hle : narrowRaySubgroup K 𝔣 ≤ (raySymbolUnitsHom K f).ker := by
    rw [narrowRaySubgroup, Subgroup.closure_le]
    rintro I ⟨α, hα0, hα1, hpos, hI⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    show raySymbol K f (I : FractionalIdeal ((𝓞 K)⁰) K) = 1
    rw [hI]
    exact hkill α hα0 hα1 hpos
  exact MonoidHom.mem_ker.mp (hle hy)

/-- The Ray symbol descended to the narrow ray class group. -/
def raySymbolDescend {𝔣 : Ideal (𝓞 K)} (f : HeightOneSpectrum (𝓞 K) → M)
    (hkill : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔣 →
      (∀ τ : K →+* ℝ, 0 < τ (algebraMap (𝓞 K) K α)) →
      raySymbol K f ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) = 1) :
    NarrowRayClassGroup K 𝔣 →* M :=
  QuotientGroup.lift ((narrowRaySubgroup K 𝔣).subgroupOf (coprimeToModulus K 𝔣))
    (raySymbolHom K 𝔣 f) (narrowRaySubgroupOf_le_ker_raySymbolHom K f hkill)

theorem raySymbolDescend_mk {𝔣 : Ideal (𝓞 K)} (f : HeightOneSpectrum (𝓞 K) → M)
    (hkill : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔣 →
      (∀ τ : K →+* ℝ, 0 < τ (algebraMap (𝓞 K) K α)) →
      raySymbol K f ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) = 1)
    (y : ↥(coprimeToModulus K 𝔣)) :
    raySymbolDescend K f hkill (NarrowRayClassGroup.mk K 𝔣 y) = raySymbolHom K 𝔣 f y := by
  rw [NarrowRayClassGroup.mk, QuotientGroup.mk'_apply]
  exact QuotientGroup.lift_mk' _ (narrowRaySubgroupOf_le_ker_raySymbolHom K f hkill) y

theorem raySymbolDescend_primeClass {𝔣 : Ideal (𝓞 K)} (f : HeightOneSpectrum (𝓞 K) → M)
    (hkill : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔣 →
      (∀ τ : K →+* ℝ, 0 < τ (algebraMap (𝓞 K) K α)) →
      raySymbol K f ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) = 1)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔣) :
    raySymbolDescend K f hkill (primeClass K 𝔣 v hv) = f v := by
  rw [primeClass, raySymbolDescend_mk]
  exact raySymbolHom_prime K 𝔣 f hv

/-- The Ray symbol as a homomorphism on the nonzero integral ideals. -/
def raySymbolIdealHom (f : HeightOneSpectrum (𝓞 K) → M) : ↥(Ideal (𝓞 K))⁰ →* M :=
  (raySymbolUnitsHom K f).comp (FractionalIdeal.mk0 K)

theorem raySymbolIdealHom_apply (f : HeightOneSpectrum (𝓞 K) → M) (I : ↥(Ideal (𝓞 K))⁰) :
    raySymbolIdealHom K f I =
      raySymbol K f ((I : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) := by
  rw [raySymbolIdealHom, MonoidHom.comp_apply]
  show raySymbol K f ((FractionalIdeal.mk0 K I : (FractionalIdeal ((𝓞 K)⁰) K)ˣ) :
    FractionalIdeal ((𝓞 K)⁰) K) = _
  rw [FractionalIdeal.coe_mk0]

end Packaging

end NumberField.RayClass

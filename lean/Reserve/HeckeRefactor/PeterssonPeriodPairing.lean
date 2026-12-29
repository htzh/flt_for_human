/-
  The Petersson functional on the `Γ`-fundamental set, and the real period structure.

  `pet Γ k g` is the Petersson product of two weight-two cusp forms integrated over the
  `Γ`-fundamental set `gammaFundamentalSet Γ`, i.e. the functional of `g` that the pairing row
  `ModularCurve.petersson_mem_periodLatticeOf_iff_re_periodOf_int` asks to be a `ℤ`-combination of
  periods. This module hosts the half of that row that does not rest on the boundary tiling:

  * `measurableSet_gammaFundamentalSet` — the fundamental set is measurable, so `pet` is a genuine
    set integral;
  * `pet_conj` — `pet` is conjugate-symmetric (`petersson` is, pointwise);
  * `eq_of_pet_eq` — `pet` separates points: `k ↦ pet Γ k ·` is injective, by the Riesz
    representation `exists_cuspForm_petersson_eq_of_finiteIndex` and `pet_conj`;
  * `exists_cuspForm_re_period_eq` — every `ℝ`-valued parabolic hom on `Γ` is `re ∘ periodOf` of a
    weight-two cusp form. The real period map `f ↦ (γ ↦ (periodOf Γ γ f).re)` is injective
    (`eq_zero_of_forall_re_periodOf_eq_zero`) and both sides have the same `ℝ`-dimension, the rank
    bound `finrank_parabolicHoms_real_le` supplying the inequality against `2 · dim_ℂ S₂(Γ)`;
  * `period_mul_and_parabolic` — the periods are additive and vanish on parabolic elements, the
    two facts about `periodOf` that the pairing row consumes of `Γ` itself.

  **What is deliberately not here.** The pin's pairing theorem and its engine, `bilRe`,
  `bilRe_int` and `solution`, together with the `Γ_H` transport `neg_one_zpow_eq_or`,
  `mem_or_neg_mem_of_mem_sup`, `transport`, are not provable from the present tree: `bilRe`
  unfolds `I * pet Γ k g` along the boundary of the fundamental set, and every row of that
  unfolding is unported — the pin's `integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral`
  (693 lines), `sum_periodOf_mul_edgeIntegral_eq_zero` (596), `exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom`
  (810) and `exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf` (1052), which rest in
  turn on `gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add` (267) and
  `Gamma0FundamentalSet.integral_gammaFundamentalSet_eq_finsum_integral_fd` (80): six rows, about
  3 500 pin lines, none of them importable. The `Γ_H` transport additionally needs
  `exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf`, also unported. The
  definitional layer those rows carry (`gT`, `gS`, `Gp`, `ray`, `arc`, `PD`, `PDZ`, `PD_add`,
  `PD_zero`, `PD_neg`, `PD_congr`, `PDZ_add`, `PDZ_zero`, `PDZ_neg`, `sum_half_split`, `bilRe`,
  `bilRe_int`) is therefore deferred rather than landed as a stub: its only theorem is `bilRe`.

  References (public mirror, pinned):
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int.lean>,
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH.lean>
  spec-pin: P2M/Sol/S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int.lean
  spec-pin: P2M/Sol/S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH.lean
-/
module

public import FLTForHuman.AutomorphicForm.UpperHalfPlane.Gamma0FundamentalSet
public import Reserve.ModularCurve.Analytic.PeterssonPairing
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.Period.PeriodLatticeRank
public import Mathlib.NumberTheory.Modular

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups ComplexConjugate

open MeasureTheory UpperHalfPlane

namespace ModularCurve

open ModularCurve.Period

section ParabolicPeriods

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-- The periods of a weight-two cusp form are additive in `Γ` and vanish on the parabolic
elements: `periodOf Γ` is a parabolic hom. -/
theorem period_mul_and_parabolic :
    (∀ γ δ : Γ, ModularCurve.periodOf Γ (γ * δ) =
      ModularCurve.periodOf Γ γ + ModularCurve.periodOf Γ δ) ∧
      ∀ γ : Γ, ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 →
        ModularCurve.periodOf Γ γ = 0 := by
  obtain ⟨Φ, hΦpar, hΦ⟩ := PeriodRealStructureOf.exists_isParabolicHom_apply_eq_periodOf Γ
  refine ⟨fun γ δ => ?_, fun γ hγ => ?_⟩
  · rw [← hΦ, ← hΦ, ← hΦ, ofMul_mul, map_add]
  · rw [← hΦ]
    exact hΦpar γ hγ

end ParabolicPeriods

section RealPeriods

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
  (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)

local notation "V" => CuspForm Γ 2

include hΓ in
/-- **The real periods reproduce every parabolic hom.** For a congruence subgroup `Γ`, every
`ℝ`-valued parabolic hom on `Additive Γ` is the real part of the periods of a weight-two cusp
form. -/
theorem exists_cuspForm_re_period_eq (φ : Additive Γ →+ ℝ) (hφ : IsParabolicHom Γ φ) :
    ∃ f : V, ∀ γ : Γ, (ModularCurve.periodOf Γ γ f).re = φ (Additive.ofMul γ) := by
  classical
  have : FiniteDimensional ℂ V :=
    CuspForm.finiteDimensional_of_isArithmetic
      ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 2
  obtain ⟨Φ, hΦpar, hΦ⟩ := PeriodRealStructureOf.exists_isParabolicHom_apply_eq_periodOf Γ

  let reΦ : V → Additive Γ →+ ℝ := fun f =>
    { toFun := fun x => (Φ x f).re
      map_zero' := by simp only [map_zero, LinearMap.zero_apply, Complex.zero_re]
      map_add' := fun x y => by
        simp only [map_add, LinearMap.add_apply, Complex.add_re] }
  have hreΦ : ∀ (f : V) (x : Additive Γ), reΦ f x = (Φ x f).re := fun _ _ => rfl
  have hreΦpar : ∀ f, IsParabolicHom Γ (reΦ f) := by
    intro f γ hγ
    rw [hreΦ, hΦpar γ hγ, LinearMap.zero_apply, Complex.zero_re]

  let Ψ : V →ₗ[ℝ] parabolicHoms ℝ Γ ℝ :=
    { toFun := fun f => ⟨reΦ f, hreΦpar f⟩
      map_add' := fun f g => by
        refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
        simp only [Submodule.coe_add, AddMonoidHom.add_apply, hreΦ, map_add, Complex.add_re]
      map_smul' := fun r f => by
        refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
        have hmul : Φ x (r • f) = (r : ℂ) * Φ x f := by
          rw [show r • f = (r : ℂ) • f from rfl, map_smul, smul_eq_mul]
        simp only [Submodule.coe_smul, AddMonoidHom.smul_apply, hreΦ, hmul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul,
          RingHom.id_apply] }
  have hΨ : ∀ (f : V) (γ : Γ),
      ((Ψ f : parabolicHoms ℝ Γ ℝ) : Additive Γ →+ ℝ) (Additive.ofMul γ) =
        (ModularCurve.periodOf Γ γ f).re := by
    intro f γ
    change reΦ f (Additive.ofMul γ) = _
    rw [hreΦ, hΦ]

  have hinj : Function.Injective Ψ := by
    intro f g hfg
    have hfg' : ∀ γ : Γ,
        (ModularCurve.periodOf Γ γ f).re = (ModularCurve.periodOf Γ γ g).re := by
      intro γ
      have h := congrArg (fun ψ : parabolicHoms ℝ Γ ℝ =>
        (ψ : Additive Γ →+ ℝ) (Additive.ofMul γ)) hfg
      simpa only [hΨ] using h
    have hzero : f - g = 0 := by
      refine eq_zero_of_forall_re_periodOf_eq_zero Γ (f - g) fun γ => ?_
      rw [map_sub, Complex.sub_re, hfg' γ, sub_self]
    exact sub_eq_zero.mp hzero

  obtain ⟨hfinPar, hrankPar⟩ := PeriodRealStructureOf.finrank_parabolicHoms_real_le Γ hΓ
  have : Module.Finite ℝ (parabolicHoms ℝ Γ ℝ) := hfinPar
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (parabolicHoms ℝ Γ ℝ) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
    refine le_trans hrankPar ?_
    exact le_of_eq (finrank_real_of_complex V).symm
  have hsurj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

  obtain ⟨f, hf⟩ := hsurj ⟨φ, hφ⟩
  exact ⟨f, fun γ => by rw [← hΨ f γ, hf]⟩

end RealPeriods

section Pairing

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

local notation "V" => CuspForm Γ 2

/-- The Petersson product of two weight-two cusp forms, integrated over the `Γ`-fundamental
set: the functional of `g` that the pairing row asks to lie in the period lattice. -/
noncomputable def pet (k g : V) : ℂ :=
  ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
    UpperHalfPlane.petersson 2 k g τ

/-- The `Γ`-fundamental set is measurable: it is the countable union of the `𝒟`-translates by the
inverse coset representatives. -/
theorem measurableSet_gammaFundamentalSet :
    MeasurableSet (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ) :=
  MeasurableSet.iUnion fun q => (ModularGroup.isClosed_fd.smul (Quotient.out q)⁻¹).measurableSet

/-- `pet` is conjugate-symmetric, as `petersson` is pointwise. -/
theorem pet_conj (k g : V) : pet Γ g k = conj (pet Γ k g) := by
  rw [pet, pet, ← integral_conj]
  refine setIntegral_congr_fun (measurableSet_gammaFundamentalSet Γ) fun τ _ => ?_
  simp only [UpperHalfPlane.petersson, map_mul, Complex.conj_conj, zpow_ofNat]
  rw [show conj (((τ : ℍ).im : ℂ) ^ 2) = ((τ : ℍ).im : ℂ) ^ 2 by
    rw [map_pow, Complex.conj_ofReal]]
  ring

/-- **`pet` separates points.** If the Petersson products of `k` and `f` against every cusp form
agree, then `k = f`; the proof is the Riesz representation of an arbitrary functional as
`g ↦ I * pet Γ h g` together with `pet_conj`. -/
theorem eq_of_pet_eq (k f : V) (h : ∀ g : V, pet Γ k g = pet Γ f g) : k = f := by
  have : FiniteDimensional ℂ V :=
    CuspForm.finiteDimensional_of_isArithmetic
      ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 2
  have h' : ∀ g : V, pet Γ g k = pet Γ g f := fun g => by
    rw [pet_conj, pet_conj Γ f, h g]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  obtain ⟨hℓ, hhℓ⟩ := exists_cuspForm_petersson_eq_of_finiteIndex Γ ℓ
  rw [map_sub, ← hhℓ k, ← hhℓ f, sub_eq_zero]
  change Complex.I * pet Γ hℓ k = Complex.I * pet Γ hℓ f
  rw [h']

end Pairing

end ModularCurve

end

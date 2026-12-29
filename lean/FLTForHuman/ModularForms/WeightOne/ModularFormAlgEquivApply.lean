/-
  The `q`-expansion action of `Gal(ℚ(ζ_N)/ℚ)` on modular forms of level `Γ₁(N)`.

    The modular-form companion of `CuspForm.exists_gamma1_qCoeff_eq_algEquiv_apply[_of_even]`
    (`ModularForms/WeightOne/Gamma1Basis.lean`): for a modular form `f` of level `Γ₁(N)` and weight `k`
    whose `q`-coefficients all lie in the cyclotomic field `K = ℚ(ζ_N)`, every `ℚ`-automorphism `σ` of
    `K` is realised by another modular form `f'` of the same level and weight whose `q`-coefficients are
    `σ` applied to those of `f`.  The all-weights statement reduces to the even-weight one by
    multiplying with powers of `E₄` and `E₆`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply_of_even.lean` and `P2M/Sol/S_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply_of_even.lean`.
  `Theorems/Thm_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply.lean` and `P2M/Sol/S_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply.lean`.

  ## Port deltas

  * The pin's `CuspForm` column (`CuspForm.exists_gamma1_qCoeff_eq_algEquiv_apply[_of_even]`,
    `P2M/Sol/S_CuspForm_…`, ported in `Gamma1Basis.lean:2617-3600`) is the twin: the two pin columns
    are identical modulo `CuspForm ↔ ModularForm`, `IsZeroAtImInfty ↔ IsBoundedAtImInfty`,
    `zero_at_cusps' ↔ bdd_at_cusps'` and `f.mulModularForm g ↔ f.mul g` (measured: a normalised diff of
    the two pin `S_` files leaves only the namespace name and one hypothesis projection).  The engines
    below therefore transcribe the pin's `ModularForm` files, with the port's v4.34 adaptations of the
    cuspidal twin carried over (`FunLike.coe_zero_iff`, `ite_true`/`ite_false`, …).
  * The pin hoists `τ ↦ f τ * (E₄ τ ^ a * E₆ τ ^ b) / Δ τ ^ m` and its API to the file-level
    `WLightS11` prelude in the port; here they are declared at the pin's own place, inside the engine
    namespace, since the prelude's copies are `private` to `Gamma1Basis`.
  * `exists_Ek_ne_zero` (pin :627) takes the port's `WLightS11.exists_Efun_ne_zero` proof, and
    `qExpansion_coeff_unique'` (pin :189) is mathlib's `UpperHalfPlane.qExpansion_coeff_unique`.

  spec-pin: Theorems/Thm_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply_of_even.lean
  spec-pin: P2M/Sol/S_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply_of_even.lean
  spec-pin: Theorems/Thm_ModularForm_exists_gamma1_frickeRational_sigmaTransport.lean
  spec-pin: P2M/Sol/S_ModularForm_exists_gamma1_frickeRational_sigmaTransport.lean
  spec-pin: Theorems/Thm_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply.lean
  spec-pin: P2M/Sol/S_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply.lean
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import FLTForHuman.ModularForms.WeightOne.Gamma1Basis
public import FLTForHuman.ModularForms.WeightOne.ModularFormMulE4E6
public import FLTForHuman.ModularForms.QExpansionCoeff
public import FLTForHuman.ModularForms.DiscPow

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal ENNReal ModularForm MatrixGroups

noncomputable section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function Filter
open scoped Real Manifold MatrixGroups ModularForm Topology
open WLight X1DiamondRational UpperHalfPlaneAux

local notation "Δ" => ModularForm.discriminant
local notation "Γ₁ℝ" M => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

namespace AlgEquivApplyPrelude

/-! ### The port's `WLightS11` prelude, `private` (the pin's `ModularForm` column stands on it) -/

private theorem disc_ne_zero (τ : ℍ) : Δ τ ≠ 0 := discriminant_ne_zero τ

private theorem mdifferentiable_E₄ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := E₄.holo'

private theorem mdifferentiable_E₆ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₆ : ℍ → ℂ) := E₆.holo'

private theorem exists_E₄_ne_zero : ∃ τ : ℍ, E₄ τ ≠ 0 := by
  by_contra h
  push Not at h
  have : (E₄ : ModularForm 𝒮ℒ 4) = 0 := DFunLike.ext _ _ fun τ => by simpa using h τ
  exact EisensteinSeries.E_ne_zero (by norm_num) ⟨2, rfl⟩ this

private theorem exists_E₆_ne_zero : ∃ τ : ℍ, E₆ τ ≠ 0 := by
  by_contra h
  push Not at h
  have : (E₆ : ModularForm 𝒮ℒ 6) = 0 := DFunLike.ext _ _ fun τ => by simpa using h τ
  exact EisensteinSeries.E_ne_zero (by norm_num) ⟨3, rfl⟩ this

private theorem exists_Efun_ne_zero (a b : ℕ) : ∃ τ : ℍ, E₄ τ ^ a * E₆ τ ^ b ≠ 0 := by
  obtain ⟨τ₄, h₄⟩ := exists_E₄_ne_zero
  by_contra h
  push Not at h
  have hprod : ∀ τ : ℍ, E₄ τ = 0 ∨ E₆ τ = 0 := fun τ =>
    (mul_eq_zero.1 (h τ)).imp eq_zero_of_pow_eq_zero eq_zero_of_pow_eq_zero
  have hmul : ∀ τ : ℍ, E₆ τ * E₄ τ = 0 := fun τ => by
    rcases hprod τ with h0 | h0 <;> simp [h0]
  have := eq_zero_of_mul_eq_zero mdifferentiable_E₆ mdifferentiable_E₄ hmul h₄
  obtain ⟨τ₆, h₆⟩ := exists_E₆_ne_zero
  exact h₆ (by simpa using congrFun this τ₆)

theorem tendsto_E {k : ℕ} (hk3 : 3 ≤ k) (hk2 : Even k) :
    Tendsto (⇑(ModularForm.E hk3) : ℍ → ℂ) atImInfty (𝓝 1) := by
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.E hk3) one_pos
    one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E hk3) one_mem_strictPeriods_SL
  have hval : cuspFunction 1 (⇑(ModularForm.E hk3)) 0 = 1 := by
    have h0 := qExpansion_coeff (⇑(ModularForm.E hk3)) (h := (1 : ℝ)) 0
    rw [EisensteinSeries.E_qExpansion_coeff_zero hk3 hk2] at h0
    simpa using h0.symm
  have := (hanal.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)
  simpa [hval] using this

theorem tendsto_E₄ : Tendsto (⇑E₄ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E (by norm_num) ⟨2, rfl⟩

theorem tendsto_E₆ : Tendsto (⇑E₆ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E (by norm_num) ⟨3, rfl⟩

theorem bdd_of_mul_tendsto_one {h e : ℍ → ℂ} (hhe : IsBoundedAtImInfty (h * e))
    (he : Tendsto e atImInfty (𝓝 1)) : IsBoundedAtImInfty h := by
  have hne : ∀ᶠ τ in atImInfty, e τ ≠ 0 := he.eventually_ne one_ne_zero
  have hinv : Tendsto (fun τ => (e τ)⁻¹) atImInfty (𝓝 1) := by simpa using he.inv₀ one_ne_zero
  have hb : IsBoundedAtImInfty ((h * e) * fun τ => (e τ)⁻¹) := hhe.mul (hinv.isBigO_one ℝ)
  refine (hb.congr' ?_ EventuallyEq.rfl)
  filter_upwards [hne] with τ hτ
  simp only [Pi.mul_apply]
  field_simp

theorem bdd_pow {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (n : ℕ) : IsBoundedAtImInfty (f ^ n) := by
  induction n with
  | zero => (simp only [pow_zero]; exact Filter.const_boundedAtFilter atImInfty (1 : ℂ))
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private theorem mem_SL (A : SL(2, ℤ)) : (A : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨A, rfl⟩

private theorem E₄_smul (A : SL(2, ℤ)) (τ : ℍ) :
    E₄ (A • τ) = denom (A : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ := by
  have := SlashInvariantForm.slash_action_eqn'' E₄ (Γ := 𝒮ℒ) (γ := (A : GL (Fin 2) ℝ)) (mem_SL A) τ
  rw [← ModularGroup.sl_moeb] at this
  exact_mod_cast this

private theorem disc_smul (A : SL(2, ℤ)) (τ : ℍ) :
    Δ (A • τ) = denom (A : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * Δ τ := by
  have := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (Γ := 𝒮ℒ)
    (γ := (A : GL (Fin 2) ℝ)) (mem_SL A) τ
  rw [CuspForm.coe_discriminant, ← ModularGroup.sl_moeb] at this
  exact this

private theorem mdifferentiable_inv {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (h0 : ∀ τ : ℍ, g τ ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => (g τ)⁻¹) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 := UpperHalfPlane.mdifferentiable_iff.1 hg
  exact (h1.inv fun z _ => h0 _).congr fun z _ => by simp [comp_apply]

private theorem mdifferentiable_div_disc_pow {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (r : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => g τ / Δ τ ^ r) := by
  have := hg.mul (mdifferentiable_inv (mdifferentiable_disc.pow r) fun τ => pow_ne_zero _ (disc_ne_zero τ))
  exact this

private abbrev Idx (N : ℕ) : Type := Option {v : Fin 2 → ZMod N // v ≠ 0}

def diagonalScale {N : ℕ} (s : ℕ) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N := ![v 0, (s : ZMod N) * v 1]

private def redN {N : ℕ} (γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (γ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod N)

private def vm {N : ℕ} (γ : SL(2, ℤ)) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N := Matrix.vecMul v (redN γ)

private theorem redN_eq {N : ℕ} (γ : SL(2, ℤ)) :
    redN (N := N) γ = (Int.castRingHom (ZMod N)).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) := rfl

private theorem redN_mul {N : ℕ} (γ γ' : SL(2, ℤ)) : redN (N := N) (γ * γ') = redN γ * redN γ' := by
  rw [redN_eq, redN_eq, redN_eq, Matrix.SpecialLinearGroup.coe_mul, map_mul]

private theorem redN_one {N : ℕ} : redN (N := N) 1 = 1 := by
  rw [redN, Matrix.SpecialLinearGroup.coe_one]; simp

private theorem vm_mul {N : ℕ} (γ γ' : SL(2, ℤ)) (v : Fin 2 → ZMod N) : vm (γ * γ') v = vm γ' (vm γ v) := by
  simp only [vm, redN_mul, Matrix.vecMul_vecMul]

private theorem vm_one {N : ℕ} (v : Fin 2 → ZMod N) : vm (N := N) 1 v = v := by simp [vm, redN_one]

private theorem vm_ne_zero {N : ℕ} (γ : SL(2, ℤ)) {v : Fin 2 → ZMod N} (hv : v ≠ 0) : vm γ v ≠ 0 := by
  intro h
  apply hv
  have : vm γ⁻¹ (vm γ v) = v := by rw [← vm_mul, mul_inv_cancel, vm_one]
  rw [← this, h, vm, Matrix.zero_vecMul]

private def idxMap {N : ℕ} (α : SL(2, ℤ)) : Idx N → Idx N :=
  fun o => o.map fun v => ⟨vm α v.1, vm_ne_zero α v.2⟩

private def cw (G : ℍ → ℂ) (α : SL(2, ℤ)) : ℍ → ℂ := fun τ => G (α • τ)

private theorem cw_apply (G : ℍ → ℂ) (α : SL(2, ℤ)) (τ : ℍ) : cw G α τ = G (α • τ) := rfl

private theorem cw_mul (G : ℍ → ℂ) (α β : SL(2, ℤ)) : cw G (α * β) = cw (cw G α) β := by
  funext τ; simp [cw, mul_smul]

private theorem cw_one (G : ℍ → ℂ) : cw G 1 = G := by funext τ; simp [cw]

private theorem cw_eq_slash (G : ℍ → ℂ) (α : SL(2, ℤ)) : cw G α = G ∣[(0 : ℤ)] α := by
  funext τ
  rw [ModularForm.SL_slash_apply, cw_apply, neg_zero, zpow_zero, mul_one]

private theorem mdifferentiable_cw {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (α : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cw G α) := by
  rw [cw_eq_slash, ModularForm.SL_slash]; exact hG.slash _ _

private def cwAlgHom (α : SL(2, ℤ)) : (ℍ → ℂ) →ₐ[ℂ] (ℍ → ℂ) where
  toFun G := cw G α
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem cw_mul_fun (G G' : ℍ → ℂ) (α : SL(2, ℤ)) : cw (G * G') α = cw G α * cw G' α := rfl

private theorem cw_aeval {ι : Type} (g : ι → ℍ → ℂ) (R : MvPolynomial ι ℂ) (α : SL(2, ℤ)) :
    cw (MvPolynomial.aeval g R) α = MvPolynomial.aeval (fun i => cw (g i) α) R := by
  have := MvPolynomial.comp_aeval g (cwAlgHom α)
  exact congrArg (fun F => F R) this

private theorem fricke_eq {N : ℕ} (L : ℍ → PeriodPair) (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ) :
    fricke = fun (a : Fin 2 → ZMod N) (τ : ℍ) =>
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 *
        (((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
          PeriodPair.weierstrassP (L τ) ((((a 0).val : ℂ) * (τ : ℂ) + ((a 1).val : ℂ)) / (N : ℂ))) := by
  funext a τ; rw [hfricke, hW]

private theorem fricke_smul {N : ℕ} [NeZero N] (L : ℍ → PeriodPair) (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
    (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ)
    (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) : fricke v (γ • τ) = fricke (vm γ v) τ := by
  have pkg := WLight.frickeFunction_modularity_package N L hL
  rw [← fricke_eq L W hW fricke hfricke] at pkg
  exact pkg.1 v γ τ

private theorem mdifferentiable_fricke {N : ℕ} [NeZero N] (L : ℍ → PeriodPair)
    (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
    (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ)
    {v : Fin 2 → ZMod N} (hv : v ≠ 0) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v) := by
  have pkg := WLight.frickeFunction_modularity_package N L hL
  rw [← fricke_eq L W hW fricke hfricke] at pkg
  exact pkg.2.2.1 v hv

private theorem mdifferentiable_jf (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
  have : jf = fun τ => E₄ τ ^ 3 / Δ τ := funext hjf
  rw [this]
  intro τ
  exact ((E₄.holo' τ).pow 3).div (mdifferentiable_disc τ) (discriminant_ne_zero τ)

private theorem jf_smul (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) (α : SL(2, ℤ)) (τ : ℍ) :
    jf (α • τ) = jf τ := by
  have hd : denom (α : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ τ
  have hΔ : Δ τ ≠ 0 := discriminant_ne_zero τ
  rw [hjf, hjf, disc_smul, E₄_smul]
  field_simp

private theorem E₄_cube_eq (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) (τ : ℍ) :
    E₄ τ ^ 3 = jf τ * Δ τ := by
  rw [hjf]; field_simp [disc_ne_zero τ]

private theorem E₆_sq_eq (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) (τ : ℍ) :
    E₆ τ ^ 2 = (jf τ - 1728) * Δ τ := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq τ
  rw [hjf, sub_mul, div_mul_cancel₀ _ (disc_ne_zero τ)]
  linear_combination (1728 : ℂ) * h

private theorem exists_jf_ne_zero (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    ∃ τ : ℍ, jf τ ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_E₄_ne_zero
  exact ⟨τ, fun h => pow_ne_zero 3 hτ (by rw [E₄_cube_eq jf hjf, h, zero_mul])⟩

private theorem exists_jf_sub_ne_zero (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    ∃ τ : ℍ, jf τ - 1728 ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_E₆_ne_zero
  exact ⟨τ, fun h => pow_ne_zero 2 hτ (by rw [E₆_sq_eq jf hjf, h, zero_mul])⟩

/-! ### The pin's `WLight.isBoundedAtImInfty_iff_qExpansion_coeff_lt` (a residual: the port
holds only the cuspidal twin `WLight.isZeroAtImInfty_mul_disc_iff_qExpansion_coeff_le`), `private` -/

section BoundedCoeffCriterion

variable {N : ℕ}

private theorem analyticAt_cuspFunction_zero_of_local [NeZero N] {g : ℍ → ℂ}
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hper : Periodic (g ∘ ofComplex) N) (hbd : IsBoundedAtImInfty g) :
    AnalyticAt ℂ (cuspFunction N g) 0 :=
  analyticAt_cuspFunction_zero (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) hper hhol hbd

private theorem coeff_eq_zero_of_isBoundedAtImInfty_local [NeZero N] {F : ℍ → ℂ} {M : ℕ}
    (hFhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hFper : Periodic (F ∘ ofComplex) N) (hFbd : IsBoundedAtImInfty F) :
    ∀ n < N * M, (qExpansion N (F * Δ ^ M)).coeff n = 0 := by
  intro n hn
  have hshape : (F * Δ ^ M : ℍ → ℂ) = F * (⇑CuspForm.discriminant : ℍ → ℂ) ^ M := rfl
  rw [hshape]
  rw [qExpansion_mul (analyticAt_cuspFunction_zero_of_local hFhol hFper hFbd)
    (analyticAt_cuspFunction_zero_of_local (mdiff_discPow M)
      (periodic_discPow_comp_ofComplex M N) (isBoundedAtImInfty_discPow M)),
    PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [WLightCusp.qExpansion_discPow_coeff_eq_zero_of_lt M (show j < N * M by omega), mul_zero]

private theorem isBoundedAtImInfty_of_coeff_lt (hN : N ≠ 0) {F : ℍ → ℂ} {M : ℕ}
    (hfhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F * Δ ^ M))
    (hfper : Periodic ((F * Δ ^ M) ∘ ofComplex) N)
    (hfbd : IsBoundedAtImInfty (F * Δ ^ M))
    (hcoeff : ∀ n < N * M, (qExpansion N (F * Δ ^ M)).coeff n = 0) :
    IsBoundedAtImInfty F := by
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0; simpa using hfbd
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNM : N * M - 1 + 1 = N * M :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hN) hMpos)
  have hGO : (F * Δ ^ M) =O[atImInfty]
      fun τ : ℍ => (Periodic.qParam (N : ℝ) (τ : ℂ)) ^ (N * M - 1 + 1) :=
    WLightCusp.isBigO_qParam_pow_of_qExpansion_coeff_eq_zero hN' hfper hfhol hfbd
      fun n hn => hcoeff n (by omega)
  rw [hNM] at hGO
  have hGO' : (F * Δ ^ M) =O[atImInfty] (fun τ : ℍ => (Δ τ : ℂ) ^ M) :=
    hGO.trans (WLightCusp.qParam_pow_isBigO_discPow hN M)
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨c, hc⟩ := hGO'.bound
  rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem] at hc
  obtain ⟨A, hA⟩ := hc
  refine ⟨c, A, fun τ hτ => ?_⟩
  have hpos : (0 : ℝ) < ‖(Δ τ : ℂ) ^ M‖ := by
    rw [norm_pow]; exact pow_pos (norm_pos_iff.mpr (discriminant_ne_zero τ)) M
  have hfeq : F τ = (F τ * Δ τ ^ M) / Δ τ ^ M := by
    rw [mul_div_cancel_right₀]; exact pow_ne_zero _ (discriminant_ne_zero τ)
  rw [hfeq, norm_div]
  exact (div_le_iff₀ hpos).mpr (hA τ hτ)

private theorem isBoundedAtImInfty_iff_qExpansion_coeff_lt [NeZero N] {F : ℍ → ℂ} {M : ℕ}
    (hFhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hFper : Periodic (F ∘ ofComplex) N)
    (hFbd : IsBoundedAtImInfty (F * Δ ^ M)) :
    IsBoundedAtImInfty F ↔
      ∀ n < N * M, (qExpansion N (F * Δ ^ M)).coeff n = 0 :=
  ⟨coeff_eq_zero_of_isBoundedAtImInfty_local hFhol hFper,
    isBoundedAtImInfty_of_coeff_lt (N := N) (NeZero.ne N) (mdiff_mul_discPow hFhol M)
      (hFper.mul (periodic_discPow_comp_ofComplex M N)) hFbd⟩

end BoundedCoeffCriterion

/-! ### The pin's `Φ` and the coefficient-uniqueness lemma -/

/-- Coefficient uniqueness for an analytic `q`-expansion (the pin's `qExpansion_coeff_unique'`). -/
theorem qExpansion_coeff_unique' {h : ℝ} (hh : 0 < h) {g : ℍ → ℂ} {c : ℕ → ℂ}
    (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hc : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam h τ ^ m) (g τ)) (m : ℕ) :
    c m = (qExpansion h g).coeff m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh hg hc).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction h g)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion h g).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hg.hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)

section Phi

variable {N : ℕ} {a b : ℕ} (k : ℤ) (m : ℕ)

/-- The pin's `Φ`: the companion `f * (E₄ ^ a * E₆ ^ b) / Δ ^ m` clearing the zeros of `f`. -/
def Φ (f : ModularForm (Γ₁ℝ N) k) : ℍ → ℂ :=
  fun τ => f τ * (E₄ τ ^ a * E₆ τ ^ b) / Δ τ ^ m

theorem Φ_apply (f : ModularForm (Γ₁ℝ N) k) (τ : ℍ) :
    Φ (a := a) (b := b) k m f τ = f τ * (E₄ τ ^ a * E₆ τ ^ b) / Δ τ ^ m := rfl

theorem Φ_mul_disc (f : ModularForm (Γ₁ℝ N) k) (τ : ℍ) :
    f τ * (E₄ τ ^ a * E₆ τ ^ b) = Φ (a := a) (b := b) k m f τ * Δ τ ^ m := by
  rw [Φ_apply, div_mul_cancel₀ _ (pow_ne_zero _ (discriminant_ne_zero τ))]

theorem mdifferentiable_Φ (f : ModularForm (Γ₁ℝ N) k) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Φ (a := a) (b := b) k m f) := by
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => f τ * (E₄ τ ^ a * E₆ τ ^ b)) :=
    f.holo'.mul ((E₄.holo'.pow a).mul (E₆.holo'.pow b))
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => Δ τ ^ m) :=
    (ModularFormMulE4E6.WeightLoweringCriterionMF.mdifferentiable_disc).pow m
  exact hg.div hd fun τ => pow_ne_zero _ (discriminant_ne_zero τ)

end Phi

/-! ### The pin's `FrickeModularTransport` engine (`S_…_exists_gamma1_frickeRational_sigmaTransport`) -/

set_option autoImplicit false

noncomputable section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function Filter
open scoped Real Manifold MatrixGroups ModularForm Topology

namespace FrickeModularTransport

section Analytic

private theorem exists_ne_zero {v : ℍ → ℂ} (hv : v ≠ 0) : ∃ τ, v τ ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

private theorem pow_ne_zero_fun {v : ℍ → ℂ} (hv : v ≠ 0) (p : ℕ) : v ^ p ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_ne_zero hv
  intro h
  have := congrFun h τ
  simp only [Pi.pow_apply, Pi.zero_apply] at this
  exact pow_ne_zero p hτ this

private theorem periodic_disc (N : ℕ) : Periodic ((Δ : ℍ → ℂ) ∘ ofComplex) N := periodic_ofComplex_natCast periodic_disc_one N

theorem periodic_sub {g g' : ℍ → ℂ} {c : ℂ} (h : Periodic (g ∘ ofComplex) c)
    (h' : Periodic (g' ∘ ofComplex) c) : Periodic ((g - g') ∘ ofComplex) c := by
  intro z; have h1 := h z; have h2 := h' z
  simp only [comp_apply, Pi.sub_apply] at h1 h2 ⊢; rw [h1, h2]

private theorem periodic_div_disc_pow {N : ℕ} {g : ℍ → ℂ} (h : Periodic (g ∘ ofComplex) N) (e : ℕ) :
    Periodic ((fun τ => g τ / Δ τ ^ e) ∘ ofComplex) N := by
  intro z; have h1 := h z; have h2 := periodic_disc N z
  simp only [comp_apply] at h1 h2 ⊢; rw [h1, h2]

end Analytic

section Params

variable {N : ℕ} [NeZero N]
variable (L : ℍ → PeriodPair) (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
    (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ)
    (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (K : IntermediateField ℚ ℂ)
    (hK : K = IntermediateField.adjoin ℚ
      {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    (s : ℕ) (hs : Nat.Coprime s N)
    (φ : ↥K →+* ℂ)
    (hφ : ∀ z : ↥K, (z : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) →
      φ z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) ^ s)

def generatorFamily (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) : Idx N → ℍ → ℂ :=
  fun o => o.elim jf fun v => fricke (t v.1)

private def ev (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ψ : K →+* ℂ) (R : MvPolynomial (Idx N) K) : ℍ → ℂ :=
  MvPolynomial.aeval (generatorFamily fricke jf t) (MvPolynomial.map ψ R)

omit [NeZero N] in
private theorem ds_ne_zero {s : ℕ} (hs : s.Coprime N) {v : Fin 2 → ZMod N} (hv : v ≠ 0) : diagonalScale s v ≠ 0 := by
  intro h
  apply hv
  have h0 : v 0 = 0 := by simpa [diagonalScale] using congrFun h 0
  have h1 : (s : ZMod N) * v 1 = 0 := by simpa [diagonalScale] using congrFun h 1
  have hu : IsUnit (s : ZMod N) := (ZMod.unitOfCoprime s hs).isUnit
  have h1' : v 1 = 0 := by simpa using hu.mul_left_cancel (h1.trans (mul_zero _).symm)
  funext i; fin_cases i <;> simp [h0, h1']

omit [NeZero N] in
private theorem ev_mul (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ψ : K →+* ℂ) (R S : MvPolynomial (Idx N) K) :
    ev fricke jf K t ψ (R * S) = ev fricke jf K t ψ R * ev fricke jf K t ψ S := by
  simp [ev]

omit [NeZero N] in
private theorem ev_pow (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ψ : K →+* ℂ) (R : MvPolynomial (Idx N) K) (n : ℕ) :
    ev fricke jf K t ψ (R ^ n) = ev fricke jf K t ψ R ^ n := by
  simp [ev]

omit [NeZero N] in
private theorem ev_sub (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ψ : K →+* ℂ) (R S : MvPolynomial (Idx N) K) :
    ev fricke jf K t ψ (R - S) = ev fricke jf K t ψ R - ev fricke jf K t ψ S := by
  simp [ev]

omit [NeZero N] in
private theorem ev_X (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ψ : K →+* ℂ) (o : Idx N) :
    ev fricke jf K t ψ (MvPolynomial.X o) = generatorFamily fricke jf t o := by
  simp [ev, MvPolynomial.map_X]

omit [NeZero N] in
private theorem ev_C (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ψ : K →+* ℂ) (c : K) :
    ev fricke jf K t ψ (MvPolynomial.C c) = fun _ => ψ c := by
  funext τ
  simp only [ev, MvPolynomial.map_C, MvPolynomial.aeval_C, Pi.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

include hL hW hfricke hjf in
private theorem mdifferentiable_gen (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ht : ∀ v, v ≠ 0 → t v ≠ 0)
    (o : Idx N) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (generatorFamily fricke jf t o) := by
  cases o with
  | none => exact mdifferentiable_jf jf hjf
  | some v => exact mdifferentiable_fricke L hL W hW fricke hfricke (ht v.1 v.2)

include hL hW hfricke hjf in
private theorem mdifferentiable_ev (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (ht : ∀ v, v ≠ 0 → t v ≠ 0)
    (ψ : K →+* ℂ) (R : MvPolynomial (Idx N) K) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ev fricke jf K t ψ R) := by
  rw [ev]
  induction (MvPolynomial.map ψ R) using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact mdifferentiable_const
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p o hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact hp.mul (mdifferentiable_gen L hL W hW fricke hfricke jf hjf t ht o)

private theorem cw_ne_zero {b : ℍ → ℂ} (hb : b ≠ 0) (γ : SL(2, ℤ)) : cw b γ ≠ 0 := by
  intro h
  apply hb
  have : cw (cw b γ) γ⁻¹ = b := by rw [← cw_mul, mul_inv_cancel, cw_one]
  rw [← this, h]; rfl

include hL hW hfricke hjf in

private theorem cw_gen {t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)} {α α' : SL(2, ℤ)}
    (h : ∀ v, vm α (t v) = t (vm α' v)) (o : Idx N) :
    cw (generatorFamily fricke jf t o) α = generatorFamily fricke jf t (idxMap α' o) := by
  cases o with
  | none => funext τ; exact jf_smul jf hjf α τ
  | some v => funext τ; rw [cw_apply, generatorFamily, generatorFamily, Option.elim, fricke_smul L hL W hW fricke hfricke, h]; rfl

include hL hW hfricke hjf in

private theorem cw_ev {t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)} {α α' : SL(2, ℤ)}
    (h : ∀ v, vm α (t v) = t (vm α' v)) (ψ : K →+* ℂ) (R : MvPolynomial (Idx N) K) :
    cw (ev fricke jf K t ψ R) α = ev fricke jf K t ψ (MvPolynomial.rename (idxMap α') R) := by
  rw [ev, ev, cw_aeval, MvPolynomial.map_rename, MvPolynomial.aeval_rename]
  have : (fun i => cw (generatorFamily fricke jf t i) α) = generatorFamily fricke jf t ∘ idxMap α' :=
    funext fun o => cw_gen L hL W hW fricke hfricke jf hjf h o
  rw [this]

omit [NeZero N] in
theorem T_zpow_mem_Gamma1 (n : ℤ) : ModularGroup.T ^ n ∈ Gamma1 N := by
  rw [Gamma1_mem, ModularGroup.coe_T_zpow]
  simp

include hs in

private theorem exists_gamma1_conj {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ γ' ∈ Gamma1 N, ∀ v : Fin 2 → ZMod N, vm γ (diagonalScale s v) = diagonalScale s (vm γ' v) := by
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime s hs with hu
  set t : ℤ := (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ) with ht
  have hst : (s : ZMod N) * (t : ZMod N) = 1 := by
    have h1 : ((u : ZMod N)) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := Units.mul_inv u
    rw [ht, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact h1
  obtain ⟨h00, h11, h10⟩ := (Gamma1_mem N γ).1 hγ
  refine ⟨ModularGroup.T ^ ((γ 0 1 : ℤ) * t), T_zpow_mem_Gamma1 _, fun v => ?_⟩
  have hT : redN (N := N) (ModularGroup.T ^ ((γ 0 1 : ℤ) * t)) = !![1, ((γ 0 1 : ℤ) : ZMod N) * t; 0, 1] := by
    rw [redN, ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hγm : redN (N := N) γ = !![1, ((γ 0 1 : ℤ) : ZMod N); 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [redN, h00, h11, h10]
  funext i
  simp only [vm, hT, hγm, diagonalScale]
  fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-(v 0 * ((γ 0 1 : ℤ) : ZMod N))) * hst

include hs in

private theorem exists_SL2_conj (A : SL(2, ℤ)) :
    ∃ A' : SL(2, ℤ), ∀ v : Fin 2 → ZMod N, vm A (diagonalScale s v) = diagonalScale s (vm A' v) := by
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime s hs with hu
  set tN : ZMod N := ((u⁻¹ : (ZMod N)ˣ) : ZMod N) with htN
  have hst : (s : ZMod N) * tN = 1 := Units.mul_inv u
  have hts : tN * (s : ZMod N) = 1 := Units.inv_mul u
  let D : Matrix (Fin 2) (Fin 2) (ZMod N) := !![1, 0; 0, (s : ZMod N)]
  let Di : Matrix (Fin 2) (Fin 2) (ZMod N) := !![1, 0; 0, tN]
  have hDDi : Di * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Di, Matrix.mul_apply, Fin.sum_univ_two, hts]
  have hds : ∀ v : Fin 2 → ZMod N, diagonalScale s v = Matrix.vecMul v D := by
    intro v; funext i; fin_cases i <;> simp [diagonalScale, D, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
  set M' : Matrix (Fin 2) (Fin 2) (ZMod N) := D * redN A * Di with hM'
  have hdetA : (redN (N := N) A).det = 1 := by
    rw [redN_eq, ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  have hdet : M'.det = 1 := by
    rw [hM', Matrix.det_mul, Matrix.det_mul, hdetA]
    simp [D, Di, Matrix.det_fin_two, hst]
  obtain ⟨A', hA'⟩ := ModularCurve.surjective_specialLinearGroup_map_zmod N ⟨M', hdet⟩
  have hred : redN (N := N) A' = M' := by
    have := congrArg (fun y : SL(2, ZMod N) => (y : Matrix (Fin 2) (Fin 2) (ZMod N))) hA'
    simpa [redN_eq] using this
  refine ⟨A', fun v => ?_⟩
  rw [vm, vm, hds, hds, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hred, hM', Matrix.mul_assoc,
    Matrix.mul_assoc, hDDi, Matrix.mul_one]

private def TD (m₀ : ℕ) (u u' : ℍ → ℂ) : Prop := ∀ M : ℕ, m₀ ≤ M →
  (Function.Periodic ((u * ModularForm.discriminant ^ M) ∘ UpperHalfPlane.ofComplex) N ∧
    IsBoundedAtImInfty (u * ModularForm.discriminant ^ M) ∧
    ∀ n : ℕ, (UpperHalfPlane.qExpansion N (u * ModularForm.discriminant ^ M)).coeff n ∈ K) ∧
  (Function.Periodic ((u' * ModularForm.discriminant ^ M) ∘ UpperHalfPlane.ofComplex) N ∧
    IsBoundedAtImInfty (u' * ModularForm.discriminant ^ M) ∧
    ∀ n : ℕ, (UpperHalfPlane.qExpansion N (u' * ModularForm.discriminant ^ M)).coeff n ∈ K) ∧
  ∀ (n : ℕ) (z : ↥K),
    (z : ℂ) = (UpperHalfPlane.qExpansion N (u * ModularForm.discriminant ^ M)).coeff n →
    (UpperHalfPlane.qExpansion N (u' * ModularForm.discriminant ^ M)).coeff n = φ z

include hL hW hfricke hjf hK hs hφ in

private theorem transportT {u : ℍ → ℂ} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (P Q : MvPolynomial (Idx N) K)
    (hQ0 : ev fricke jf K id (algebraMap K ℂ) Q ≠ 0)
    (huQ : u * ev fricke jf K id (algebraMap K ℂ) Q = ev fricke jf K id (algebraMap K ℂ) P) :
    ev fricke jf K (diagonalScale s) φ Q ≠ 0 ∧ ∃ u' : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u' ∧
      u' * ev fricke jf K (diagonalScale s) φ Q = ev fricke jf K (diagonalScale s) φ P ∧ ∃ m₀ : ℕ, TD (N := N) K φ m₀ u u' :=
  ModularFunction.exists_mdifferentiable_sigmaTransport_of_frickeQuotient N L hL W hW fricke hfricke jf hjf K hK
    s hs φ hφ u hu P Q hQ0 huQ

private theorem eq_of_TD {u F₁ F₂ : ℍ → ℂ} (h₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F₁) (h₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F₂)
    {m₁ m₂ : ℕ} (hT₁ : TD (N := N) K φ m₁ u F₁) (hT₂ : TD (N := N) K φ m₂ u F₂) : F₁ = F₂ := by
  set M : ℕ := m₁ + m₂ with hM
  obtain ⟨⟨-, -, hmem⟩, ⟨hper₁, hbd₁, -⟩, hco₁⟩ := hT₁ M (Nat.le_add_right _ _)
  obtain ⟨-, ⟨hper₂, hbd₂, -⟩, hco₂⟩ := hT₂ M (Nat.le_add_left _ _)
  have hexp : qExpansion N (F₁ * Δ ^ M) = qExpansion N (F₂ * Δ ^ M) := by
    ext n
    obtain ⟨z, hz⟩ : ∃ z : K, (z : ℂ) = (qExpansion N (u * Δ ^ M)).coeff n := ⟨⟨_, hmem n⟩, rfl⟩
    rw [hco₁ n z hz, hco₂ n z hz]
  have hmd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F₁ * Δ ^ M) := h₁.mul (mdifferentiable_disc.pow M)
  have hmd₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F₂ * Δ ^ M) := h₂.mul (mdifferentiable_disc.pow M)
  have han₁ := analyticAt_cuspFunction_zero (natCast_pos (N := N)) hper₁ hmd₁ hbd₁
  have han₂ := analyticAt_cuspFunction_zero (natCast_pos (N := N)) hper₂ hmd₂ hbd₂
  have hzero : qExpansion N (F₁ * Δ ^ M - F₂ * Δ ^ M) = 0 := by
    rw [qExpansion_sub han₁ han₂, hexp, sub_self]
  rw [qExpansion_eq_zero_iff (natCast_pos (N := N)) (periodic_sub hper₁ hper₂) (hmd₁.sub hmd₂) (hbd₁.sub hbd₂)]
    at hzero
  funext τ
  have := congrFun hzero τ
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
  have hΔ : Δ τ ^ M ≠ 0 := pow_ne_zero _ (disc_ne_zero τ)
  have : (F₁ τ - F₂ τ) * Δ τ ^ M = 0 := by rw [sub_mul]; exact this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hΔ)

private theorem isBounded_of_TD {u u' : ℍ → ℂ} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (hu' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u')
    {m₀ : ℕ} (hT : TD (N := N) K φ m₀ u u') (r : ℕ) (hb : IsBoundedAtImInfty (u * Δ ^ r)) :
    IsBoundedAtImInfty (u' * Δ ^ r) := by
  set M : ℕ := m₀ + r with hM
  obtain ⟨⟨hper, hbd, hmem⟩, ⟨hper', hbd', -⟩, hco⟩ := hT M (by omega)
  have hΔ : ∀ τ : ℍ, Δ τ ≠ 0 := disc_ne_zero

  have gen_facts : ∀ (w : ℍ → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) w → Periodic ((w * Δ ^ M) ∘ ofComplex) N →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (w * Δ ^ r) ∧ Periodic ((w * Δ ^ r) ∘ ofComplex) N ∧
        (w * Δ ^ r) * Δ ^ m₀ = w * Δ ^ M := by
    intro w hw hwper
    have hF2 : (w * Δ ^ r) * Δ ^ m₀ = w * Δ ^ M := by
      funext τ; simp only [Pi.mul_apply, Pi.pow_apply, hM]; ring
    have hFeq : (w * Δ ^ r) = fun τ => (w * Δ ^ M) τ / Δ τ ^ m₀ := by
      funext τ
      have := congrFun hF2 τ
      simp only [Pi.mul_apply, Pi.pow_apply] at this ⊢
      rw [← this, mul_div_assoc, div_self (pow_ne_zero _ (hΔ τ)), mul_one]
    refine ⟨hw.mul (mdifferentiable_disc.pow r), ?_, hF2⟩
    rw [hFeq]; exact periodic_div_disc_pow hwper m₀
  obtain ⟨hFhol, hFper, hF2⟩ := gen_facts u hu hper
  have hcoef := (isBoundedAtImInfty_iff_qExpansion_coeff_lt (N := N) hFhol hFper (by rw [hF2]; exact hbd)).1 hb
  rw [hF2] at hcoef
  obtain ⟨hFhol', hFper', hF2'⟩ := gen_facts u' hu' hper'
  have := (isBoundedAtImInfty_iff_qExpansion_coeff_lt (N := N) hFhol' hFper' (by rw [hF2']; exact hbd')).2
  rw [hF2'] at this
  refine this fun n hn => ?_
  obtain ⟨z, hz'⟩ : ∃ z : K, (z : ℂ) = (qExpansion N (u * Δ ^ M)).coeff n := ⟨⟨_, hmem n⟩, rfl⟩
  have hz0 : z = 0 := by
    apply Subtype.val_injective
    rw [hz', hcoef n hn]; rfl
  rw [hco n z hz', hz0, map_zero]

section Main

local notation "𝔢" => ev fricke jf K id (algebraMap K ℂ)
local notation "𝔢'" => ev fricke jf K (diagonalScale s) φ

variable (k : ℤ) (a b m : ℕ) (hk : k + 4 * (a : ℤ) + 6 * (b : ℤ) = 12 * (m : ℤ))

include hL hW hfricke hjf hK hs hφ in

private theorem transport_pow_div (p q : ℕ) (E : ℍ → ℂ) (J₀ : MvPolynomial (Idx N) K)
    (hEJ : ∀ τ : ℍ, E τ ^ p = 𝔢 J₀ τ * Δ τ) (hJ' : 𝔢' J₀ = 𝔢 J₀) (hJ0 : ∃ τ : ℍ, 𝔢 J₀ τ ≠ 0)
    {u : ℍ → ℂ} (_hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) {P Q : MvPolynomial (Idx N) K} (hQ0 : 𝔢 Q ≠ 0)
    (huQ : u * 𝔢 Q = 𝔢 P) {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hQ'0 : 𝔢' Q ≠ 0)
    (hFQ : F * 𝔢' Q = 𝔢' P)
    (h : ∃ G : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G ∧ ∀ τ : ℍ, (u τ * Δ τ ^ m) ^ p = E τ ^ (p * q) * G τ) :
    ∃ G' : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G' ∧
      ∀ τ : ℍ, (F τ * Δ τ ^ m) ^ p = E τ ^ (p * q) * G' τ := by
  obtain ⟨G, hG, hGrel⟩ := h
  set J : ℍ → ℂ := 𝔢 J₀ with hJdef
  have hJhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) J := mdifferentiable_ev L hL W hW fricke hfricke jf hjf K id (fun v hv => hv) _ J₀
  have hΔ : ∀ τ : ℍ, Δ τ ≠ 0 := disc_ne_zero
  have hΔm : ∀ τ : ℍ, Δ τ ^ m ≠ 0 := fun τ => pow_ne_zero _ (hΔ τ)

  let W₁ : ℍ → ℂ := fun τ => G τ * Δ τ ^ q / (Δ τ ^ m) ^ p
  have hW₁hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) W₁ := by
    have := mdifferentiable_div_disc_pow (hG.mul (mdifferentiable_disc.pow q)) (m * p)
    convert this using 1; try with_reducible_and_instances rfl
    funext τ; simp only [W₁, pow_mul, Pi.mul_apply, Pi.pow_apply]
  have huW : ∀ τ : ℍ, u τ ^ p = J τ ^ q * W₁ τ := by
    intro τ
    have e1 : u τ ^ p * (Δ τ ^ m) ^ p = J τ ^ q * Δ τ ^ q * G τ := by
      rw [← mul_pow, hGrel τ, pow_mul, hEJ τ, mul_pow]
    have hp : (Δ τ ^ m) ^ p ≠ 0 := pow_ne_zero _ (hΔm τ)
    simp only [W₁]
    field_simp
    linear_combination e1

  have hden : 𝔢 (J₀ ^ q * Q ^ p) ≠ 0 := by
    rw [ev_mul, ev_pow, ev_pow]
    intro h0
    obtain ⟨τ₀, hτ₀⟩ := exists_ne_zero (pow_ne_zero_fun hQ0 p)
    have hz := eq_zero_of_mul_eq_zero (hJhol.pow q)
      ((mdifferentiable_ev L hL W hW fricke hfricke jf hjf K id (fun v hv => hv) _ Q).pow p)
      (fun τ => by simpa using congrFun h0 τ) hτ₀
    obtain ⟨τ₁, hτ₁⟩ := hJ0
    exact pow_ne_zero q hτ₁ (by simpa using congrFun hz τ₁)
  have hW₁Q : W₁ * 𝔢 (J₀ ^ q * Q ^ p) = 𝔢 (P ^ p) := by
    rw [ev_mul, ev_pow, ev_pow, ev_pow, ← huQ, mul_pow]
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [huW τ]; ring

  obtain ⟨-, W₁', hW₁', hW₁'Q, -⟩ := transportT L hL W hW fricke hfricke jf hjf K hK s hs φ hφ hW₁hol _ _ hden hW₁Q

  have hFW : F ^ p = J ^ q * W₁' := by
    have hrel : ∀ τ : ℍ, (F ^ p - J ^ q * W₁') τ * (𝔢' Q ^ p) τ = 0 := by
      intro τ
      have e1 := congrFun hW₁'Q τ
      have e2 := congrFun hFQ τ
      rw [ev_mul, ev_pow, ev_pow, ev_pow, hJ'] at e1
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] at e1 e2 ⊢
      rw [← e2, mul_pow] at e1
      linear_combination -e1
    obtain ⟨τ₀, hτ₀⟩ := exists_ne_zero (pow_ne_zero_fun hQ'0 p)
    have := eq_zero_of_mul_eq_zero ((hF.pow p).sub ((hJhol.pow q).mul hW₁'))
      ((mdifferentiable_ev L hL W hW fricke hfricke jf hjf K (diagonalScale s) (fun v hv => ds_ne_zero hs hv) φ Q).pow p)
      hrel hτ₀
    exact sub_eq_zero.1 this
  refine ⟨fun τ => W₁' τ * (Δ τ ^ m) ^ p / Δ τ ^ q, ?_, fun τ => ?_⟩
  · have := mdifferentiable_div_disc_pow (hW₁'.mul ((mdifferentiable_disc.pow m).pow p)) q
    convert this using 1
  · have h1 := congrFun hFW τ
    simp only [Pi.pow_apply, Pi.mul_apply] at h1
    have hq0 : Δ τ ^ q ≠ 0 := pow_ne_zero _ (hΔ τ)
    rw [mul_pow, h1, pow_mul, hEJ τ, mul_pow]
    field_simp

variable {k a b m}

include hL hW hfricke hjf hK hs hφ hk in

private theorem main (f : ModularForm (Γ₁ℝ N) k) (P Q : MvPolynomial (Idx N) K) (hQ0 : 𝔢 Q ≠ 0)
    (hid : ∀ τ : ℍ, f τ * (E₄ τ ^ a * E₆ τ ^ b) * 𝔢 Q τ = Δ τ ^ m * 𝔢 P τ) :
    ∃ f' : ModularForm (Γ₁ℝ N) k, 𝔢' Q ≠ 0 ∧
      ∀ τ : ℍ, f' τ * (E₄ τ ^ a * E₆ τ ^ b) * 𝔢' Q τ = Δ τ ^ m * 𝔢' P τ := by
  set G : ℍ → ℂ := Φ (a := a) (b := b) k m f with hGdef
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := mdifferentiable_Φ (a := a) (b := b) k m f
  have hGQ : G * 𝔢 Q = 𝔢 P := by
    funext τ
    have h1 := hid τ
    simp only [Pi.mul_apply]
    apply mul_left_cancel₀ (pow_ne_zero m (disc_ne_zero τ))
    rw [← h1, Φ_mul_disc (a := a) (b := b) k m f τ]
    ring

  obtain ⟨h₁, h₂, h₃, h₄⟩ := (ModularForm.exists_mul_E4_pow_mul_E6_pow_eq_iff (Gamma1 N) k a b m hk G hG).1
    ⟨f, Φ_mul_disc (a := a) (b := b) k m f⟩

  obtain ⟨hQ'0, F, hF, hFQ, mF, hTF⟩ := transportT L hL W hW fricke hfricke jf hjf K hK s hs φ hφ hG P Q hQ0 hGQ

  have h₄' : ∀ γ ∈ Gamma1 N, ∀ τ : ℍ, F (γ • τ) = F τ := by
    intro γ hγ
    obtain ⟨γ', hγ', hconj⟩ := exists_gamma1_conj s hs hγ

    have hGinv : cw G γ' = G := funext fun τ => h₄ γ' hγ' τ
    have hQγ : 𝔢 (MvPolynomial.rename (idxMap γ') Q) ≠ 0 := by
      rw [← cw_ev L hL W hW fricke hfricke jf hjf K (t := id) (α := γ') (α' := γ') (fun v => rfl)]
      exact cw_ne_zero hQ0 γ'
    have hGQγ : G * 𝔢 (MvPolynomial.rename (idxMap γ') Q) = 𝔢 (MvPolynomial.rename (idxMap γ') P) := by
      rw [← cw_ev L hL W hW fricke hfricke jf hjf K (t := id) (α := γ') (α' := γ') (fun v => rfl),
        ← cw_ev L hL W hW fricke hfricke jf hjf K (t := id) (α := γ') (α' := γ') (fun v => rfl), ← hGinv,
        ← cw_mul_fun, hGQ]
    obtain ⟨hQ'γ, F₂, hF₂, hF₂Q, m₂, hT₂⟩ := transportT L hL W hW fricke hfricke jf hjf K hK s hs φ hφ hG _ _ hQγ hGQγ

    have hFF₂ : F = F₂ := eq_of_TD K φ hF hF₂ hTF hT₂

    have hcwF : cw F γ * 𝔢' (MvPolynomial.rename (idxMap γ') Q) = 𝔢' (MvPolynomial.rename (idxMap γ') P) := by
      rw [← cw_ev L hL W hW fricke hfricke jf hjf K hconj, ← cw_ev L hL W hW fricke hfricke jf hjf K hconj,
        ← cw_mul_fun, hFQ]
    have hdiff : ∀ τ : ℍ, (cw F γ - F₂) τ * 𝔢' (MvPolynomial.rename (idxMap γ') Q) τ = 0 := by
      intro τ
      have e1 := congrFun hcwF τ
      have e2 := congrFun hF₂Q τ
      simp only [Pi.mul_apply, Pi.sub_apply] at e1 e2 ⊢
      rw [sub_mul, e1, e2, sub_self]
    obtain ⟨τ₀, hτ₀⟩ := exists_ne_zero hQ'γ
    have hz := eq_zero_of_mul_eq_zero ((mdifferentiable_cw hF γ).sub hF₂)
      (mdifferentiable_ev L hL W hW fricke hfricke jf hjf K (diagonalScale s) (fun v hv => ds_ne_zero hs hv) φ _) hdiff hτ₀
    intro τ
    have := congrFun hz τ
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, cw_apply] at this
    rw [this, ← hFF₂]

  have hJ₄ : 𝔢 (MvPolynomial.X none) = jf := by rw [ev_X]; rfl
  have hJ₄' : 𝔢' (MvPolynomial.X none) = 𝔢 (MvPolynomial.X none) := by rw [ev_X, ev_X]; rfl
  have h₁' := transport_pow_div L hL W hW fricke hfricke jf hjf K hK s hs φ hφ m 3 a (E₄ : ℍ → ℂ) (MvPolynomial.X none)
    (fun τ => by rw [hJ₄]; exact E₄_cube_eq jf hjf τ) hJ₄' (by rw [hJ₄]; exact exists_jf_ne_zero jf hjf)
    hG hQ0 hGQ hF hQ'0 hFQ h₁
  set c1728 : K := algebraMap ℚ K 1728 with hc
  have hc' : ((c1728 : K) : ℂ) = 1728 := by
    rw [hc, eq_ratCast, SubfieldClass.coe_ratCast]; norm_num
  have hcφ : φ c1728 = 1728 := by
    rw [hc, ← RingHom.comp_apply, eq_ratCast]; norm_num
  have hJ₆ : 𝔢 (MvPolynomial.X none - MvPolynomial.C c1728) = fun τ => jf τ - 1728 := by
    rw [ev_sub, ev_X, ev_C]; funext τ; simp only [Pi.sub_apply, generatorFamily, Option.elim]; rw [← hc']; rfl
  have hJ₆' : 𝔢' (MvPolynomial.X none - MvPolynomial.C c1728) = 𝔢 (MvPolynomial.X none - MvPolynomial.C c1728) := by
    rw [hJ₆, ev_sub, ev_X, ev_C, hcφ]; rfl
  have h₂' := transport_pow_div L hL W hW fricke hfricke jf hjf K hK s hs φ hφ m 2 b (E₆ : ℍ → ℂ)
    (MvPolynomial.X none - MvPolynomial.C c1728)
    (fun τ => by rw [hJ₆]; exact E₆_sq_eq jf hjf τ) hJ₆' (by rw [hJ₆]; exact exists_jf_sub_ne_zero jf hjf)
    hG hQ0 hGQ hF hQ'0 hFQ h₂

  have h₃' : ∀ A : SL(2, ℤ), IsBoundedAtImInfty ((F ∘ (A • ·)) * Δ ^ m) := by
    intro A
    obtain ⟨A', hconj⟩ := exists_SL2_conj s hs A

    have hQA : 𝔢 (MvPolynomial.rename (idxMap A') Q) ≠ 0 := by
      rw [← cw_ev L hL W hW fricke hfricke jf hjf K (t := id) (α := A') (α' := A') (fun v => rfl)]
      exact cw_ne_zero hQ0 A'
    have hGQA : cw G A' * 𝔢 (MvPolynomial.rename (idxMap A') Q) = 𝔢 (MvPolynomial.rename (idxMap A') P) := by
      rw [← cw_ev L hL W hW fricke hfricke jf hjf K (t := id) (α := A') (α' := A') (fun v => rfl),
        ← cw_ev L hL W hW fricke hfricke jf hjf K (t := id) (α := A') (α' := A') (fun v => rfl), ← cw_mul_fun, hGQ]
    obtain ⟨hQ'A, F₂, hF₂, hF₂Q, m₂, hT₂⟩ := transportT L hL W hW fricke hfricke jf hjf K hK s hs φ hφ
      (mdifferentiable_cw hG A') _ _ hQA hGQA

    have hcwF : cw F A * 𝔢' (MvPolynomial.rename (idxMap A') Q) = 𝔢' (MvPolynomial.rename (idxMap A') P) := by
      rw [← cw_ev L hL W hW fricke hfricke jf hjf K hconj, ← cw_ev L hL W hW fricke hfricke jf hjf K hconj,
        ← cw_mul_fun, hFQ]
    have hdiff : ∀ τ : ℍ, (cw F A - F₂) τ * 𝔢' (MvPolynomial.rename (idxMap A') Q) τ = 0 := by
      intro τ
      have e1 := congrFun hcwF τ
      have e2 := congrFun hF₂Q τ
      simp only [Pi.mul_apply, Pi.sub_apply] at e1 e2 ⊢
      rw [sub_mul, e1, e2, sub_self]
    obtain ⟨τ₀, hτ₀⟩ := exists_ne_zero hQ'A
    have hz := eq_zero_of_mul_eq_zero ((mdifferentiable_cw hF A).sub hF₂)
      (mdifferentiable_ev L hL W hW fricke hfricke jf hjf K (diagonalScale s) (fun v hv => ds_ne_zero hs hv) φ _) hdiff hτ₀
    have hcwF₂ : cw F A = F₂ := sub_eq_zero.1 hz
    have : (F ∘ (A • ·)) = cw F A := rfl
    rw [this, hcwF₂]
    exact isBounded_of_TD K φ (mdifferentiable_cw hG A') hF₂ hT₂ m (h₃ A')

  obtain ⟨f', hf'⟩ := (ModularForm.exists_mul_E4_pow_mul_E6_pow_eq_iff (Gamma1 N) k a b m hk F hF).2 ⟨h₁', h₂', h₃', h₄'⟩
  refine ⟨f', hQ'0, fun τ => ?_⟩
  have e1 := congrFun hFQ τ
  simp only [Pi.mul_apply] at e1
  rw [hf' τ, mul_comm (F τ), mul_assoc, e1]

end Main

end Params


open Complex Real UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

end FrickeModularTransport

end

end AlgEquivApplyPrelude

/-- **Row D2b-3** (pin `S_` 772): transport of a `q`-coefficient identity along `Gal(ℚ(ζ_N)/ℚ)`
for a `ModularForm` (the `ModularForm` twin of `CuspForm.exists_gamma1_frickeRational_sigmaTransport`). -/
theorem ModularForm.exists_gamma1_frickeRational_sigmaTransport
    (N : ℕ) [NeZero N]
    (L : ℍ → PeriodPair) (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
    (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ)
    (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (K : IntermediateField ℚ ℂ)
    (hK : K = IntermediateField.adjoin ℚ
      {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    (s : ℕ) (hs : Nat.Coprime s N)
    (φ : ↥K →+* ℂ)
    (hφ : ∀ z : ↥K, (z : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) →
      φ z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) ^ s)
    (k : ℤ) (a b m : ℕ) (hk : k + 4 * a + 6 * b = 12 * m)
    (f : ModularForm (CongruenceSubgroup.Gamma1 N) k)
    (P Q : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ↥K)
    (hQ0 : MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
      o.elim jf fun v => fricke v.1) (Q.map (algebraMap ↥K ℂ)) ≠ 0)
    (hid : ∀ τ : ℍ, f τ * (ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b) *
        MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
          o.elim jf fun v => fricke v.1) (Q.map (algebraMap ↥K ℂ)) τ =
      ModularForm.discriminant τ ^ m *
        MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
          o.elim jf fun v => fricke v.1) (P.map (algebraMap ↥K ℂ)) τ) :
    ∃ f' : ModularForm (CongruenceSubgroup.Gamma1 N) k,
      MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke ![v.1 0, (s : ZMod N) * v.1 1]) (Q.map φ) ≠ 0 ∧
      ∀ τ : ℍ, f' τ * (ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b) *
          MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
            o.elim jf fun v => fricke ![v.1 0, (s : ZMod N) * v.1 1]) (Q.map φ) τ =
        ModularForm.discriminant τ ^ m *
          MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
            o.elim jf fun v => fricke ![v.1 0, (s : ZMod N) * v.1 1]) (P.map φ) τ :=
  AlgEquivApplyPrelude.FrickeModularTransport.main L hL W hW fricke hfricke jf hjf K hK s hs φ hφ
    hk f P Q hQ0 hid

namespace AlgEquivApplyPrelude

namespace GammaOneGaloisModularEven

variable (N : ℕ)

def rootOfUnity : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

def cyclotomicField : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {rootOfUnity N}

theorem kN_eq : cyclotomicField N = IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))} := rfl

def generatorSet : Set (ℍ → ℂ) := insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke N v}

def generatorFamily (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) : Idx N → ℍ → ℂ :=
  fun o => o.elim jf fun v => fricke N (t v.1)

theorem gen_id_eq : generatorFamily N id = fun o : Idx N => o.elim jf fun v => fricke N v.1 := rfl

/-- The pin's `diagonalScale` at this engine's own argument order (`(N) (s) (v)`). -/
def diagonalScale (N : ℕ) (s : ℕ) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N := ![v 0, (s : ZMod N) * v 1]

theorem gen_ds_eq (s : ℕ) :
    generatorFamily N (diagonalScale N s) = fun o : Idx N => o.elim jf fun v => fricke N ![v.1 0, (s : ZMod N) * v.1 1] := rfl

section Cyclo

variable [NeZero N]

private theorem isPrimitiveRoot_zetaN : IsPrimitiveRoot (rootOfUnity N) N :=
  Complex.isPrimitiveRoot_exp N (NeZero.ne N)

scoped instance instIsCyclotomic : IsCyclotomicExtension {N} ℚ (cyclotomicField N) := by
  have hζ := isPrimitiveRoot_zetaN N
  change IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {rootOfUnity N}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (hζ.isIntegral (NeZero.pos N)).tower_top.isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension ℚ

private def zetaK : cyclotomicField N := ⟨rootOfUnity N, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

omit [NeZero N] in
@[scoped simp] private theorem coe_zetaK : ((zetaK N : cyclotomicField N) : ℂ) = rootOfUnity N := rfl

private theorem isPrimitiveRoot_zetaK : IsPrimitiveRoot (zetaK N) N := by
  have h := isPrimitiveRoot_zetaN N
  rw [← coe_zetaK] at h
  exact IsPrimitiveRoot.coe_submonoidClass_iff.mp h

private theorem exists_pow_of_aut (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) :
    ∃ s : ℕ, s.Coprime N ∧ σ (zetaK N) = zetaK N ^ s := by
  have hμ := isPrimitiveRoot_zetaK N
  refine ⟨((hμ.autToPow ℚ σ : (ZMod N)ˣ) : ZMod N).val, ZMod.val_coe_unit_coprime _, ?_⟩
  rw [hμ.autToPow_spec ℚ σ]

def galoisRingHom (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) : cyclotomicField N →+* ℂ :=
  (algebraMap (cyclotomicField N) ℂ).comp σ.toRingEquiv.toRingHom

omit [NeZero N] in
private theorem phiOf_apply (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) (z : cyclotomicField N) : galoisRingHom N σ z = ((σ z : cyclotomicField N) : ℂ) := rfl

omit [NeZero N] in
private theorem phiOf_zeta (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) {s : ℕ} (hs : σ (zetaK N) = zetaK N ^ s)
    (z : cyclotomicField N) (hz : (z : ℂ) = rootOfUnity N) : galoisRingHom N σ z = rootOfUnity N ^ s := by
  have : z = zetaK N := Subtype.ext hz
  rw [phiOf_apply, this, hs]
  rfl

omit [NeZero N] in
private theorem phiOf_ratCast (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) (r : ℚ) (z : cyclotomicField N) (hz : (z : ℂ) = (r : ℂ)) :
    galoisRingHom N σ z = r := by
  have : z = algebraMap ℚ (cyclotomicField N) r := by
    apply Subtype.ext; rw [hz]; rfl
  rw [phiOf_apply, this, AlgEquiv.commutes]
  rfl

end Cyclo

section Width

variable (N : ℕ) [NeZero N]

private theorem exists_map_of_rat {q : PowerSeries ℂ} (h : ∀ n, ∃ r : ℚ, q.coeff n = (r : ℂ)) :
    ∃ p : PowerSeries ℚ, p.map (algebraMap ℚ ℂ) = q := by
  choose r hr using h
  exact ⟨PowerSeries.mk r, by ext n; simp [hr n]⟩

private theorem rat_of_exists_map {q : PowerSeries ℂ} (h : ∃ p : PowerSeries ℚ, p.map (algebraMap ℚ ℂ) = q)
    (n : ℕ) : ∃ r : ℚ, q.coeff n = (r : ℂ) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨PowerSeries.coeff n p, by rw [PowerSeries.coeff_map]; rfl⟩

theorem qExpansion_widthN_rat_of_levelOne {k : ℤ} (F : ModularForm 𝒮ℒ k)
    (hrat : ∀ n, ∃ r : ℚ, (qExpansion 1 (⇑F : ℍ → ℂ)).coeff n = (r : ℂ)) (n : ℕ) :
    ∃ r : ℚ, (qExpansion N (⇑F : ℍ → ℂ)).coeff n = (r : ℂ) := by
  rw [qExpansion_coeff_widthN N (g := (⇑F : ℍ → ℂ)) F.holo' (SlashInvariantFormClass.periodic_comp_ofComplex F
    one_mem_strictPeriods_SL) (ModularFormClass.bdd_at_infty F) n]
  split_ifs with h
  · exact hrat _
  · exact ⟨0, by simp⟩

def discE4CubeForm : ModularForm 𝒮ℒ 12 := (E₄.pow 3).mcast (by norm_num)

def E6sq : ModularForm 𝒮ℒ 12 := (E₆.pow 2).mcast (by norm_num)

def discForm : ModularForm 𝒮ℒ 12 := (1728 : ℂ)⁻¹ • (discE4CubeForm - E6sq)

@[scoped simp] private theorem coe_discForm : (⇑discForm : ℍ → ℂ) = Δ := by
  funext z
  rw [discForm, smul_apply, sub_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
  simp only [discE4CubeForm, E6sq, coe_mcast, coe_pow, Pi.pow_apply, smul_eq_mul]
  ring

theorem qExpansion_disc_rat_one (n : ℕ) :
    ∃ r : ℚ, (qExpansion 1 (⇑discForm : ℍ → ℂ)).coeff n = (r : ℂ) := by
  obtain ⟨p4, hp4⟩ := exists_map_of_rat qExpansion_E₄_rat
  obtain ⟨p6, hp6⟩ := exists_map_of_rat qExpansion_E₆_rat
  refine rat_of_exists_map ⟨PowerSeries.C (1728 : ℚ)⁻¹ * (p4 ^ 3 - p6 ^ 2), ?_⟩ n
  rw [discForm, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  simp only [discE4CubeForm, E6sq, ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, map_sub, map_pow, map_pow, hp4, hp6]
  congr 1
  simp

variable (K : IntermediateField ℚ ℂ)

variable {N K}

end Width

section Group

variable (N : ℕ)

private theorem conj_mem_Gamma (α : SL(2, ℤ)) {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma N) :
    α * g * α⁻¹ ∈ CongruenceSubgroup.Gamma N :=
  Subgroup.Normal.conj_mem (Gamma_normal N) g hg α

variable {N}

end Group

section Fricke

variable (N : ℕ) [NeZero N]

private theorem mdifferentiable_fricke {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke N v) := by
  obtain ⟨-, -, h3, -⟩ := WLight.frickeFunction_modularity_package N tauPair tauPair_spec
  exact h3 v hv

private theorem mdifferentiable_jf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
  intro τ
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ => E₄ τ ^ 3) τ := (E₄.holo' τ).pow 3
  exact h1.div (mdifferentiable_disc τ) (discriminant_ne_zero τ)

variable {N}

private def ev (t : (Fin 2 → ZMod N) → (Fin 2 → ZMod N)) (R : MvPolynomial (Idx N) (cyclotomicField N)) : ℍ → ℂ :=
  MvPolynomial.aeval (generatorFamily N t) (MvPolynomial.map (algebraMap (cyclotomicField N) ℂ) R)

omit [NeZero N] in
private theorem gen_id_mem (o : Idx N) : generatorFamily N id o ∈ generatorSet N := by
  cases o with
  | none => exact Set.mem_insert _ _
  | some v => exact Set.mem_insert_of_mem _ ⟨v.1, v.2, rfl⟩

omit [NeZero N] in
private theorem aeval_mem_adjoin (R : MvPolynomial (Idx N) ℂ) :
    MvPolynomial.aeval (generatorFamily N id) R ∈ Algebra.adjoin ℂ (generatorSet N) := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p o hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (Algebra.subset_adjoin (gen_id_mem o))

omit [NeZero N] in
private theorem ev_mem_adjoin (R : MvPolynomial (Idx N) (cyclotomicField N)) : ev id R ∈ Algebra.adjoin ℂ (generatorSet N) :=
  aeval_mem_adjoin _

private theorem adjoin_isDomain {a b : ℍ → ℂ} (ha : a ∈ Algebra.adjoin ℂ (generatorSet N))
    (hb : b ∈ Algebra.adjoin ℂ (generatorSet N)) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  obtain ⟨-, -, -, -, -, h6⟩ := WLight.levelN_structure_package N tauPair tauPair_spec (WW N) (WW_spec N)
    (fricke N) (fricke_spec N) jf jf_spec
  exact h6 a b ha hb hab

private theorem ev_prod_ne_zero {ι : Type*} (s : Finset ι) (Q : ι → MvPolynomial (Idx N) (cyclotomicField N))
    (hQ : ∀ i ∈ s, ev id (Q i) ≠ 0) : ev id (∏ i ∈ s, Q i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h0
      have h0' : ev id (Q a) * ev (N := N) id (∏ i ∈ s, Q i) = 0 := by
        rw [← h0]; simp [ev, map_mul]
      rcases adjoin_isDomain (ev_mem_adjoin _) (ev_mem_adjoin _) h0' with h | h
      · exact hQ a (Finset.mem_insert_self a s) h
      · exact ih (fun i hi => hQ i (Finset.mem_insert_of_mem hi)) h

private theorem exists_rat_combination (K : IntermediateField ℚ ℂ) {n M : ℕ} {Gi : Fin n → ℍ → ℂ}
    {G : ℍ → ℂ} (hGi : ∀ i, RatAt N K M (Gi i)) (hG : RatAt N K M G)
    (hmem : G ∈ Submodule.span ℂ (Set.range Gi)) :
    ∃ κ : Fin n → K, G = ∑ i, (κ i : ℂ) • Gi i := by
  classical
  by_cases hW : G ∈ Submodule.span K (Set.range Gi)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hW
    exact ⟨c, by rw [← hc]; rfl⟩
  exfalso
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ := exists_linearIndependent K (Set.range Gi)
  have hbfin : b.Finite := (Set.finite_range Gi).subset hb_sub
  have hGb : G ∉ b := fun h => hW (hb_span ▸ Submodule.subset_span h)
  have hGspan : G ∉ Submodule.span K b := by rwa [hb_span]
  have hins : LinearIndepOn K id (insert G b) := LinearIndepOn.id_insert hb_ind hGspan
  set sF : Finset (ℍ → ℂ) := (hbfin.insert G).toFinset with hsF
  have hcoe : (↑sF : Set (ℍ → ℂ)) = insert G b := Set.Finite.coe_toFinset _
  have hdata : ∀ f ∈ sF, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      Function.Periodic ((f * ModularForm.discriminant ^ M) ∘ UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty (f * ModularForm.discriminant ^ M) ∧
      ∀ n : ℕ, (UpperHalfPlane.qExpansion N (f * ModularForm.discriminant ^ M)).coeff n ∈ K := by
    intro f hf
    have hf' : f ∈ insert G b := by rwa [← hcoe, Finset.mem_coe]
    rcases hf' with rfl | hf'
    · exact ⟨hG.mdiff, hG.periodic, hG.bdd, hG.mem⟩
    · obtain ⟨i, rfl⟩ := hb_sub hf'
      exact ⟨(hGi i).mdiff, (hGi i).periodic, (hGi i).bdd, (hGi i).mem⟩
  have hind : LinearIndependent K (fun w : ↥(↑sF : Set (ℍ → ℂ)) => (w : ℍ → ℂ)) := by
    rw [hcoe]; exact hins
  have hC := WLight.linearIndependent_complex_of_qExpansion_rational N K sF M hdata hind
  rw [hcoe] at hC
  have hC' : LinearIndepOn ℂ id (insert G b) := hC
  have hnot := hC'.notMem_span_of_insert hGb
  rw [Set.image_id] at hnot
  apply hnot
  have hle : Submodule.span ℂ (Set.range Gi) ≤ Submodule.span ℂ b := by
    rw [Submodule.span_le]
    intro x hx
    have hxK : x ∈ Submodule.span K b := by rw [hb_span]; exact Submodule.subset_span hx
    exact Submodule.span_subset_span K ℂ b hxK
  exact hle hmem

omit [NeZero N] in
private theorem exists_ev_of_mem_adjoin {x : ℍ → ℂ} (hx : x ∈ Algebra.adjoin (cyclotomicField N) (generatorSet N)) :
    ∃ R : MvPolynomial (Idx N) (cyclotomicField N), ev id R = x := by
  classical
  rw [Algebra.adjoin_eq_range] at hx
  obtain ⟨R₀, rfl⟩ := hx
  have hsec : ∀ y : generatorSet N, ∃ o : Idx N, generatorFamily N id o = y := by
    rintro ⟨y, hy⟩
    rcases hy with rfl | ⟨v, hv, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨v, hv⟩, rfl⟩
  choose sec hsec using hsec
  refine ⟨MvPolynomial.rename sec R₀, ?_⟩
  rw [ev, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename]
  have : (generatorFamily N id ∘ sec) = Subtype.val := funext hsec
  rw [this]
  rfl

omit [NeZero N] in
private theorem coeff_map_mem (R : MvPolynomial (Idx N) (cyclotomicField N)) (m : Idx N →₀ ℕ) :
    (MvPolynomial.map (algebraMap (cyclotomicField N) ℂ) R).coeff m ∈ cyclotomicField N := by
  rw [MvPolynomial.coeff_map]; exact (R.coeff m).2

private theorem descent {m : ℕ} {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, G (g • τ) = G τ)
    (hpb : ∀ α : SL(2, ℤ), IsBoundedAtImInfty (cw G α * Δ ^ m))
    (hrat : RatAt N (cyclotomicField N) m G) :
    ∃ P Q : MvPolynomial (Idx N) (cyclotomicField N), ev id Q ≠ 0 ∧ G * ev id Q = ev id P := by
  classical
  set S : Set (ℍ → ℂ) := {F | ∃ α : SL(2, ℤ), F = cw G α} with hS
  have hGS : G ∈ S := ⟨1, (cw_one G).symm⟩
  have hhol : ∀ F ∈ S, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    rintro F ⟨α, rfl⟩; exact mdifferentiable_cw hG α
  have hpb' : ∀ F ∈ S, ∃ m : ℕ, IsBoundedAtImInfty (F * ModularForm.discriminant ^ m) := by
    rintro F ⟨α, rfl⟩; exact ⟨m, hpb α⟩
  have hst : ∀ γ : SL(2, ℤ), ∀ F ∈ S, (F ∘ (γ • ·)) ∈ S := by
    rintro γ F ⟨α, rfl⟩
    exact ⟨α * γ, by rw [cw_mul]; rfl⟩
  have hinvS : ∀ F ∈ S, ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, F (γ • τ) = F τ := by
    rintro F ⟨α, rfl⟩ γ hγ τ
    simp only [cw_apply]
    have : α • γ • τ = (α * γ * α⁻¹) • α • τ := by
      simp only [mul_smul, inv_smul_smul]
    rw [this]
    exact hinv _ (conj_mem_Gamma N α hγ) _
  obtain ⟨a, b, ha, hb, hb0, hGb⟩ := WLight.exists_levelFraction_of_stable_family N tauPair tauPair_spec
    (WW N) (WW_spec N) (fricke N) (fricke_spec N) jf jf_spec S hhol hpb' hst hinvS hGS
  have hpbG : ∀ γ : SL(2, ℤ), ∃ m : ℕ, IsBoundedAtImInfty ((G ∘ (γ • ·)) * ModularForm.discriminant ^ m) :=
    fun γ => ⟨m, hpb γ⟩
  obtain ⟨d, p, hprel⟩ := WLight.exists_monicRel_j_of_mdifferentiable_levelFraction N tauPair tauPair_spec
    (WW N) (WW_spec N) (fricke N) (fricke_spec N) jf jf_spec ha hb hb0 hG hGb hpbG
  obtain ⟨n, lam, Gi, Pi, Qi, di, pi, hGsum, hGimd, hPQ, hpiK, hGirel⟩ :=
    WLight.frickeFunction_intBaseChange N tauPair tauPair_spec (WW N) (WW_spec N) (fricke N)
      (fricke_spec N) jf jf_spec hG ha hb hb0 hGb p hprel
  have hPi : ∀ i, ∃ R : MvPolynomial (Idx N) (cyclotomicField N), ev id R = Pi i := fun i =>
    exists_ev_of_mem_adjoin (hPQ i).1
  have hQi : ∀ i, ∃ R : MvPolynomial (Idx N) (cyclotomicField N), ev id R = Qi i := fun i =>
    exists_ev_of_mem_adjoin (hPQ i).2.1
  choose Ph hPh using hPi
  choose Qh hQh using hQi
  have hrati : ∀ i, ∃ mi : ℕ, RatAt N (cyclotomicField N) mi (Gi i) := by
    intro i
    obtain ⟨mi, h1, h2, h3⟩ := WLight.exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction N
      tauPair tauPair_spec (WW N) (WW_spec N) (fricke N) (fricke_spec N) jf jf_spec (cyclotomicField N) rfl
      (hGimd i) (MvPolynomial.map (algebraMap (cyclotomicField N) ℂ) (Ph i))
      (MvPolynomial.map (algebraMap (cyclotomicField N) ℂ) (Qh i)) (coeff_map_mem _) (coeff_map_mem _)
      (by
        have := (hPQ i).2.2.1
        rwa [← hQh i] at this)
      (by
        have := (hPQ i).2.2.2
        rw [← hQh i, ← hPh i] at this
        exact this)
      ⟨di i, pi i, hpiK i, hGirel i⟩
    exact ⟨mi, (hGimd i), h1, h2, h3⟩
  choose mi hmi using hrati
  set M : ℕ := m + ∑ i, mi i with hM
  have hGM : RatAt N (cyclotomicField N) M G := hrat.of_le (Nat.le_add_right _ _)
  have hGiM : ∀ i, RatAt N (cyclotomicField N) M (Gi i) := fun i =>
    (hmi i).of_le (le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (mi j)) (Finset.mem_univ i))
      (Nat.le_add_left _ _))
  have hmem : G ∈ Submodule.span ℂ (Set.range Gi) := by
    rw [hGsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, hκ⟩ := exists_rat_combination (cyclotomicField N) hGiM hGM hmem
  refine ⟨∑ i, MvPolynomial.C (κ i) * Ph i * ∏ j ∈ Finset.univ.erase i, Qh j, ∏ i, Qh i, ?_, ?_⟩
  · exact ev_prod_ne_zero Finset.univ Qh fun i _ => by rw [hQh i]; exact (hPQ i).2.2.1
  · have hev_prod : ∀ (s : Finset (Fin n)), ev id (∏ j ∈ s, Qh j) = ∏ j ∈ s, Qi j := by
      intro s; simp only [ev, map_prod]; exact Finset.prod_congr rfl fun j _ => hQh j
    rw [hκ, hev_prod, Finset.sum_mul]
    simp only [ev, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.aeval_C, map_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (MvPolynomial.aeval (generatorFamily N id)) (MvPolynomial.map (algebraMap (cyclotomicField N) ℂ) (Ph i)) = Pi i := hPh i
    have h2 : ∀ j, (MvPolynomial.aeval (generatorFamily N id)) (MvPolynomial.map (algebraMap (cyclotomicField N) ℂ) (Qh j)) = Qi j :=
      hQh
    simp only [h1, h2]
    rw [← Finset.mul_prod_erase Finset.univ Qi (Finset.mem_univ i), ← (hPQ i).2.2.2]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [smul_one_smul, mul_assoc]
    rfl

end Fricke

section Companion

variable {N : ℕ} [NeZero N]

theorem one_mem_strictPeriods (N : ℕ) : (1 : ℝ) ∈ (Γ₁ℝ N).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples _

theorem exists_abm {k : ℤ} (hk : Even k) :
    ∃ a b m : ℕ, k + 4 * (a : ℤ) + 6 * (b : ℤ) = 12 * (m : ℤ) := by
  obtain ⟨r, rfl⟩ := hk
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨r.toNat, r.toNat, r.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hr]; ring
  · refine ⟨2 * (-r).toNat, (-r).toNat, (-r).toNat, ?_⟩
    have h : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [h]; ring

variable (a b : ℕ)

def Ek : ModularForm 𝒮ℒ ((a : ℤ) * 4 + (b : ℤ) * 6) := (E₄.pow a).mul (E₆.pow b)

theorem Ek_apply (τ : ℍ) : Ek a b τ = E₄ τ ^ a * E₆ τ ^ b := by
  simp [Ek, coe_mul, coe_pow]

theorem qExpansion_Ek_rat (n : ℕ) : ∃ r : ℚ, (qExpansion 1 (⇑(Ek a b) : ℍ → ℂ)).coeff n = (r : ℂ) := by
  obtain ⟨p4, hp4⟩ := exists_map_of_rat qExpansion_E₄_rat
  obtain ⟨p6, hp6⟩ := exists_map_of_rat qExpansion_E₆_rat
  refine rat_of_exists_map ⟨p4 ^ a * p6 ^ b, ?_⟩ n
  rw [Ek, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, map_mul, map_pow, map_pow, hp4, hp6]

variable {a b} (k : ℤ) (m : ℕ)

theorem exists_Ek_ne_zero : ∃ τ : ℍ, E₄ τ ^ a * E₆ τ ^ b ≠ 0 :=
  exists_Efun_ne_zero a b

omit [NeZero N] in
theorem Φ_mul_disc_fun (f : ModularForm (Γ₁ℝ N) k) :
    Φ (a := a) (b := b) k m f * Δ ^ m = ⇑f * ⇑(Ek a b) := by
  funext τ; simp only [Pi.mul_apply, Pi.pow_apply, ← Φ_mul_disc, Ek_apply]

variable (hk : k + 4 * (a : ℤ) + 6 * (b : ℤ) = 12 * (m : ℤ))
include hk

theorem crit_Φ (f : ModularForm (Γ₁ℝ N) k) :
    (∀ A : SL(2, ℤ), IsBoundedAtImInfty ((Φ (a := a) (b := b) k m f ∘ (A • ·)) * Δ ^ m)) ∧
      ∀ γ ∈ Gamma1 N, ∀ τ : ℍ, Φ (a := a) (b := b) k m f (γ • τ) = Φ (a := a) (b := b) k m f τ := by
  obtain ⟨-, -, h₃, h₄⟩ :=
    ModularFormMulE4E6.WeightLoweringCriterionMF.forward (Γ := Gamma1 N) (k := k) (a := a) (b := b)
      (m := m) hk (F := fun τ => Φ (a := a) (b := b) k m f τ) f
      (fun τ => Φ_mul_disc (a := a) (b := b) k m f τ)
  exact ⟨h₃, h₄⟩

omit hk in

theorem ratAt_Φ (f : ModularForm (Γ₁ℝ N) k) (c : ℕ → cyclotomicField N)
    (hf : ∀ n : ℕ, (qExpansion 1 (⇑f)).coeff n = (c n : ℂ)) :
    RatAt N (cyclotomicField N) m (Φ (a := a) (b := b) k m f) := by
  have hperf : Periodic ((⇑f : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N)
  have hperE : Periodic ((⇑(Ek a b) : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (Ek a b) one_mem_strictPeriods_SL
  have hbdf : IsBoundedAtImInfty (⇑f : ℍ → ℂ) := ModularFormClass.bdd_at_infty f
  have hbdE : IsBoundedAtImInfty (⇑(Ek a b) : ℍ → ℂ) := ModularFormClass.bdd_at_infty (Ek a b)
  refine ⟨mdifferentiable_Φ (a := a) (b := b) k m f, ?_, ?_, ?_⟩
  · rw [Φ_mul_disc_fun]
    exact periodic_mul (periodic_ofComplex_natCast hperf N) (periodic_ofComplex_natCast hperE N)
  · rw [Φ_mul_disc_fun]; exact hbdf.mul hbdE
  · intro n
    rw [Φ_mul_disc_fun, qExpansion_mul (analyticAt_cuspFunction_zero (natCast_pos N)
      (periodic_ofComplex_natCast hperf N) f.holo' hbdf) (analyticAt_cuspFunction_zero (natCast_pos N)
      (periodic_ofComplex_natCast hperE N) (Ek a b).holo' hbdE), PowerSeries.coeff_mul]
    refine sum_mem fun ij _ => mul_mem ?_ ?_
    · rw [qExpansion_coeff_widthN N (g := (⇑f : ℍ → ℂ)) f.holo' hperf hbdf]
      split_ifs
      · rw [hf]; exact SetLike.coe_mem _
      · exact zero_mem _
    · obtain ⟨r, hr⟩ := qExpansion_widthN_rat_of_levelOne N (Ek a b) (qExpansion_Ek_rat a b) ij.2
      rw [hr]; exact ratCast_mem r

end Companion

section Main

variable {N : ℕ} [NeZero N]

theorem exists_multSeries (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) (a b d : ℕ) :
    ∃ e : PowerSeries (cyclotomicField N),
      e.map (algebraMap (cyclotomicField N) ℂ) = qExpansion N (⇑(Ek a b) * Δ ^ d) ∧
      e.map (galoisRingHom N σ) = qExpansion N (⇑(Ek a b) * Δ ^ d) ∧
      qExpansion N (⇑(Ek a b) * Δ ^ d) ≠ 0 := by

  let F : ModularForm 𝒮ℒ (((a : ℤ) * 4 + (b : ℤ) * 6) + (d : ℤ) * 12) := (Ek a b).mul (discForm.pow d)
  have hF : (⇑F : ℍ → ℂ) = ⇑(Ek a b) * Δ ^ d := by
    simp only [F, coe_mul, coe_pow, coe_discForm]
  have hrat1 : ∀ n, ∃ r : ℚ, (qExpansion 1 (⇑F : ℍ → ℂ)).coeff n = (r : ℂ) := by
    obtain ⟨p, hp⟩ := exists_map_of_rat (qExpansion_Ek_rat a b)
    obtain ⟨q, hq⟩ := exists_map_of_rat qExpansion_disc_rat_one
    refine rat_of_exists_map ⟨p * q ^ d, ?_⟩
    rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, map_mul, map_pow, hp, hq]
  have hratN : ∀ n, ∃ r : ℚ, (qExpansion N (⇑F : ℍ → ℂ)).coeff n = (r : ℂ) :=
    qExpansion_widthN_rat_of_levelOne N F hrat1
  choose r hr using hratN
  refine ⟨PowerSeries.mk fun n => ⟨(r n : ℂ), ratCast_mem (r n)⟩, ?_, ?_, ?_⟩
  · rw [← hF]; ext n; simp [hr n]
  · rw [← hF]; ext n
    rw [PowerSeries.coeff_map, hr n, PowerSeries.coeff_mk, phiOf_ratCast N σ (r n) _ rfl]
  · rw [← hF]
    have hperN : Periodic ((⇑F : ℍ → ℂ) ∘ ofComplex) N :=
      periodic_ofComplex_natCast (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL) N
    rw [Ne, qExpansion_eq_zero_iff (natCast_pos N) hperN (f := (⇑F : ℍ → ℂ)) F.holo'
      (ModularFormClass.bdd_at_infty F)]
    intro h0
    obtain ⟨τ, hτ⟩ := exists_Efun_ne_zero a b
    have := congrFun h0 τ
    rw [hF] at this
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hτ (by rw [← Ek_apply]; exact h)
    · exact pow_ne_zero _ (discriminant_ne_zero τ) h

theorem main (k : ℤ) (hk : Even k) (σ : (cyclotomicField N) ≃ₐ[ℚ] (cyclotomicField N)) (f : ModularForm (Γ₁ℝ N) k) (c : ℕ → cyclotomicField N)
    (hf : ∀ n : ℕ, ModularFormClass.qCoeff f n = (c n : ℂ)) :
    ∃ f' : ModularForm (Γ₁ℝ N) k, ∀ n : ℕ, ModularFormClass.qCoeff f' n = ((σ (c n) : cyclotomicField N) : ℂ) := by
  classical
  have hf' : ∀ n : ℕ, (qExpansion 1 (⇑f)).coeff n = (c n : ℂ) := hf
  obtain ⟨a, b, m, habm⟩ := exists_abm hk

  set G : ℍ → ℂ := Φ (a := a) (b := b) k m f with hGdef
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := mdifferentiable_Φ (a := a) (b := b) k m f
  obtain ⟨h₃, h₄⟩ := crit_Φ k m habm f
  have hinv : ∀ g ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, G (g • τ) = G τ :=
    fun g hg τ => h₄ g (Gamma_le_Gamma1 N hg) τ
  have hpb : ∀ α : SL(2, ℤ), IsBoundedAtImInfty (cw G α * Δ ^ m) := fun α => h₃ α
  have hrat : RatAt N (cyclotomicField N) m G := ratAt_Φ k m f c hf'

  obtain ⟨P, Q, hQ0, hGQ⟩ := descent hG hinv hpb hrat

  obtain ⟨s, hs, hσ⟩ := exists_pow_of_aut N σ
  have hφ : ∀ z : cyclotomicField N, (z : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) →
      galoisRingHom N σ z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) ^ s :=
    fun z hz => phiOf_zeta N σ hσ z hz

  have hQ0' : MvPolynomial.aeval (fun o : Idx N => o.elim jf fun v => fricke N v.1)
      (Q.map (algebraMap (cyclotomicField N) ℂ)) ≠ 0 := hQ0
  have hid : ∀ τ : ℍ, f τ * (ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b) *
      MvPolynomial.aeval (fun o : Idx N => o.elim jf fun v => fricke N v.1) (Q.map (algebraMap (cyclotomicField N) ℂ)) τ =
      Δ τ ^ m * MvPolynomial.aeval (fun o : Idx N => o.elim jf fun v => fricke N v.1)
        (P.map (algebraMap (cyclotomicField N) ℂ)) τ := by
    intro τ
    have h1 := congrFun hGQ τ
    simp only [Pi.mul_apply] at h1
    change f τ * (E₄ τ ^ a * E₆ τ ^ b) * ev id Q τ = Δ τ ^ m * ev id P τ
    rw [Φ_mul_disc (a := a) (b := b) k m f τ, ← h1]
    ring

  obtain ⟨f', hQ'0, hid'⟩ := ModularForm.exists_gamma1_frickeRational_sigmaTransport N tauPair tauPair_spec
    (WW N) (WW_spec N) (fricke N) (fricke_spec N) jf jf_spec (cyclotomicField N) (kN_eq N) s hs (galoisRingHom N σ) hφ k a b m
    habm f P Q hQ0' hid

  obtain ⟨-, G', hG', hG'Q, m₁, hTdata⟩ :=
    ModularFunction.exists_mdifferentiable_sigmaTransport_of_frickeQuotient N tauPair tauPair_spec (WW N)
      (WW_spec N) (fricke N) (fricke_spec N) jf jf_spec (cyclotomicField N) (kN_eq N) s hs (galoisRingHom N σ) hφ G hG P Q hQ0'
      hGQ
  obtain ⟨⟨hper, hbd, hmem⟩, ⟨hper', hbd', hmem'⟩, hcoef⟩ := hTdata (m₁ + m) (Nat.le_add_right _ _)

  set Q' : ℍ → ℂ := MvPolynomial.aeval (fun o : Idx N => o.elim jf fun v => fricke N ![v.1 0, (s : ZMod N) * v.1 1])
    (Q.map (galoisRingHom N σ)) with hQ'def
  set P' : ℍ → ℂ := MvPolynomial.aeval (fun o : Idx N => o.elim jf fun v => fricke N ![v.1 0, (s : ZMod N) * v.1 1])
    (P.map (galoisRingHom N σ)) with hP'def
  have hQ'hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Q' := by
    rw [hQ'def]
    induction (Q.map (galoisRingHom N σ)) using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact mdifferentiable_const
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p o hp =>
        rw [map_mul, MvPolynomial.aeval_X]
        refine hp.mul ?_
        cases o with
        | none => exact mdifferentiable_jf
        | some v =>
            refine mdifferentiable_fricke N ?_
            intro h
            apply v.2
            have h0 : v.1 0 = 0 := by simpa using congrFun h 0
            have h1 : (s : ZMod N) * v.1 1 = 0 := by simpa using congrFun h 1
            have hu : IsUnit (s : ZMod N) := (ZMod.unitOfCoprime s hs).isUnit
            have h1' : v.1 1 = 0 := by simpa using hu.mul_left_cancel (h1.trans (mul_zero _).symm)
            funext i; fin_cases i <;> simp [h0, h1']
  have hG₁Q : Φ (a := a) (b := b) k m f' * Q' = P' := by
    funext τ
    have h1 := hid' τ
    simp only [Pi.mul_apply]
    apply mul_left_cancel₀ (pow_ne_zero m (discriminant_ne_zero τ))
    rw [← h1, Φ_mul_disc (a := a) (b := b) k m f' τ]
    ring
  have hG₁eq : Φ (a := a) (b := b) k m f' = G' := by
    have hdiff : ∀ τ : ℍ, (Φ (a := a) (b := b) k m f' - G') τ * Q' τ = 0 := by
      intro τ
      have e1 := congrFun hG₁Q τ
      have e2 := congrFun hG'Q τ
      simp only [Pi.mul_apply, Pi.sub_apply] at e1 e2 ⊢
      rw [sub_mul, e1, e2, sub_self]
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, Q' τ₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ'0 (funext hall)
    have := eq_zero_of_mul_eq_zero ((mdifferentiable_Φ (a := a) (b := b) k m f').sub hG') hQ'hol hdiff hτ₀
    exact sub_eq_zero.1 this

  have hRGM : RatAt N (cyclotomicField N) (m₁ + m) G := ⟨hG, hper, hbd, hmem⟩
  have hRG'M : RatAt N (cyclotomicField N) (m₁ + m) G' := ⟨hG', hper', hbd', hmem'⟩
  obtain ⟨p₁, hpι⟩ := hRGM.exists_map
  have hpφ : p₁.map (galoisRingHom N σ) = qExpansion N (G' * Δ ^ (m₁ + m)) := by
    ext n
    rw [PowerSeries.coeff_map]
    symm
    apply hcoef
    rw [← hpι, PowerSeries.coeff_map]
    rfl

  have hsplit : ∀ (g : ModularForm (Γ₁ℝ N) k), Φ (a := a) (b := b) k m g * Δ ^ (m₁ + m) =
      ⇑g * (⇑(Ek a b) * Δ ^ m₁) := by
    intro g
    rw [add_comm, pow_add, ← mul_assoc, Φ_mul_disc_fun]; ring
  obtain ⟨e, heι, heφ, he0⟩ := exists_multSeries (N := N) σ a b m₁

  have hperf : ∀ g : ModularForm (Γ₁ℝ N) k, Periodic ((⇑g : ℍ → ℂ) ∘ ofComplex) 1 := fun g =>
    SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_strictPeriods N)
  have hanf : ∀ g : ModularForm (Γ₁ℝ N) k, AnalyticAt ℂ (cuspFunction N (⇑g)) 0 := fun g =>
    analyticAt_cuspFunction_zero (natCast_pos N) (periodic_ofComplex_natCast (hperf g) N) g.holo'
      (ModularFormClass.bdd_at_infty g)
  let F : ModularForm 𝒮ℒ (((a : ℤ) * 4 + (b : ℤ) * 6) + (m₁ : ℤ) * 12) := (Ek a b).mul (discForm.pow m₁)
  have hFcoe : (⇑F : ℍ → ℂ) = ⇑(Ek a b) * Δ ^ m₁ := by
    simp only [F, coe_mul, coe_pow, coe_discForm]
  have hanE : AnalyticAt ℂ (cuspFunction N (⇑(Ek a b) * Δ ^ m₁)) 0 := by
    rw [← hFcoe]
    exact analyticAt_cuspFunction_zero (natCast_pos N) (periodic_ofComplex_natCast
      (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL) N) (f := (⇑F : ℍ → ℂ))
      F.holo' (ModularFormClass.bdd_at_infty F)

  set Sf : PowerSeries (cyclotomicField N) := PowerSeries.mk fun n => if (N : ℕ) ∣ n then c (n / N) else 0 with hSf
  have hSfι : Sf.map (algebraMap (cyclotomicField N) ℂ) = qExpansion N (⇑f) := by
    ext n
    rw [PowerSeries.coeff_map, hSf, PowerSeries.coeff_mk,
      qExpansion_coeff_widthN N (g := (⇑f : ℍ → ℂ)) f.holo' (hperf f) (ModularFormClass.bdd_at_infty f)]
    split_ifs with h
    · rw [hf']; rfl
    · simp

  have hprod : Sf * e = p₁ := by
    apply PowerSeries.map_injective (algebraMap (cyclotomicField N) ℂ) Subtype.val_injective
    rw [map_mul, hSfι, heι, hpι, hsplit f, qExpansion_mul (hanf f) hanE]

  have hf'exp : qExpansion N (⇑f') = Sf.map (galoisRingHom N σ) := by
    have h1 : qExpansion N (⇑f') * qExpansion N (⇑(Ek a b) * Δ ^ m₁) =
        Sf.map (galoisRingHom N σ) * qExpansion N (⇑(Ek a b) * Δ ^ m₁) := by
      rw [← qExpansion_mul (hanf f') hanE, ← hsplit f', hG₁eq, ← hpφ, ← heφ, ← map_mul, hprod]
    exact mul_right_cancel₀ he0 h1
  refine ⟨f', fun n => ?_⟩
  have hw := qExpansion_coeff_widthN N (g := (⇑f' : ℍ → ℂ)) f'.holo' (hperf f')
    (ModularFormClass.bdd_at_infty f') (N * n)
  rw [ite_eq_left (dvd_mul_right N n), Nat.mul_div_cancel_left _ (NeZero.pos N)] at hw
  change (qExpansion 1 (⇑f')).coeff n = _
  rw [← hw, hf'exp, PowerSeries.coeff_map, hSf, PowerSeries.coeff_mk,
    ite_eq_left (dvd_mul_right N n), Nat.mul_div_cancel_left _ (NeZero.pos N), phiOf_apply]

end Main

end GammaOneGaloisModularEven

end AlgEquivApplyPrelude

/-- **Row D2b-1** (pin `S_` 913): Galois conjugation of `q`-coefficients, even weight. -/
theorem ModularForm.exists_gamma1_qCoeff_eq_algEquiv_apply_of_even (N : ℕ) [NeZero N] (k : ℤ)
    (hk : Even k) (K : IntermediateField ℚ ℂ)
    (hK : K = IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    (σ : ↥K ≃ₐ[ℚ] ↥K) (f : ModularForm (CongruenceSubgroup.Gamma1 N) k) (c : ℕ → ↥K)
    (hf : ∀ m : ℕ, ModularFormClass.qCoeff f m = (c m : ℂ)) :
    ∃ f' : ModularForm (CongruenceSubgroup.Gamma1 N) k,
      ∀ m : ℕ, ModularFormClass.qCoeff f' m = (σ (c m) : ℂ) := by
  subst hK
  exact AlgEquivApplyPrelude.GammaOneGaloisModularEven.main (N := N) k hk σ f c hf

namespace AlgEquivApplyPrelude

namespace GammaOneGaloisModularAllWeights

section QExp

variable {N : ℕ} {k : ℤ}

theorem one_mem_strictPeriods (N : ℕ) : (1 : ℝ) ∈ (Γ₁ℝ N).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples _

theorem coe_eq_of_qExpansion_eq [NeZero N] {F G : Type*} [FunLike F ℍ ℂ] [FunLike G ℍ ℂ] {a b : ℤ}
    [ModularFormClass F (Γ₁ℝ N) a] [ModularFormClass G (Γ₁ℝ N) b] (f : F) (g : G)
    (h : qExpansion 1 (⇑f) = qExpansion 1 (⇑g)) : (⇑f : ℍ → ℂ) = ⇑g := by
  funext τ
  have hf := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
  have hg := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_strictPeriods N))
    (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) τ
  rw [h] at hf
  exact hf.unique hg

theorem coe_mulModularForm {a b : ℤ} (f : ModularForm (Γ₁ℝ N) a) (g : ModularForm (Γ₁ℝ N) b) :
    (⇑(f.mul g) : ℍ → ℂ) = ⇑f * ⇑g := rfl

theorem qExpansion_mulModularForm {a b : ℤ} (f : ModularForm (Γ₁ℝ N) a) (g : ModularForm (Γ₁ℝ N) b) :
    qExpansion 1 (⇑(f.mul g)) = qExpansion 1 (⇑f) * qExpansion 1 (⇑g) := by
  rw [coe_mulModularForm]
  exact ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods N) f g

end QExp

section Transport

variable (K : IntermediateField ℚ ℂ) (N : ℕ) (k : ℤ)

abbrev ι : ↥K →+* ℂ := algebraMap ↥K ℂ

def Stab : Prop :=
  ∀ (σ : ↥K ≃ₐ[ℚ] ↥K) (f : ModularForm (Γ₁ℝ N) k) (p : PowerSeries ↥K),
    qExpansion 1 (⇑f) = p.map (ι K) →
      ∃ f' : ModularForm (Γ₁ℝ N) k, qExpansion 1 (⇑f') = (p.map (σ : ↥K →+* ↥K)).map (ι K)

variable {K N k}

theorem stab_of_forall_eq_zero (h : ∀ f : ModularForm (Γ₁ℝ N) k, f = 0) : Stab K N k := by
  intro σ f p hp
  refine ⟨0, ?_⟩
  have hp0 : p = 0 := by
    apply PowerSeries.map_injective (ι K) (algebraMap ↥K ℂ).injective
    rw [← hp, h f, FunLike.coe_zero, qExpansion_zero, map_zero]
  rw [FunLike.coe_zero, qExpansion_zero, hp0, map_zero, map_zero]

theorem stab_of_even [NeZero N]
    (hK : K = IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    (hk : Even k) : Stab K N k := by
  intro σ f p hp
  obtain ⟨f', hf'⟩ := ModularForm.exists_gamma1_qCoeff_eq_algEquiv_apply_of_even N k hk K hK σ f
    (fun m => PowerSeries.coeff m p) (fun m => by
      show PowerSeries.coeff m (qExpansion 1 (⇑f)) = _
      rw [hp, PowerSeries.coeff_map]; rfl)
  refine ⟨f', ?_⟩
  ext m
  have := hf' m
  simp only [ModularFormClass.qCoeff] at this
  rw [this, PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.coe_coe]
  rfl

end Transport

theorem isBoundedAtImInfty_of_mul_self {g : ℍ → ℂ} (h : IsBoundedAtImInfty (g * g)) :
    IsBoundedAtImInfty g := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at h ⊢
  obtain ⟨C, A, hC⟩ := h
  refine ⟨Real.sqrt C, A, fun τ hτ => ?_⟩
  have h1 : ‖g τ‖ * ‖g τ‖ ≤ C := by simpa [norm_mul] using hC τ hτ
  calc ‖g τ‖ = Real.sqrt (‖g τ‖ * ‖g τ‖) := (Real.sqrt_mul_self (norm_nonneg _)).symm
    _ ≤ Real.sqrt C := Real.sqrt_le_sqrt h1

section OddStep

variable (K : IntermediateField ℚ ℂ) {N : ℕ} {k : ℤ} [NeZero N]

theorem stab_of_anchor {w : ℤ} (E : ModularForm (Γ₁ℝ N) w) (hE : E ≠ 0)
    (e : PowerSeries ℤ) (hEe : ModularCurve.IsIntegralQExp (⇑E) e)
    (h1 : Stab K N (k + w)) (h2 : Stab K N (k + k)) : Stab K N k := by
  classical
  intro σ f p hp

  set eK : PowerSeries ↥K := e.map (Int.castRingHom ↥K) with heK
  have hEe' : e.map (Int.castRingHom ℂ) = qExpansion 1 (⇑E) := hEe
  have heKι : eK.map (ι K) = qExpansion 1 (⇑E) := by
    rw [← hEe']
    ext n
    simp [heK, PowerSeries.coeff_map]
  have heKσ : eK.map (σ : ↥K →+* ↥K) = eK := by
    ext n
    simp [heK, PowerSeries.coeff_map]
  set φh : PowerSeries ℂ := (p.map (σ : ↥K →+* ↥K)).map (ι K) with hφh

  have hfE : qExpansion 1 (⇑(f.mul E)) = (p * eK).map (ι K) := by
    rw [qExpansion_mulModularForm, map_mul, hp, heKι]
  have hff : qExpansion 1 (⇑(f.mul (f))) =
      (p * p).map (ι K) := by
    rw [qExpansion_mulModularForm, map_mul, hp]
  obtain ⟨G, hG⟩ := h1 σ (f.mul E) (p * eK) hfE
  obtain ⟨H, hH⟩ := h2 σ (f.mul (f)) (p * p) hff
  have hQE : qExpansion 1 (⇑E) ≠ 0 := fun h =>
    hE ((ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods N) E).mp h)
  have hG' : qExpansion 1 (⇑G) = φh * qExpansion 1 (⇑E) := by
    rw [hG, map_mul, map_mul, heKσ, heKι]
  have hH' : qExpansion 1 (⇑H) = φh * φh := by
    rw [hH, map_mul, map_mul]

  have hval : ∀ τ : ℍ, G τ * G τ = H τ * E τ * E τ := by
    have hq : qExpansion 1 (⇑(G.mul G)) =
        qExpansion 1 (⇑((H.mul E).mul E)) := by
      rw [qExpansion_mulModularForm, qExpansion_mulModularForm, qExpansion_mulModularForm,
        hG', hH']
      ring
    have hfun := coe_eq_of_qExpansion_eq _ _ hq
    intro τ
    have hτ := congrFun hfun τ
    simpa [coe_mulModularForm, mul_assoc] using hτ

  have hEfun : (⇑E : ℍ → ℂ) ≠ 0 := by
    intro h0
    exact hE ((FunLike.coe_zero_iff E).mp h0)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, E τ₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hEfun (funext hcon)
  have hEhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑E) := ModularFormClass.holo E
  have hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑G) := ModularFormClass.holo G
  have hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑H) := ModularFormClass.holo H
  let cc : ℕ → ℍ → ℂ := fun i => if i = 0 then -⇑H else 0
  have hcc : ∀ i < 2, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cc i) := by
    intro i _
    by_cases hi : i = 0
    · simpa [cc, hi] using hHhol.neg
    · have h__af := (mdifferentiable_const : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun _ : ℍ => (0 : ℂ))
      simp [cc, hi] at h__af ⊢
      exact h__af
  have hrel : (⇑G) ^ 2 + ∑ i ∈ Finset.range 2, cc i * (⇑E) ^ (2 - i) * (⇑G) ^ i = 0 := by
    funext τ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.zero_apply, cc, ite_true, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, Pi.neg_apply]
    rw [pow_two, hval τ]; ring
  obtain ⟨φ, hφhol, hφE⟩ := WLight.exists_mdifferentiable_div_of_monicRel hGhol hEhol hEfun hcc hrel
  have hφE' : ∀ τ : ℍ, φ τ * E τ = G τ := fun τ => congrFun hφE τ

  have hφsq : ∀ τ : ℍ, φ τ * φ τ = H τ := by
    have hzero : ∀ τ : ℍ, (φ τ * φ τ - H τ) * (E τ * E τ) = 0 := by
      intro τ
      have h := hval τ
      rw [← hφE' τ] at h
      linear_combination h
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => φ τ * φ τ - H τ) := (hφhol.mul hφhol).sub hHhol
    have hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => E τ * E τ) := hEhol.mul hEhol
    have := eq_zero_of_mul_eq_zero hdiff hv hzero (τ₀ := τ₀) (mul_ne_zero hτ₀ hτ₀)
    intro τ
    exact sub_eq_zero.mp (congrFun this τ)

  have hinv : ∀ γ ∈ Gamma1 N, φ ∣[k] γ = φ := by
    intro γ hγ
    have hGγ : (⇑G : ℍ → ℂ) ∣[k + w] γ = ⇑G := by
      have := SlashInvariantForm.slash_action_eqn G (γ : GL (Fin 2) ℝ) (Subgroup.mem_map_of_mem _ hγ)
      simpa [ModularForm.SL_slash] using this
    have hEγ : (⇑E : ℍ → ℂ) ∣[w] γ = ⇑E := by
      have := SlashInvariantForm.slash_action_eqn E (γ : GL (Fin 2) ℝ) (Subgroup.mem_map_of_mem _ hγ)
      simpa [ModularForm.SL_slash] using this
    have hprod : (φ ∣[k] γ) * ⇑E = φ * ⇑E := by
      have h := ModularForm.mul_slash_SL2 k w γ φ ⇑E
      rw [hEγ, hφE, hGγ] at h
      rw [hφE]; exact h.symm
    have hzero : ∀ τ : ℍ, ((φ ∣[k] γ) τ - φ τ) * E τ = 0 := by
      intro τ
      have := congrFun hprod τ
      simp only [Pi.mul_apply] at this
      linear_combination this
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => (φ ∣[k] γ) τ - φ τ) := by
      have h₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (φ ∣[k] γ) := by
        rw [ModularForm.SL_slash]; exact hφhol.slash k _
      exact h₁.sub hφhol
    have := eq_zero_of_mul_eq_zero hdiff hEhol hzero hτ₀
    funext τ
    exact sub_eq_zero.mp (by simpa using congrFun this τ)

  have hcusp : ∀ A : SL(2, ℤ), IsBoundedAtImInfty (φ ∣[k] A) := by
    intro A
    apply isBoundedAtImInfty_of_mul_self
    have hφφ : φ * φ = ⇑H := funext fun τ => hφsq τ
    have h := ModularForm.mul_slash_SL2 k k A φ φ
    rw [hφφ] at h
    rw [← h]
    exact ModularFormClass.bdd_at_infty_slash H A

  let φC : ModularForm (Γ₁ℝ N) k :=
    { toFun := φ
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        have := hinv γ hγ
        rwa [ModularForm.SL_slash] at this
      holo' := hφhol
      bdd_at_cusps' := fun {c} hc =>
        (OnePoint.isBoundedAt_iff_forall_SL2Z
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)).mpr fun A _ => hcusp A }
  refine ⟨φC, ?_⟩
  have hprod : qExpansion 1 (⇑φC) * qExpansion 1 (⇑E) = φh * qExpansion 1 (⇑E) := by
    rw [← hG', ← qExpansion_mulModularForm, coe_mulModularForm]
    exact congrArg (qExpansion 1) hφE
  exact mul_right_cancel₀ hQE hprod

end OddStep

section Assembly

variable (N : ℕ)

def cyclotomicField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))}

theorem anchor [NeZero N] (h10 : (1 : ZMod N) ≠ 0) (h11 : (1 : ZMod N) ≠ -1) :
    ∃ (E : ModularForm (Γ₁ℝ N) ((3 : ℕ) : ℤ)) (e : PowerSeries ℤ), E ≠ 0 ∧
      ModularCurve.IsIntegralQExp (⇑E) e := by
  classical
  obtain ⟨G, hG, -⟩ := ModularCurve.exists_gamma1_eisenstein_isIntegralQExp_and_slash_eq N 3 le_rfl
  have hint := hG 1 h10
  refine ⟨G 1, _, ?_, hint⟩
  rw [ModularCurve.IsIntegralQExp] at hint
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) hint
  rw [h0, FunLike.coe_zero, qExpansion_zero, map_zero, PowerSeries.coeff_map,
    PowerSeries.coeff_mk] at h1
  simp [Nat.divisors_one, Finset.filter_singleton, h11] at h1

theorem neg_one_mem_Gamma1 (hN : N ∣ 2) : (-1 : SL(2, ℤ)) ∈ Gamma1 N := by
  rw [Gamma1_mem]
  have h2 : ((2 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff 2 N).mpr hN
  have hneg : ((-1 : ℤ) : ZMod N) = 1 := by
    have h11 : (1 : ZMod N) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    push_cast
    linear_combination -h11
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_neg, hneg]

theorem neg_one_mem_Gamma1GL (hN : N ∣ 2) : (-1 : GL (Fin 2) ℝ) ∈ Γ₁ℝ N := by
  refine Subgroup.mem_map.mpr ⟨-1, neg_one_mem_Gamma1 N hN, ?_⟩
  ext i j
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;> simp [Units.val_neg]

theorem stab_all [NeZero N] (k : ℤ) : Stab (cyclotomicField N) N k := by
  rcases Int.even_or_odd k with hk | hk
  · exact stab_of_even rfl hk
  by_cases hN : N ∣ 2
  ·
    refine stab_of_forall_eq_zero fun f => ?_
    have h := ModularForm.eq_zero_of_neg_one_mem (neg_one_mem_Gamma1GL N hN) hk
      (f)
    have hcoe : (⇑f : ℍ → ℂ) = 0 := by
      rw [h, FunLike.coe_zero]
    exact DFunLike.ext' (by rw [hcoe, FunLike.coe_zero])
  ·
    have h10 : (1 : ZMod N) ≠ 0 := by
      intro h
      have hN1 : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h)
      exact hN ((Nat.dvd_one.mp hN1).symm ▸ one_dvd 2)
    have h11 : (1 : ZMod N) ≠ -1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_two, ← one_add_one_eq_two]
        nth_rewrite 2 [h]
        exact add_neg_cancel 1
      exact hN ((ZMod.natCast_eq_zero_iff 2 N).mp h2)
    obtain ⟨E, e, hE0, hEe⟩ := anchor N h10 h11
    have hk3 : Even (k + ((3 : ℕ) : ℤ)) := by
      push_cast
      exact hk.add_odd ⟨1, by norm_num⟩
    exact stab_of_anchor (cyclotomicField N) E hE0 e hEe (stab_of_even rfl hk3) (stab_of_even rfl ⟨k, rfl⟩)

theorem main [NeZero N] (k : ℤ) (σ : ↥(cyclotomicField N) ≃ₐ[ℚ] ↥(cyclotomicField N)) (f : ModularForm (Γ₁ℝ N) k)
    (c : ℕ → ↥(cyclotomicField N)) (hf : ∀ m : ℕ, ModularFormClass.qCoeff f m = (c m : ℂ)) :
    ∃ f' : ModularForm (Γ₁ℝ N) k, ∀ m : ℕ, ModularFormClass.qCoeff f' m = (σ (c m) : ℂ) := by
  have hp : qExpansion 1 (⇑f) = (PowerSeries.mk c).map (ι (cyclotomicField N)) := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact hf m
  obtain ⟨f', hf'⟩ := stab_all N k σ f (PowerSeries.mk c) hp
  refine ⟨f', fun m => ?_⟩
  show PowerSeries.coeff m (qExpansion 1 (⇑f')) = _
  rw [hf', PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk, RingHom.coe_coe]
  rfl

end Assembly

end GammaOneGaloisModularAllWeights

end AlgEquivApplyPrelude

/-- **Row D2b-2** (pin `S_` 341): Galois conjugation of `q`-coefficients, all weights. -/
theorem ModularForm.exists_gamma1_qCoeff_eq_algEquiv_apply (N : ℕ) [NeZero N] (k : ℤ)
    (K : IntermediateField ℚ ℂ)
    (hK : K = IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    (σ : ↥K ≃ₐ[ℚ] ↥K) (f : ModularForm (CongruenceSubgroup.Gamma1 N) k) (c : ℕ → ↥K)
    (hf : ∀ m : ℕ, ModularFormClass.qCoeff f m = (c m : ℂ)) :
    ∃ f' : ModularForm (CongruenceSubgroup.Gamma1 N) k,
      ∀ m : ℕ, ModularFormClass.qCoeff f' m = (σ (c m) : ℂ) := by
  subst hK
  exact AlgEquivApplyPrelude.GammaOneGaloisModularAllWeights.main N k σ f c hf

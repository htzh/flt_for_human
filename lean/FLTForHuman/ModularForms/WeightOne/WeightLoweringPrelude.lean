/-
  The shared weight-lowering prelude (`SET-AF128` order D1).

    The analysis and row-action vocabulary the pin's weight-lowering nodes share:
    `disc_ne_zero`, the `E₄`/`E₆`/`Δ` slash and smoothness lemmas, the row action `cw`, the
    `ZMod N` row-index action `vm`/`idxMap`, and the `j`/fricke rational functions. It is the
    port's `WLightS11` prelude (`Gamma1Basis.lean:120-361`), which is `private` there and
    therefore not importable.

  FLT provenance, pinned `aa2d8b3`: these are the preamble declarations of
  `P2M/Sol/S_CuspForm_span_frickeRational_E4_pow_E6_pow_eq_top.lean` and of its `ModularForm`
  twin, i.e. of the SET-AF128 `ModularForm` twin column.

  ## Port deltas

  * Copied from `Gamma1Basis.lean:120-361` with `private` dropped, so that the `ModularForm`
    nodes of the column can use it: a `private` declaration is not importable (FR-0242 one level
    down, the same shape as the set note's registered shadow). **The cuspidal twins keep their
    `private` copies untouched** — `Gamma1Basis` is frozen and this module does not rebase it;
    the duplication is recorded, not removed.
  * Four facts that the port has only under `X1DiamondRational` (`mdifferentiable_disc`,
    `isBoundedAtImInfty_disc`, `natCast_pos`, `analyticAt_disc`) are re-exported at the end so
    that consumers need exactly one `open`.
  * `v4.34.0` spellings inherited from the ported twin.

  **No `spec-pin:` wire on purpose.** This module is not a transcription of a pin file: it is the
  port's `WLightS11` *private* prelude re-hosted, and its declarations are checked where they are
  pin rows — inside `ModularFormSpanFrickeRational` (the pin's `ModularForm` span node, `check_port`
  124 ok / 0 mismatch). Wiring it here would diff these copies against pin statements written with
  the pin's section variables, which is a spelling difference, not a content one.
-/
import FLTForHuman.ModularForms.WeightOne.Gamma1Basis
import FLTForHuman.ModularForms.WeightOne.Defs.PeriodPair
import FLTForHuman.ModularForms.WeightOne.LevelN

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Complex Real UpperHalfPlane ModularForm CongruenceSubgroup Function Filter
open scoped Real Manifold MatrixGroups ModularForm Topology UpperHalfPlane
open X1DiamondRational UpperHalfPlaneAux WLight

namespace WeightLoweringPrelude


open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function Filter
open scoped Real Manifold MatrixGroups ModularForm Topology

local notation "Δ" => ModularForm.discriminant

theorem disc_ne_zero (τ : ℍ) : Δ τ ≠ 0 := discriminant_ne_zero τ

theorem mdifferentiable_E₄ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := E₄.holo'

theorem mdifferentiable_E₆ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₆ : ℍ → ℂ) := E₆.holo'

theorem exists_E₄_ne_zero : ∃ τ : ℍ, E₄ τ ≠ 0 := by
  by_contra h
  push Not at h
  have : (E₄ : ModularForm 𝒮ℒ 4) = 0 := DFunLike.ext _ _ fun τ => by simpa using h τ
  exact EisensteinSeries.E_ne_zero (by norm_num) ⟨2, rfl⟩ this

theorem exists_E₆_ne_zero : ∃ τ : ℍ, E₆ τ ≠ 0 := by
  by_contra h
  push Not at h
  have : (E₆ : ModularForm 𝒮ℒ 6) = 0 := DFunLike.ext _ _ fun τ => by simpa using h τ
  exact EisensteinSeries.E_ne_zero (by norm_num) ⟨3, rfl⟩ this

theorem exists_Efun_ne_zero (a b : ℕ) : ∃ τ : ℍ, E₄ τ ^ a * E₆ τ ^ b ≠ 0 := by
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

theorem mem_SL (A : SL(2, ℤ)) : (A : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨A, rfl⟩

theorem E₄_smul (A : SL(2, ℤ)) (τ : ℍ) :
    E₄ (A • τ) = denom (A : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ := by
  have := SlashInvariantForm.slash_action_eqn'' E₄ (Γ := 𝒮ℒ) (γ := (A : GL (Fin 2) ℝ)) (mem_SL A) τ
  rw [← ModularGroup.sl_moeb] at this
  exact_mod_cast this

theorem E₆_smul (A : SL(2, ℤ)) (τ : ℍ) :
    E₆ (A • τ) = denom (A : GL (Fin 2) ℝ) τ ^ (6 : ℤ) * E₆ τ := by
  have := SlashInvariantForm.slash_action_eqn'' E₆ (Γ := 𝒮ℒ) (γ := (A : GL (Fin 2) ℝ)) (mem_SL A) τ
  rw [← ModularGroup.sl_moeb] at this
  exact_mod_cast this

theorem disc_smul (A : SL(2, ℤ)) (τ : ℍ) :
    Δ (A • τ) = denom (A : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * Δ τ := by
  have := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (Γ := 𝒮ℒ)
    (γ := (A : GL (Fin 2) ℝ)) (mem_SL A) τ
  rw [CuspForm.coe_discriminant, ← ModularGroup.sl_moeb] at this
  exact this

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

theorem mdifferentiable_inv {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (h0 : ∀ τ : ℍ, g τ ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => (g τ)⁻¹) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 := UpperHalfPlane.mdifferentiable_iff.1 hg
  exact (h1.inv fun z _ => h0 _).congr fun z _ => by simp [comp_apply]

theorem mdifferentiable_div_disc_pow {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (r : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => g τ / Δ τ ^ r) := by
  have := hg.mul (mdifferentiable_inv (mdifferentiable_disc.pow r) fun τ => pow_ne_zero _ (disc_ne_zero τ))
  exact this

abbrev Idx (N : ℕ) : Type := Option {v : Fin 2 → ZMod N // v ≠ 0}

def ds {N : ℕ} (s : ℕ) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N := ![v 0, (s : ZMod N) * v 1]

def redN {N : ℕ} (γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (γ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod N)

def vm {N : ℕ} (γ : SL(2, ℤ)) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N := Matrix.vecMul v (redN γ)

theorem redN_eq {N : ℕ} (γ : SL(2, ℤ)) :
    redN (N := N) γ = (Int.castRingHom (ZMod N)).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) := rfl

theorem redN_mul {N : ℕ} (γ γ' : SL(2, ℤ)) : redN (N := N) (γ * γ') = redN γ * redN γ' := by
  rw [redN_eq, redN_eq, redN_eq, Matrix.SpecialLinearGroup.coe_mul, map_mul]

theorem redN_one {N : ℕ} : redN (N := N) 1 = 1 := by
  rw [redN, Matrix.SpecialLinearGroup.coe_one]; simp

theorem vm_mul {N : ℕ} (γ γ' : SL(2, ℤ)) (v : Fin 2 → ZMod N) : vm (γ * γ') v = vm γ' (vm γ v) := by
  simp only [vm, redN_mul, Matrix.vecMul_vecMul]

theorem vm_one {N : ℕ} (v : Fin 2 → ZMod N) : vm (N := N) 1 v = v := by simp [vm, redN_one]

theorem vm_ne_zero {N : ℕ} (γ : SL(2, ℤ)) {v : Fin 2 → ZMod N} (hv : v ≠ 0) : vm γ v ≠ 0 := by
  intro h
  apply hv
  have : vm γ⁻¹ (vm γ v) = v := by rw [← vm_mul, mul_inv_cancel, vm_one]
  rw [← this, h, vm, Matrix.zero_vecMul]

def idxMap {N : ℕ} (α : SL(2, ℤ)) : Idx N → Idx N :=
  fun o => o.map fun v => ⟨vm α v.1, vm_ne_zero α v.2⟩

def cw (G : ℍ → ℂ) (α : SL(2, ℤ)) : ℍ → ℂ := fun τ => G (α • τ)

theorem cw_apply (G : ℍ → ℂ) (α : SL(2, ℤ)) (τ : ℍ) : cw G α τ = G (α • τ) := rfl

theorem cw_mul (G : ℍ → ℂ) (α β : SL(2, ℤ)) : cw G (α * β) = cw (cw G α) β := by
  funext τ; simp [cw, mul_smul]

theorem cw_one (G : ℍ → ℂ) : cw G 1 = G := by funext τ; simp [cw]

theorem cw_eq_slash (G : ℍ → ℂ) (α : SL(2, ℤ)) : cw G α = G ∣[(0 : ℤ)] α := by
  funext τ
  rw [ModularForm.SL_slash_apply, cw_apply, neg_zero, zpow_zero, mul_one]

theorem mdifferentiable_cw {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (α : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cw G α) := by
  rw [cw_eq_slash, ModularForm.SL_slash]; exact hG.slash _ _

def cwAlgHom (α : SL(2, ℤ)) : (ℍ → ℂ) →ₐ[ℂ] (ℍ → ℂ) where
  toFun G := cw G α
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem cw_mul_fun (G G' : ℍ → ℂ) (α : SL(2, ℤ)) : cw (G * G') α = cw G α * cw G' α := rfl

theorem cw_aeval {ι : Type} (g : ι → ℍ → ℂ) (R : MvPolynomial ι ℂ) (α : SL(2, ℤ)) :
    cw (MvPolynomial.aeval g R) α = MvPolynomial.aeval (fun i => cw (g i) α) R := by
  have := MvPolynomial.comp_aeval g (cwAlgHom α)
  exact congrArg (fun F => F R) this

theorem fricke_eq {N : ℕ} (L : ℍ → PeriodPair) (W : (Fin 2 → ZMod N) → ℍ → ℂ)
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

theorem fricke_smul {N : ℕ} [NeZero N] (L : ℍ → PeriodPair) (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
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

theorem mdifferentiable_fricke {N : ℕ} [NeZero N] (L : ℍ → PeriodPair)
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

theorem mdifferentiable_jf (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
  have : jf = fun τ => E₄ τ ^ 3 / Δ τ := funext hjf
  rw [this]
  intro τ
  exact ((E₄.holo' τ).pow 3).div (mdifferentiable_disc τ) (discriminant_ne_zero τ)

theorem jf_smul (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) (α : SL(2, ℤ)) (τ : ℍ) :
    jf (α • τ) = jf τ := by
  have hd : denom (α : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ τ
  have hΔ : Δ τ ≠ 0 := discriminant_ne_zero τ
  rw [hjf, hjf, disc_smul, E₄_smul]
  field_simp

theorem E₄_cube_eq (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) (τ : ℍ) :
    E₄ τ ^ 3 = jf τ * Δ τ := by
  rw [hjf]; field_simp [disc_ne_zero τ]

theorem E₆_sq_eq (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) (τ : ℍ) :
    E₆ τ ^ 2 = (jf τ - 1728) * Δ τ := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq τ
  rw [hjf, sub_mul, div_mul_cancel₀ _ (disc_ne_zero τ)]
  linear_combination (1728 : ℂ) * h

theorem exists_jf_ne_zero (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    ∃ τ : ℍ, jf τ ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_E₄_ne_zero
  exact ⟨τ, fun h => pow_ne_zero 3 hτ (by rw [E₄_cube_eq jf hjf, h, zero_mul])⟩

theorem exists_jf_sub_ne_zero (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    ∃ τ : ℍ, jf τ - 1728 ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_E₆_ne_zero
  exact ⟨τ, fun h => pow_ne_zero 2 hτ (by rw [E₆_sq_eq jf hjf, h, zero_mul])⟩


theorem mdifferentiable_disc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Δ : ℍ → ℂ) := X1DiamondRational.mdifferentiable_disc

theorem isBoundedAtImInfty_disc : IsBoundedAtImInfty (Δ : ℍ → ℂ) := X1DiamondRational.isBoundedAtImInfty_disc

theorem natCast_pos (N : ℕ) [NeZero N] : (0 : ℝ) < (N : ℝ) := X1DiamondRational.natCast_pos N

theorem qExpansion_disc_rat (N : ℕ) [NeZero N] (n : ℕ) :
    ∃ r : ℚ, (qExpansion N (Δ : ℍ → ℂ)).coeff n = (r : ℂ) := X1DiamondRational.qExpansion_disc_rat (N := N) n

theorem analyticAt_disc {N : ℕ} [NeZero N] : AnalyticAt ℂ (cuspFunction N (Δ : ℍ → ℂ)) 0 :=
  X1DiamondRational.analyticAt_disc

end WeightLoweringPrelude

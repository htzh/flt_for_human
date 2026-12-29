/-
  The nebentypus Hecke bound at a level prime: for `F ∈ S_k(Γ₁(M))` with nebentypus `ε`
  and `U_p F = a F` with `¬ p ∣ M`, one has `‖a‖ ^ 2 < (p + 1) ^ 2 * p ^ (k - 2)`.

  FLT provenance, pinned `aa2d8b3`:
  `P2M/Sol/S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean`, the new
  declaration surface of that 893-line module (32 public declarations, restated at the
  pin's names with a `-- pin:` comment per declaration), plus the wrapper's headline
  `CuspForm.norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen`. The pin's
  `set_option maxHeartbeats 3200000` and its `solution` forwarder are not carried
  (playbook §3.5).

  The sibling silo `S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean`
  shares 24 declarations with this one, statement for statement; they are *imported*
  from `ModularForms/Analytic/NormSqPow.lean` (namespace `CuspForm.LiNormSq`) — `Lam0`,
  `Lam0_le_Gamma1`, `dConj`, `dConjInv`, `dConjMat`, `dConjInvMat`, `heckeDiag_mul_eq`,
  `heckeDiag_mul_eq'`, `mapGL_dConj`, `mapGL_dConjInv`, `dvd_10_of_mem_Lam0`,
  `dvd_01_of_mem_Gamma`, `hasSum_F`, `dens_slash`, `nice_cuspForm`,
  `slash_eq_smul_of_hasNebentypus`, `one_mem_strictPeriods`, … and the four `scoped
  instance`s, which are opened below.

  `geom_sum_root` and `qParam_heckeDiag_smul` are **not** ported a second time. The pin
  spells them over `p` here and over `ℓ` in the sibling, but the prime is a *section
  variable* in both silos, so the ported `CuspForm.LiNormSq` versions are the same
  universally quantified statements and serve this silo at `ℓ := p` — the consumers
  below (`sum_apply_heckeMatrix_smul`) call them directly, in the `qexp` section, with
  the implicit prime instantiated by unification.

  Mathematics: the coset product and the nebentypus computation of
  `math/030-petersson-adjointness-of-hecke.md` §7, in the pin's order — the coset
  conjugacy `Gamma M ≃ Λ₀ = Lam0 M p` (section `groups`), the additive-translate
  `q`-expansion of `T_p` (section `qexp`), niceness of a diamond-slash (section `nice`),
  the elementary pairing algebra (section `pairalg`), decay of `‖F‖` along the diagonal
  (section `decay`), and Cauchy–Schwarz over the `p + 1` translates `w 0, …, w p`
  (section `main`). The note states the sibling's *equality* `‖a‖ ^ 2 = p ^ (k - 1)`; this
  strict bound is not yet in the note — the residue `(p + 1) ^ 2` is the Cauchy–Schwarz
  gain, and the bound is recorded as a residual in
  `topics/deligneSerre/TOPIC-petersson-coset-and-level-prime-eigenvalue.md`.

  `Gamma1_le_of_dvd` (pin 97) is a one-line wrapper around the shared home
  `CongruenceSubgroup.Gamma1_le_of_dvd` (`NumberTheory/ModularForms/CongruenceSubgroupOrder.lean`,
  a mathlib supplement added when the port carried five copies of this fact). The wrapper exists
  because this module is checker-listed and the pin's binders here are `{N : ℕ} (h : M ∣ N)` with
  `M` a section variable — the pin's own text, which differs from the home's general `{m n}`.

  The coset layer (`pair`, `Nice`, `cosum`, `dens`, `unfold_sum`,
  `card_quotient_eq_of_conj`, `pair_slash`, `pair_eq_relIndex_mul`, …) is imported from
  `ModularForms/Analytic/PeterssonCoset.lean` (definition layer set P1), not re-derived.
-/
module

public import Reserve.ModularForms.Analytic.NormSqPow
public import FLTForHuman.ModularForms.HeckeQCoeff
public import FLTForHuman.ModularForms.Defs.HeckeOperator
public import FLTForHuman.ModularForms.Defs.PrimitiveFormGamma1
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.Tactic.LinearCombination
public import FLTForHuman.NumberTheory.ModularForms.CongruenceSubgroupOrder
public import FLTForHuman.Modular.Forms.Diamond

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory UpperHalfPlane ModularForm Filter CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Modular ENNReal Pointwise

open ModularForm.Level (BezoutPair)

namespace CuspForm

namespace HeckeBoundGamma1

open CuspForm.PeterssonCoset
open CuspForm.LiNormSq
open scoped CuspForm.LiNormSq

section groups

variable {M ℓ : ℕ}

-- pin: Gamma1_le_of_dvd (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:97)
theorem Gamma1_le_of_dvd {N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M :=
  CongruenceSubgroup.Gamma1_le_of_dvd h

-- pin: delta_mul_eq (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:230)
theorem delta_mul_eq (hℓM : ℓ ∣ M) (hℓ : ℓ ≠ 0) (γ : Gamma M) :
    heckeMatrix ℓ 0 * (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (Matrix.SpecialLinearGroup.mapGL ℝ ((dConjInv hℓM γ : Lam0 M ℓ) : SL(2, ℤ)) : GL (Fin 2) ℝ)
          * heckeMatrix ℓ 0 := by
  have e := Int.mul_ediv_cancel' (dvd_01_of_mem_Gamma hℓM γ.2)
  have e' : (ℓ : ℝ) * ((((γ : SL(2, ℤ)) 0 1 / (ℓ : ℤ) : ℤ) : ℝ)) = ((γ : SL(2, ℤ)) 0 1 : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) e
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_heckeMatrix hℓ, val_mapGL_eq, val_mapGL_eq]
  simp only [dConjInv, Matrix.SpecialLinearGroup.coe_mk, dConjInvMat, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | ring1 | (linear_combination e') | (linear_combination -e')

-- pin: dInvEquiv (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:260)
def dInvEquiv (hℓM : ℓ ∣ M) (hℓ : ℓ ≠ 0) : Gamma M ≃ Lam0 M ℓ where
  toFun := dConjInv hℓM
  invFun := dConj hℓM
  left_inv γ := by
    apply Subtype.ext
    apply mapGL_injective
    show (Matrix.SpecialLinearGroup.mapGL ℝ ((dConj hℓM (dConjInv hℓM γ) : Gamma M) : SL(2, ℤ)) : GL (Fin 2) ℝ) = _
    rw [mapGL_dConj hℓM hℓ, mapGL_dConjInv hℓM hℓ]; group
  right_inv γ := by
    apply Subtype.ext
    apply mapGL_injective
    show (Matrix.SpecialLinearGroup.mapGL ℝ ((dConjInv hℓM (dConj hℓM γ) : Lam0 M ℓ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = _
    rw [mapGL_dConjInv hℓM hℓ, mapGL_dConj hℓM hℓ]; group

-- pin: dInvEquiv_spec (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:274)
theorem dInvEquiv_spec (hℓM : ℓ ∣ M) (hℓ : ℓ ≠ 0) (γ : Gamma M) :
    heckeMatrix ℓ 0 * (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (Matrix.SpecialLinearGroup.mapGL ℝ ((dInvEquiv hℓM hℓ γ : Lam0 M ℓ) : SL(2, ℤ)) : GL (Fin 2) ℝ)
          * heckeMatrix ℓ 0 :=
  delta_mul_eq hℓM hℓ γ

-- pin: conjEquiv (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:280)
def conjEquiv (N : ℕ) (σ : SL(2, ℤ)) : Gamma N ≃ Gamma N where
  toFun γ := ⟨σ * γ * σ⁻¹, (Gamma_normal N).conj_mem _ γ.2 σ⟩
  invFun γ := ⟨σ⁻¹ * γ * σ⁻¹⁻¹, (Gamma_normal N).conj_mem _ γ.2 σ⁻¹⟩
  left_inv γ := by
    apply Subtype.ext
    show σ⁻¹ * (σ * γ * σ⁻¹) * σ⁻¹⁻¹ = γ
    group
  right_inv γ := by
    apply Subtype.ext
    show σ * (σ⁻¹ * γ * σ⁻¹⁻¹) * σ⁻¹ = γ
    group

-- pin: conjEquiv_spec (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:292)
theorem conjEquiv_spec (N : ℕ) (σ : SL(2, ℤ)) (γ : Gamma N) :
    (Matrix.SpecialLinearGroup.mapGL ℝ σ : GL (Fin 2) ℝ)
        * (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (Matrix.SpecialLinearGroup.mapGL ℝ ((conjEquiv N σ γ : Gamma N) : SL(2, ℤ)) : GL (Fin 2) ℝ)
          * (Matrix.SpecialLinearGroup.mapGL ℝ σ : GL (Fin 2) ℝ) := by
  show _ = (Matrix.SpecialLinearGroup.mapGL ℝ (σ * (γ : SL(2, ℤ)) * σ⁻¹) : GL (Fin 2) ℝ) * _
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_right]

-- pin: det_mapGL (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:300)
theorem det_mapGL (σ : SL(2, ℤ)) :
    (((Matrix.SpecialLinearGroup.mapGL ℝ σ : GL (Fin 2) ℝ).det : ℝ)) = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_mapGL_eq, Matrix.det_fin_two_of]
  have h := det_entries σ
  exact_mod_cast h

-- pin: coe_T_pow (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:306)
theorem coe_T_pow (j : ℕ) :
    ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![(1 : ℤ), (j : ℤ); 0, 1] := by
  rw [← zpow_natCast]
  exact ModularGroup.coe_T_zpow (j : ℤ)

-- pin: heckeMatrix_eq_delta_mul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:311)
theorem heckeMatrix_eq_delta_mul (hℓ : ℓ ≠ 0) (j : ℕ) :
    heckeMatrix ℓ j = heckeMatrix ℓ 0
      * (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ j) : GL (Fin 2) ℝ) := by
  apply Units.ext
  rw [Units.val_mul, val_heckeMatrix hℓ, val_heckeMatrix hℓ, val_mapGL_eq]
  have hT : ∀ i i', ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i i'
      = (!![(1 : ℤ), (j : ℤ); 0, 1]) i i' := fun i i' => by rw [coe_T_pow]
  have h00 : ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by rw [hT]; simp
  have h01 : ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = j := by rw [hT]; simp
  have h10 : ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by rw [hT]; simp
  have h11 : ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by rw [hT]; simp
  rw [h00, h01, h10, h11]
  simp only [Matrix.mul_fin_two]
  ext i i'
  fin_cases i <;> fin_cases i' <;> simp

-- pin: gam0 (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:327)
/-- The `Γ₀`-lift `!![u, -v; M, ℓ]` of `ℓ`: the Bézout matrix of `(ℓ, M)`. -/
def gam0 (M ℓ : ℕ) (u v : ℤ) (h : u * ℓ + v * M = 1) : SL(2, ℤ) :=
  (BezoutPair.mk u v h).mat

-- pin: sig0 (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:330)
/-- The level-`ℓ` lift `!![ℓ * u, -v; M, 1]` of `1`: the split Bézout matrix of `(ℓ, M)`. -/
def sig0 (M ℓ : ℕ) (u v : ℤ) (h : u * ℓ + v * M = 1) : SL(2, ℤ) :=
  (BezoutPair.mk u v h).matDiag

-- pin: gam0_mem (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:333)
theorem gam0_mem (u v : ℤ) (h : u * ℓ + v * M = 1) : gam0 M ℓ u v h ∈ Gamma0 M := by
  rw [Gamma0_mem]
  simp [gam0]

-- pin: gam0_apply_11 (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:338)
theorem gam0_apply_11 (u v : ℤ) (h : u * ℓ + v * M = 1) : (gam0 M ℓ u v h) 1 1 = (ℓ : ℤ) := by
  simp [gam0]

-- pin: gam0_mul_heckeDiag (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:342)
theorem gam0_mul_heckeDiag (hℓ : ℓ ≠ 0) (u v : ℤ) (h : u * ℓ + v * M = 1) :
    (Matrix.SpecialLinearGroup.mapGL ℝ (gam0 M ℓ u v h) : GL (Fin 2) ℝ) * heckeDiagMatrix ℓ
      = heckeMatrix ℓ 0 * (Matrix.SpecialLinearGroup.mapGL ℝ (sig0 M ℓ u v h) : GL (Fin 2) ℝ) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hℓ, val_heckeMatrix hℓ, val_mapGL_eq, val_mapGL_eq]
  simp only [gam0, sig0, BezoutPair.mat_coe, BezoutPair.matDiag_coe, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end groups

section qexp

local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

variable {M : ℕ} {k : ℤ} {p : ℕ}

-- pin: qParam_heckeMatrix_smul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:374)
theorem qParam_heckeMatrix_smul (hp : p ≠ 0) (j : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((heckeMatrix p j • τ : ℍ) : ℂ)
      = Complex.exp (2 * Real.pi * Complex.I * τ / p) * Complex.exp (2 * Real.pi * Complex.I / p) ^ j := by
  rw [coe_heckeMatrix_smul hp j τ, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

-- pin: r_pow_mul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:383)
theorem r_pow_mul (hp : p ≠ 0) (τ : ℍ) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ (p * m) = Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

-- pin: sum_apply_heckeMatrix_smul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:410)
theorem sum_apply_heckeMatrix_smul (hp : p ≠ 0) (F : CuspForm Γ₁(M) k) (e a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff F (p * n)
      + e * (if p ∣ n then ModularFormClass.qCoeff F (n / p) else 0) = a * ModularFormClass.qCoeff F n)
    (τ : ℍ) :
    ∑ j ∈ Finset.range p, F (heckeMatrix p j • τ)
      = (p : ℂ) * (a * F τ - e * F (heckeDiagMatrix p • τ)) := by
  set c : ℕ → ℂ := fun n => (qExpansion 1 F).coeff n with hc
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hq
  set r := Complex.exp (2 * Real.pi * Complex.I * τ / p) with hr
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have ha' : ∀ m : ℕ, c (p * m) = a * c m - e * (if p ∣ m then c (m / p) else 0) := fun m => by
    have h := ha m
    simp only [ModularFormClass.qCoeff] at h
    linear_combination h

  set g : ℕ → ℂ := fun n => (if p ∣ n then (p : ℂ) else 0) * (c n * r ^ n) with hg

  have h1 : HasSum g (∑ j ∈ Finset.range p, F (heckeMatrix p j • τ)) := by
    have hu : ∀ j ∈ Finset.range p,
        HasSum (fun n : ℕ => c n * (r ^ n * (ζ ^ j) ^ n)) (F (heckeMatrix p j • τ)) := by
      intro j _
      have h := hasSum_F F (heckeMatrix p j • τ)
      simp only [qParam_heckeMatrix_smul hp j τ, smul_eq_mul, mul_pow] at h
      exact h
    have hs := hasSum_sum hu
    refine hs.congr_fun fun n => ?_
    show (if p ∣ n then (p : ℂ) else 0) * (c n * r ^ n) = ∑ i ∈ Finset.range p, c n * (r ^ n * (ζ ^ i) ^ n)
    have : ∀ i : ℕ, c n * (r ^ n * (ζ ^ i) ^ n) = (c n * r ^ n) * (ζ ^ i) ^ n := fun i => by ring
    simp only [this]
    rw [← Finset.mul_sum, geom_sum_root hp n]
    ring

  have hF : HasSum (fun m : ℕ => c m * q ^ m) (F τ) := by
    have h := hasSum_F F τ
    simp only [smul_eq_mul] at h
    exact h
  set G : ℕ → ℂ := fun m => (if p ∣ m then c (m / p) else 0) * q ^ m with hG
  have hGD : HasSum G (F (heckeDiagMatrix p • τ)) := by
    have h := hasSum_F F (heckeDiagMatrix p • τ)
    simp only [qParam_heckeDiag_smul hp τ, smul_eq_mul] at h
    have h' : HasSum (fun m : ℕ => G (p * m)) (F (heckeDiagMatrix p • τ)) := by
      refine h.congr_fun fun m => ?_
      show (if p ∣ p * m then c (p * m / p) else 0) * q ^ (p * m) = c m * (q ^ p) ^ m
      rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp), pow_mul]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hp) ?_).mp h'
    intro x hx
    have hnd : ¬ p ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
    simp only [hG, ite_eq_right hnd, zero_mul]
  have h2 : HasSum (fun m : ℕ => g (p * m)) ((p : ℂ) * (a * F τ - e * F (heckeDiagMatrix p • τ))) := by
    have h := (hF.mul_left ((p : ℂ) * a)).sub (hGD.mul_left ((p : ℂ) * e))
    have hval : (p : ℂ) * a * F τ - (p : ℂ) * e * F (heckeDiagMatrix p • τ)
        = (p : ℂ) * (a * F τ - e * F (heckeDiagMatrix p • τ)) := by ring
    rw [hval] at h
    refine h.congr_fun fun m => ?_
    have hrq : r ^ (p * m) = q ^ m := by rw [hr, hq]; exact r_pow_mul hp τ m
    show g (p * m) = (p : ℂ) * a * (c m * q ^ m) - (p : ℂ) * e * G m
    simp only [hg, hG, ite_eq_left (dvd_mul_right p m), ha' m]
    rw [hrq]
    ring

  have h3 : HasSum g ((p : ℂ) * (a * F τ - e * F (heckeDiagMatrix p • τ))) := by
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hp) ?_).mp h2
    intro x hx
    have hnd : ¬ p ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
    simp only [hg, ite_eq_right hnd, zero_mul]
  exact h1.unique h3

-- pin: heckeT_eq_smul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:477)
theorem heckeT_eq_smul (hp : p ≠ 0) (F : CuspForm Γ₁(M) k) (e₀ a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff F (p * n)
      + e₀ * (p : ℂ) ^ (k - 1) * (if p ∣ n then ModularFormClass.qCoeff F (n / p) else 0)
        = a * ModularFormClass.qCoeff F n) :
    heckeU k p ⇑F + e₀ • ((⇑F : ℍ → ℂ) ∣[k] heckeDiagMatrix p) = a • (⇑F : ℍ → ℂ) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  funext τ
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, heckeU_apply k hp,
    slash_heckeDiagMatrix_apply k hp,
    sum_apply_heckeMatrix_smul hp F (e₀ * (p : ℂ) ^ (k - 1)) a (fun n => by rw [← ha n]) τ]
  field_simp
  ring

end qexp

section nice

local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

variable {M : ℕ} {k : ℤ}

-- pin: nice_slash_of_conj (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:512)
theorem nice_slash_of_conj [NeZero M] {Λ₁ Λ : Subgroup SL(2, ℤ)} (β : GL (Fin 2) ℝ)
    (hβ : 0 < (β.det : ℝ)) (c : Λ₁ → Λ)
    (hc : ∀ h : Λ₁, β * (Matrix.SpecialLinearGroup.mapGL ℝ (h : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (Matrix.SpecialLinearGroup.mapGL ℝ ((c h : Λ) : SL(2, ℤ)) : GL (Fin 2) ℝ) * β)
    (hΛ : Λ ≤ Gamma1 M) (F : CuspForm Γ₁(M) k) :
    Nice Λ₁ k ((⇑F : ℍ → ℂ) ∣[k] β) := by
  have hF := nice_cuspForm F
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨(F.holo'.slash k β).continuous, ⟨(β.det : ℝ) ^ (k - 2) * C, fun x => ?_⟩, fun h hh => ?_⟩
  · rw [dens_slash hβ]
    exact mul_le_mul_of_nonneg_left (hC _) (zpow_nonneg hβ.le _)
  · rw [← SlashAction.slash_mul, hc ⟨h, hh⟩, SlashAction.slash_mul, hF.inv _ (hΛ (c ⟨h, hh⟩).2)]

end nice

section pairalg

variable (Λ : Subgroup SL(2, ℤ)) [Fintype (SL(2, ℤ) ⧸ Λ)] {k : ℤ}

-- pin: pair_self_ofReal (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:548)
theorem pair_self_ofReal {G : ℍ → ℂ} (hG : Continuous G) :
    pair Λ k G G = (((pair Λ k G G).re : ℝ) : ℂ) ∧ 0 ≤ (pair Λ k G G).re := by
  rw [pair_self_eq_lintegral Λ (k := k) hG]
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_re]
  exact ENNReal.toReal_nonneg

-- pin: pair_zero_right (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:555)
theorem pair_zero_right (F : ℍ → ℂ) : pair Λ k F 0 = 0 := by
  have h := pair_smul_right Λ (k := k) 0 F 0
  rwa [zero_smul, zero_mul] at h

-- pin: pair_add_left' (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:559)
theorem pair_add_left' {u v w : ℍ → ℂ} (hu : Nice Λ k u) (hv : Nice Λ k v) (hw : Nice Λ k w) :
    pair Λ k (u + v) w = pair Λ k u w + pair Λ k v w := by
  have h := pair_sum_left Λ (k := k) Finset.univ ![u, v] w
    (fun i => by fin_cases i <;> assumption) hw
  simpa [Fin.sum_univ_two] using h

-- pin: pair_neg_left' (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:565)
theorem pair_neg_left' (u w : ℍ → ℂ) : pair Λ k (-u) w = -pair Λ k u w := by
  have h := pair_smul_left Λ (k := k) (-1) u w
  rwa [neg_one_smul, map_neg, map_one, neg_one_mul] at h

-- pin: pair_sub_left' (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:569)
theorem pair_sub_left' {u v w : ℍ → ℂ} (hu : Nice Λ k u) (hv : Nice Λ k v) (hw : Nice Λ k w) :
    pair Λ k (u - v) w = pair Λ k u w - pair Λ k v w := by
  rw [sub_eq_add_neg, pair_add_left' Λ hu hv.neg hw, pair_neg_left', ← sub_eq_add_neg]

-- pin: pair_sub_right' (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:573)
theorem pair_sub_right' {u v w : ℍ → ℂ} (hu : Nice Λ k u) (hv : Nice Λ k v) (hw : Nice Λ k w) :
    pair Λ k w (u - v) = pair Λ k w u - pair Λ k w v := by
  rw [pair_conj_symm Λ (u - v) w, pair_sub_left' Λ hu hv hw, map_sub, ← pair_conj_symm Λ u w,
    ← pair_conj_symm Λ v w]

-- pin: norm_pair_sq_le (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:578)
theorem norm_pair_sq_le {u v : ℍ → ℂ} (hu : Nice Λ k u) (hv : Nice Λ k v) :
    ‖pair Λ k u v‖ ^ 2 ≤ (pair Λ k u u).re * (pair Λ k v v).re := by
  obtain ⟨hvre, hvnn⟩ := pair_self_ofReal Λ (k := k) hv.cont
  obtain ⟨hure, hunn⟩ := pair_self_ofReal Λ (k := k) hu.cont
  set Pv : ℝ := (pair Λ k v v).re with hPv
  by_cases hP : Pv = 0
  · have hv0 : v = 0 := eq_zero_of_pair_self_eq_zero Λ hv (by rw [hvre, hP]; simp)
    rw [hv0, pair_zero_right, norm_zero, hP]
    simp
  · have hPpos : 0 < Pv := lt_of_le_of_ne hvnn (Ne.symm hP)
    set z : ℂ := pair Λ k v u with hz
    have hzuv : pair Λ k u v = conj z := pair_conj_symm Λ v u
    set t : ℂ := z / (Pv : ℂ) with ht
    have htv : Nice Λ k (t • v) := hv.smul t
    have hw : Nice Λ k (u - t • v) := hu.sub htv
    obtain ⟨hwre, hwnn⟩ := pair_self_ofReal Λ (k := k) hw.cont
    have hPc : (Pv : ℂ) ≠ 0 := by exact_mod_cast hP
    have hexp : pair Λ k (u - t • v) (u - t • v) = pair Λ k u u - z * conj z / (Pv : ℂ) := by
      rw [pair_sub_left' Λ hu htv hw, pair_sub_right' Λ hu htv hu, pair_sub_right' Λ hu htv htv,
        pair_smul_right, pair_smul_left, pair_smul_left, pair_smul_right, hzuv, hvre, ← hz, ht,
        map_div₀, Complex.conj_ofReal]
      field_simp
      ring
    have hre : (pair Λ k (u - t • v) (u - t • v)).re = (pair Λ k u u).re - ‖z‖ ^ 2 / Pv := by
      rw [hexp, Complex.sub_re, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
    have h1 : ‖z‖ ^ 2 / Pv ≤ (pair Λ k u u).re := by linarith [hwnn]
    rw [hzuv, Complex.norm_conj]
    rwa [div_le_iff₀ hPpos] at h1

end pairalg

section decay

local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

variable {M : ℕ} {k : ℤ} {p : ℕ}

-- pin: im_heckeDiag_smul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:616)
theorem im_heckeDiag_smul (hp : p ≠ 0) (σ : ℍ) : (heckeDiagMatrix p • σ).im = p * σ.im := by
  have h := congrArg Complex.im (coe_heckeDiagMatrix_smul hp σ)
  rw [UpperHalfPlane.coe_im] at h
  rw [h]
  simp [Complex.mul_im]

-- pin: heckeMatrix_smul_heckeDiag_smul (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:622)
theorem heckeMatrix_smul_heckeDiag_smul (hp : p ≠ 0) (σ : ℍ) :
    heckeMatrix p 0 • (heckeDiagMatrix p • σ) = σ := by
  apply UpperHalfPlane.ext
  rw [coe_heckeMatrix_smul hp 0, coe_heckeDiagMatrix_smul hp]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  ring

-- q-expansion replacement for the `y^k` decay branch: if `F` is fixed up to a
-- scalar by `τ ↦ p² τ`, then every `q`-coefficient of `F` vanishes by strong
-- induction.
private theorem eq_zero_of_comp_heckeDiag_sq [NeZero M] (hp : p.Prime)
    (F : CuspForm Γ₁(M) k) {c : ℂ}
    (h : (⇑F : ℍ → ℂ) = c • (fun τ : ℍ => F (heckeDiagMatrix (p ^ 2) • τ))) :
    F = 0 := by
  classical
  have hM : (1 : ℝ) ∈ (Γ₁(M)).strictPeriods := one_mem_strictPeriods M
  have hp0 : p ≠ 0 := hp.ne_zero
  have hd0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hF : HasQCoeff (⇑F : ℍ → ℂ) :=
    hasQCoeff_of_hasSum (ModularFormClass.hasSum_qCoeff F hM)
  have hG : HasQCoeff (fun τ : ℍ => F (heckeDiagMatrix (p ^ 2) • τ)) :=
    hasSum_qCoeff_comp_heckeDiagMatrix_smul hd0 hF
  have hq0 : ModularFormClass.qCoeff (⇑F : ℍ → ℂ) 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero (f := F) one_pos hM
  have hrec : ∀ n : ℕ, ModularFormClass.qCoeff (⇑F : ℍ → ℂ) n =
      c * (if p ^ 2 ∣ n then ModularFormClass.qCoeff (⇑F : ℍ → ℂ) (n / p ^ 2) else 0) := by
    intro n
    have hq : ModularFormClass.qCoeff (⇑F : ℍ → ℂ) n =
        ModularFormClass.qCoeff (c • (fun τ : ℍ => F (heckeDiagMatrix (p ^ 2) • τ))) n :=
      congrArg (fun f : ℍ → ℂ => ModularFormClass.qCoeff f n) h
    rw [hq, ModularFormClass.qCoeff_const_smul_of_hasSum hG c n,
      UpperHalfPlane.qCoeff_comp_heckeDiagMatrix_smul hF hd0 n]
  have hzero : ∀ n : ℕ, ModularFormClass.qCoeff (⇑F : ℍ → ℂ) n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n = 0
      · subst hn; exact hq0
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [hrec n]
        by_cases hdvd : p ^ 2 ∣ n
        · rw [ite_eq_left hdvd]
          have hp2gt : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num : (2 : ℕ) ≠ 0) hp.one_lt
          have hlt : n / p ^ 2 < n := Nat.div_lt_self hnpos hp2gt
          rw [ih (n / p ^ 2) hlt, mul_zero]
        · rw [ite_eq_right hdvd, mul_zero]
  apply ModularFormClass.eq_of_forall_qCoeff_eq (f := F) (g := 0) hM
  intro n
  rw [hzero n, ModularFormClass.qCoeff, FunLike.coe_zero,
    UpperHalfPlane.qExpansion_zero, map_zero]

-- Weight-two form of the vanishing branch, stated with the `τ ↦ p² τ` slash.
theorem eq_zero_of_slash_heckeDiag_sq_eq [NeZero M] (hp : p.Prime)
    (F : CuspForm Γ₁(M) 2) {c : ℂ}
    (h : (⇑F : ℍ → ℂ) = c • ((⇑F : ℍ → ℂ) ∣[(2 : ℤ)] heckeDiagMatrix (p ^ 2))) :
    F = 0 := by
  have hd0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  refine eq_zero_of_comp_heckeDiag_sq (M := M) (p := p) hp F
    (c := c * ((p ^ 2 : ℕ) : ℂ)) ?_
  funext τ
  have hτ := congrFun h τ
  rw [Pi.smul_apply, smul_eq_mul] at hτ
  rw [slash_heckeDiagMatrix_apply (2 : ℤ) hd0] at hτ
  rw [show (2 : ℤ) - 1 = (1 : ℤ) by norm_num, zpow_one] at hτ
  rw [Pi.smul_apply, smul_eq_mul, hτ]
  ring

-- pin: eq_zero_of_slash_delta_eq (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:631)
theorem eq_zero_of_slash_delta_eq [NeZero M] (hp : p.Prime) (F : CuspForm Γ₁(M) k) {e : ℂ}
    (he : ‖e‖ = 1)
    (h : (⇑F : ℍ → ℂ) ∣[k] heckeMatrix p 0 = e • ((⇑F : ℍ → ℂ) ∣[k] heckeDiagMatrix p)) :
    F = 0 := by
  have _ := he
  refine eq_zero_of_comp_heckeDiag_sq (M := M) (p := p) hp F
    (c := e * (p : ℂ) ^ k) ?_
  funext s
  have hτ := congrFun h (heckeDiagMatrix p • s)
  rw [slash_heckeMatrix_apply k hp.ne_zero 0, heckeMatrix_smul_heckeDiag_smul hp.ne_zero,
    Pi.smul_apply, smul_eq_mul, slash_heckeDiagMatrix_apply k hp.ne_zero] at hτ
  have hcomp : heckeDiagMatrix p • (heckeDiagMatrix p • s) =
      heckeDiagMatrix (p ^ 2) • s := by
    apply UpperHalfPlane.ext
    rw [coe_heckeDiagMatrix_smul hp.ne_zero, coe_heckeDiagMatrix_smul hp.ne_zero,
      coe_heckeDiagMatrix_smul (pow_ne_zero 2 hp.ne_zero)]
    push_cast
    ring
  rw [hcomp] at hτ
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hFs : F s = e * (p : ℂ) ^ k * F (heckeDiagMatrix (p ^ 2) • s) := by
    have h1 : (p : ℂ) * ((p : ℂ)⁻¹ * F s) =
        (p : ℂ) * (e * ((p : ℂ) ^ (k - 1) * F (heckeDiagMatrix (p ^ 2) • s))) := by
      rw [hτ]
    rw [← mul_assoc, mul_inv_cancel₀ hpC, one_mul] at h1
    rw [h1]
    have hz : (p : ℂ) * (p : ℂ) ^ (k - 1) = (p : ℂ) ^ k := by
      rw [mul_comm, ← zpow_add_one₀ hpC, sub_add_cancel]
    calc
      (p : ℂ) * (e * ((p : ℂ) ^ (k - 1) * F (heckeDiagMatrix (p ^ 2) • s)))
          = e * ((p : ℂ) * (p : ℂ) ^ (k - 1)) * F (heckeDiagMatrix (p ^ 2) • s) := by
              ring
      _ = e * (p : ℂ) ^ k * F (heckeDiagMatrix (p ^ 2) • s) := by rw [hz]
  rw [Pi.smul_apply, smul_eq_mul, hFs]

end decay

section main

local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

variable {M : ℕ} {k : ℤ} {p : ℕ}

-- pin: norm_sq_lt (S_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:717)
theorem norm_sq_lt [NeZero M] (ε : DirichletCharacter ℂ M) (F : CuspForm Γ₁(M) k) (hF0 : F ≠ 0)
    (hFneb : CuspForm.HasNebentypus ε F) (hp : p.Prime) (hpM : ¬ p ∣ M) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff F (p * n)
      + ε (p : ZMod M) * (p : ℂ) ^ (k - 1) * (if p ∣ n then ModularFormClass.qCoeff F (n / p) else 0)
        = a * ModularFormClass.qCoeff F n) :
    ‖a‖ ^ 2 < ((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ (k - 2) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have : NeZero (M * p) := ⟨Nat.mul_ne_zero (NeZero.ne M) hp0⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p ∣ M * p) := ⟨dvd_mul_left p M⟩
  have hpMp : p ∣ M * p := dvd_mul_left p M

  have hΛ₀le : Lam0 (M * p) p ≤ Gamma1 M :=
    (Lam0_le_Gamma1 (M := M * p) (ℓ := p)).trans (Gamma1_le_of_dvd (dvd_mul_right M p))
  have hΓle : Gamma (M * p) ≤ Gamma1 M :=
    (Gamma_le_Gamma1 (M := M * p)).trans (Gamma1_le_of_dvd (dvd_mul_right M p))

  have niceF := nice_cuspForm F
  have niceFΛ : Nice (Lam0 (M * p) p) k ⇑F := niceF.mono hΛ₀le
  have niceFΓ : Nice (Gamma (M * p)) k ⇑F := niceF.mono hΓle

  have hεu : IsUnit (p : ZMod M) := ZMod.isUnit_prime_of_not_dvd hp hpM
  have hεnorm : ‖ε (p : ZMod M)‖ = 1 := by
    have h1 := ε.unit_norm_eq_one hεu.unit
    rwa [IsUnit.unit_spec] at h1

  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  have huv' : u * p + v * M = 1 := by linear_combination huv

  set δ : GL (Fin 2) ℝ := heckeMatrix p 0 with hδ
  let sM : ℕ → SL(2, ℤ) := fun j => if j < p then ModularGroup.T ^ j else sig0 M p u v huv'
  let w : ℕ → ℍ → ℂ := fun j =>
    (⇑F : ℍ → ℂ) ∣[k] (δ * (Matrix.SpecialLinearGroup.mapGL ℝ (sM j) : GL (Fin 2) ℝ))
  set v₀ : ℍ → ℂ := (⇑F : ℍ → ℂ) ∣[k] δ with hv₀
  have hwj : ∀ j, w j = v₀ ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (sM j) : GL (Fin 2) ℝ) := fun j =>
    SlashAction.slash_mul _ _ _ _

  have nicev₀ : Nice (Gamma (M * p)) k v₀ :=
    nice_slash_of_conj δ (det_heckeMatrix_pos p 0) (fun h => dInvEquiv hpMp hp0 h)
      (dInvEquiv_spec hpMp hp0) hΛ₀le F
  have nicew : ∀ j, Nice (Gamma (M * p)) k (w j) := by
    intro j
    refine nice_slash_of_conj (δ * (Matrix.SpecialLinearGroup.mapGL ℝ (sM j) : GL (Fin 2) ℝ)) ?_
      (fun h => dInvEquiv hpMp hp0 (conjEquiv (M * p) (sM j) h)) (fun h => ?_) hΛ₀le F
    · rw [map_mul, Units.val_mul, det_heckeMatrix hp0 0, det_mapGL, mul_one]; exact hpR
    · rw [mul_assoc, conjEquiv_spec (M * p) (sM j) h, ← mul_assoc, dInvEquiv_spec hpMp hp0, mul_assoc]

  have hwp : w p = ε (p : ZMod M) • ((⇑F : ℍ → ℂ) ∣[k] heckeDiagMatrix p) := by
    show (⇑F : ℍ → ℂ) ∣[k] (δ * (Matrix.SpecialLinearGroup.mapGL ℝ (sM p) : GL (Fin 2) ℝ)) = _
    simp only [sM, ite_eq_right (lt_irrefl p), hδ]
    rw [← gam0_mul_heckeDiag hp0 u v huv', SlashAction.slash_mul,
      slash_eq_smul_of_hasNebentypus hFneb (gam0_mem u v huv'), gam0_apply_11, Int.cast_natCast,
      ModularForm.smul_slash, σ_heckeDiagMatrix]
    rfl
  have hw0 : w 0 = v₀ := by
    show (⇑F : ℍ → ℂ) ∣[k] (δ * (Matrix.SpecialLinearGroup.mapGL ℝ (sM 0) : GL (Fin 2) ℝ)) = _
    simp only [sM, ite_eq_left hp.pos, pow_zero, map_one, mul_one, hv₀]
  have hsum : ∑ j ∈ Finset.range (p + 1), w j = a • (⇑F : ℍ → ℂ) := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range p, w j = heckeU k p ⇑F := by
      rw [heckeU_def]
      refine Finset.sum_congr rfl fun j hj => ?_
      show (⇑F : ℍ → ℂ) ∣[k] (δ * (Matrix.SpecialLinearGroup.mapGL ℝ (sM j) : GL (Fin 2) ℝ)) = _
      simp only [sM, ite_eq_left (Finset.mem_range.mp hj), hδ]
      rw [← heckeMatrix_eq_delta_mul hp0 j]
    rw [h1, hwp]
    exact heckeT_eq_smul hp0 F (ε (p : ZMod M)) a ha

  set P : ℂ := pair (Gamma (M * p)) k ⇑F ⇑F with hP
  have hidx : (Lam0 (M * p) p).relIndex (Gamma1 M) = (Gamma (M * p)).relIndex (Gamma1 M) := by
    have hcard := card_quotient_eq_of_conj (Gamma (M * p)) (Lam0 (M * p) p) δ (dInvEquiv hpMp hp0)
      (dInvEquiv_spec hpMp hp0)
    have h1 := Subgroup.relIndex_mul_index hΛ₀le
    have h2 := Subgroup.relIndex_mul_index hΓle
    have e1 : (Lam0 (M * p) p).index = Fintype.card (SL(2, ℤ) ⧸ Lam0 (M * p) p) := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    have e2 : (Gamma (M * p)).index = Fintype.card (SL(2, ℤ) ⧸ Gamma (M * p)) := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    rw [e1, ← hcard, ← e2, ← h2] at h1
    have hI : (Gamma1 M).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hI) h1
  have hPΛ : pair (Lam0 (M * p) p) k ⇑F ⇑F = P := by
    rw [hP, pair_eq_relIndex_mul hΛ₀le niceF niceF, pair_eq_relIndex_mul hΓle niceF niceF, hidx]
  have hQ : ∀ j, pair (Gamma (M * p)) k (w j) (w j) = (p : ℂ) ^ (k - 2) * P := by
    intro j
    rw [hwj j, pair_slash (Gamma (M * p)) _ (by rw [det_mapGL]; exact one_pos) (conjEquiv (M * p) (sM j))
      (conjEquiv_spec (M * p) (sM j)) nicev₀ nicev₀, det_mapGL, Complex.ofReal_one, one_zpow, one_mul,
      hv₀, pair_slash (Lam0 (M * p) p) δ (det_heckeMatrix_pos p 0) (dInvEquiv hpMp hp0)
        (dInvEquiv_spec hpMp hp0) niceFΛ niceFΛ, det_heckeMatrix hp0 0, hPΛ, Complex.ofReal_natCast]

  obtain ⟨hPre, hPnn⟩ := pair_self_ofReal (Gamma (M * p)) (k := k) niceFΓ.cont
  rw [← hP] at hPre hPnn
  set Pr : ℝ := P.re with hPr
  have hP0 : P ≠ 0 := by
    intro h0
    apply hF0
    have h := eq_zero_of_pair_self_eq_zero (Gamma (M * p)) niceFΓ h0
    exact DFunLike.ext F 0 fun x => by simpa using congrFun h x
  have hPrpos : 0 < Pr := by
    refine lt_of_le_of_ne hPnn (fun h0 => hP0 ?_)
    rw [hPre, ← h0]; simp
  set Qr : ℝ := (p : ℝ) ^ (k - 2) * Pr with hQr
  have hQr : ∀ j, pair (Gamma (M * p)) k (w j) (w j) = (Qr : ℂ) := by
    intro j; rw [hQ j, hPre, hQr]; push_cast; ring
  have hQrpos : 0 < Qr := mul_pos (zpow_pos hpR _) hPrpos

  have hterm : ∀ i j, (pair (Gamma (M * p)) k (w i) (w j)).re ≤ Qr := by
    intro i j
    have hcs := norm_pair_sq_le (Gamma (M * p)) (nicew i) (nicew j)
    rw [hQr i, hQr j, Complex.ofReal_re] at hcs
    have hle : ‖pair (Gamma (M * p)) k (w i) (w j)‖ ≤ Qr := by
      nlinarith [norm_nonneg (pair (Gamma (M * p)) k (w i) (w j)), hQrpos]
    exact (Complex.re_le_norm _).trans hle

  set s : Finset ℕ := Finset.range (p + 1) with hs
  have hexp : pair (Gamma (M * p)) k (a • ⇑F) (a • ⇑F)
      = ∑ i ∈ s, ∑ j ∈ s, pair (Gamma (M * p)) k (w i) (w j) := by
    rw [← hsum, pair_sum_left (Gamma (M * p)) s w _ nicew (Nice.sum s fun j => nicew j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pair_sum_right (Gamma (M * p)) s (w i) w (nicew i) nicew]
  have hlhs : pair (Gamma (M * p)) k (a • ⇑F) (a • ⇑F) = ((‖a‖ ^ 2 * Pr : ℝ) : ℂ) := by
    rw [pair_smul_left, pair_smul_right, ← hP, ← mul_assoc, Complex.conj_mul', hPre]
    push_cast; ring
  have hre : ‖a‖ ^ 2 * Pr = ∑ i ∈ s, ∑ j ∈ s, (pair (Gamma (M * p)) k (w i) (w j)).re := by
    have h := congrArg Complex.re (hlhs.symm.trans hexp)
    rw [Complex.ofReal_re, Complex.re_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
  have h0s : 0 ∈ s := Finset.mem_range.mpr (Nat.succ_pos p)
  have hps : p ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self p)
  have hcard : s.card = p + 1 := Finset.card_range (p + 1)

  have hB : ((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ (k - 2) * Pr = ∑ i ∈ s, ∑ j ∈ s, Qr := by
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; ring
  by_cases hlt : (pair (Gamma (M * p)) k (w 0) (w p)).re < Qr
  ·
    have hstrict : ∑ i ∈ s, ∑ j ∈ s, (pair (Gamma (M * p)) k (w i) (w j)).re < ∑ i ∈ s, ∑ j ∈ s, Qr := by
      refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hterm i j) ⟨0, h0s, ?_⟩
      exact Finset.sum_lt_sum (fun j _ => hterm 0 j) ⟨p, hps, hlt⟩
    rw [← hre, ← hB] at hstrict
    exact lt_of_mul_lt_mul_right hstrict hPrpos.le
  ·
    exfalso
    have heq : (pair (Gamma (M * p)) k (w 0) (w p)).re = Qr := le_antisymm (hterm 0 p) (not_lt.mp hlt)
    have hdiff : Nice (Gamma (M * p)) k (w 0 - w p) := (nicew 0).sub (nicew p)
    have hzero : pair (Gamma (M * p)) k (w 0 - w p) (w 0 - w p) = 0 := by
      set z : ℂ := pair (Gamma (M * p)) k (w 0) (w p) with hz
      have hzc : pair (Gamma (M * p)) k (w p) (w 0) = conj z := pair_conj_symm _ (w 0) (w p)
      rw [pair_sub_left' _ (nicew 0) (nicew p) hdiff, pair_sub_right' _ (nicew 0) (nicew p) (nicew 0),
        pair_sub_right' _ (nicew 0) (nicew p) (nicew p), hQr 0, hQr p, hzc, ← hz]
      have hzz : z + conj z = 2 * (Qr : ℂ) := by rw [Complex.add_conj, heq]; push_cast; ring
      linear_combination -hzz
    have hw0p : w 0 = w p := sub_eq_zero.mp (eq_zero_of_pair_self_eq_zero (Gamma (M * p)) hdiff hzero)
    rw [hw0, hwp, hv₀] at hw0p
    exact hF0 (eq_zero_of_slash_delta_eq hp F hεnorm hw0p)

end main

end HeckeBoundGamma1

end CuspForm

/-- The nebentypus Hecke bound at a level prime: for `F ∈ S_k(Γ₁(M))` a nonzero cusp form with
nebentypus `ε` whose `p`-th Hecke eigenvalue is `a` (and `p ∤ M`), `‖a‖ ^ 2 < (p + 1) ^ 2 p ^ (k-2)`.

FLT provenance, pinned `aa2d8b3`:
`Theorems/Thm_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean`, statement verbatim;
the proof is the pin's `solution` body, `HeckeBoundGamma1.norm_sq_lt`. -/
-- pin: norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen (Theorems/Thm_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen.lean:14)
theorem CuspForm.norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen
    (M : ℕ) [NeZero M] (k : ℤ) (ε : DirichletCharacter ℂ M) (g : CuspForm (Gamma1 M) k)
    (hg0 : g ≠ 0) (hg : CuspForm.HasNebentypus ε g) {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff g (p * n)
      + ε (p : ZMod M) * (p : ℂ) ^ (k - 1) * (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0)
        = a * ModularFormClass.qCoeff g n) :
    ‖a‖ ^ 2 < ((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ (k - 2) :=
  CuspForm.HeckeBoundGamma1.norm_sq_lt ε g hg0 hg hp hpM a ha


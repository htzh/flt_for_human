/-
  `q`-expansion integrality and Fricke at `Γ₀`: the slash of an integral form is integral.

    The chain that makes `q`-expansion integrality usable at level `Γ₀`: the `k`-th power of the level
    slash of a `Γ₀`-form is integral, the Fricke slash of an integral form is integral with a non-zero
    coefficient (`a_p ≠ 0` off the exceptional set), and the coefficient span of the `Γ₀`-integral forms
    is the span of the `Γ₁`-integral ones.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0.lean` and `P2M/Sol/S_ModularCurve_exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0.lean`.
  `Theorems/Thm_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_coeff.lean` and `P2M/Sol/S_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_coeff.lean`.
  `Theorems/Thm_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff.lean` and `P2M/Sol/S_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff.lean`.
  `Theorems/Thm_ModularCurve_exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff.lean` and `P2M/Sol/S_ModularCurve_exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff.lean`.

  ## Port deltas

  (filled by the order that proves the rows)

  spec-pin: Theorems/Thm_ModularCurve_exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0.lean
  spec-pin: Theorems/Thm_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_coeff.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_coeff.lean
  spec-pin: Theorems/Thm_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff.lean
  spec-pin: Theorems/Thm_ModularCurve_exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff.lean
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
import FLTForHuman.NumberTheory.AdelicLevel.Level
import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
import FLTForHuman.NumberTheory.AdelicBox
import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
import FLTForHuman.ModularCurve.QExpansionIntegralityGamma1
import FLTForHuman.ModularCurve.X1.DiamondAut
import FLTForHuman.ModularForms.QExpansionOrder
import FLTForHuman.ModularForms.QExpansionSlashCoeff
import FLTForHuman.ModularCurve.SiegelUnit.PeakedAuxiliary
import FLTForHuman.ModularCurve.XH.FrickeSlash
import FLTForHuman.ModularForms.WeightOne.Gamma1Basis

set_option autoImplicit false

open MeasureTheory
open Complex UpperHalfPlane
open scoped NNReal ENNReal ModularForm MatrixGroups UpperHalfPlane Real Manifold

noncomputable section

local notation "Γ₁(" M ")" => ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

/-! ## The pin's `BDFricke` engine (`S_…_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff`) -/

namespace BDFricke

open UpperHalfPlane CongruenceSubgroup ModularCurve Matrix
open scoped MatrixGroups ModularForm

section Groups

variable {N : ℕ}

/-- The level subgroup of the pin: `Γ_H(N)` at `H = ⊥`, read in `GL(2, ℝ)`. -/
abbrev ΓB (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((CohCarrier.GammaH N ⊥ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

theorem GammaH_bot_le_Gamma1 : CohCarrier.GammaH N ⊥ ≤ Gamma1 N := by
  intro A hA
  obtain ⟨hA0, hH⟩ := CohCarrier.mem_GammaH_iff.mp hA
  rw [Subgroup.mem_bot] at hH
  have hd : ((A 1 1 : ℤ) : ZMod N) = 1 := by
    have h := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hH
    simpa [CohCarrier.gamma0Units, Gamma0Map] using h
  have ha : ((A 0 0 : ℤ) : ZMod N) = 1 := by
    have h := congrArg (fun u : (ZMod N)ˣ => ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) hH
    simpa only [CohCarrier.inv_gamma0Units, inv_one, Units.val_one] using h
  exact (Gamma1_mem N A).mpr ⟨ha, hd, Gamma0_mem.mp hA0⟩

theorem T_mem_GammaH_bot : ModularGroup.T ∈ CohCarrier.GammaH N ⊥ := by
  rw [CohCarrier.mem_GammaH_iff]
  refine ⟨?_, ?_⟩
  · rw [Gamma0_mem]
    simp [ModularGroup.T]
  rw [Subgroup.mem_bot]
  ext
  simp [CohCarrier.gamma0Units, Gamma0Map, ModularGroup.T]

theorem one_mem_strictPeriods (N : ℕ) : (1 : ℝ) ∈ (ΓB N).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem T_mem_GammaH_bot]
  exact AddSubgroup.mem_zmultiples _

/-- The level-one `q`-expansion as a `ℂ`-linear map out of `Γ_H(N)`-forms. -/
def qExpL (N : ℕ) (k : ℤ) : ModularForm (ΓB N) k →ₗ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion 1 ⇑f
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods N)]
  map_smul' c f := by
    rw [RingHom.id_apply, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods N)]

theorem qExpL_apply {k : ℤ} (f : ModularForm (ΓB N) k) : qExpL N k f = qExpansion 1 ⇑f := rfl

theorem coe_finset_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {ι : Type} (s : Finset ι)
    (F : ι → ModularForm Γ k) : (⇑(∑ i ∈ s, F i) : ℍ → ℂ) = ∑ i ∈ s, (⇑(F i) : ℍ → ℂ) :=
  map_sum (FunLike.coeAddMonoidHom (ModularForm Γ k) ℍ ℂ) F s

end Groups

section Denominators

theorem isIntegral_intCast (m : ℤ) : IsIntegral ℤ (m : ℂ) :=
  ⟨Polynomial.X - Polynomial.C m, Polynomial.monic_X_sub_C m, by simp⟩

theorem isIntegral_natCast (n : ℕ) : IsIntegral ℤ (n : ℂ) := by
  simpa using isIntegral_intCast (n : ℤ)

theorem exists_int_forall_isIntegral_mul (S : Finset ℂ) (hS : ∀ z ∈ S, IsAlgebraic ℤ z) :
    ∃ y : ℤ, y ≠ 0 ∧ ∀ z ∈ S, IsIntegral ℤ ((y : ℂ) * z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a s ha ih =>
    obtain ⟨y, hy, hys⟩ := ih fun z hz => hS z (Finset.mem_insert_of_mem hz)
    obtain ⟨x, hx, hxa⟩ := (hS a (Finset.mem_insert_self a s)).exists_integral_multiple
    refine ⟨x * y, mul_ne_zero hx hy, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have : ((x * y : ℤ) : ℂ) * z = (y : ℂ) * (x • z) := by
        rw [zsmul_eq_mul]; push_cast; ring
      rw [this]
      exact (isIntegral_intCast y).mul hxa
    · have : ((x * y : ℤ) : ℂ) * z = (x : ℂ) * ((y : ℂ) * z) := by push_cast; ring
      rw [this]
      exact (isIntegral_intCast x).mul (hys z hz)

theorem mem_algebraicClosure_of_isIntegral_mul {N : ℕ} [NeZero N] (a : ℕ) {c : ℂ}
    (h : IsIntegral ℤ ((N : ℂ) ^ a * c)) : c ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  have hN : ((N : ℂ) ^ a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  have h1 : IsAlgebraic ℚ ((N : ℂ) ^ a * c) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp h.isAlgebraic
  have h2 : IsAlgebraic ℚ (((N : ℂ) ^ a)⁻¹) := by
    have : ((N : ℂ) ^ a)⁻¹ = algebraMap ℚ ℂ (((N : ℚ) ^ a)⁻¹) := by
      rw [map_inv₀, map_pow]
      push_cast
      ring
    rw [this]; exact isAlgebraic_algebraMap _
  have := h2.mul h1
  rwa [inv_mul_cancel_left₀ hN] at this

end Denominators

section Main

local notation "Qb" => AlgebraicClosure ℚ

scoped instance isAlgebraicQbar : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
  AlgebraicClosure.isAlgebraic ℚ

/-- A `ℚ`-embedding of `ℚ̄` into `ℂ`. -/
def ιC : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom

theorem isAlgebraic_ιC (x : Qb) : IsAlgebraic ℤ (ιC x) := by
  rw [IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom
    (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb))

variable (N : ℕ) [NeZero N] {k : ℤ}

theorem σ_W_apply (W : GL (Fin 2) ℝ)
    (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) (c : ℂ) : σ W c = c := by
  have hdet : 0 < (W.det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hW, Matrix.det_fin_two_of]
    simp [Nat.pos_of_ne_zero (NeZero.ne N)]
  rw [σ, ite_eq_left hdet]
  rfl

theorem main (f : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) (a : ℕ)
    (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a * (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, IsIntegral ℤ ((D : ℂ) *
      (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] W)).coeff n) := by
  classical
  have hK : ∀ n : ℕ, (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n ∈ algebraicClosure ℚ ℂ := fun n =>
    mem_algebraicClosure_of_isIntegral_mul a (hf n)
  obtain ⟨m, c, G, r, hcK, hGr, hsum⟩ :=
    ModularCurve.exists_sum_smul_eq_of_qExpansion_coeff_mem N (algebraicClosure ℚ ℂ) f hK

  have hle : ΓB N ≤ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) := Subgroup.map_mono GammaH_bot_le_Gamma1
  have hFR : ∀ i : Fin m, ∃ (n : ℕ) (cc : Fin n → Qb) (g : Fin n → ModularForm (ΓB N) k)
      (p : Fin n → PowerSeries ℤ), (∀ j, IsIntegralQExp (g j) (p j)) ∧
        (⇑(G i) : ℍ → ℂ) ∣[k] W = ∑ j, ιC (cc j) • (⇑(g j) : ℍ → ℂ) := by
    intro i
    have hrat : ∀ n : ℕ, ∃ q : ℚ, (qExpansion 1 ⇑(restrictForm hle (G i))).coeff n = (q : ℂ) :=
      fun n => ⟨((r i).coeff n : ℚ), by
        rw [Rat.cast_intCast, coe_restrictForm]; exact ((hGr i).coeff n).symm⟩
    obtain ⟨n, cc, g, p, hp, hsumW⟩ :=
      ModularCurve.exists_slash_fricke_eq_sum_smul_of_ratCast_qExpansion N ⊥ (restrictForm hle (G i))
        hrat ιC W hW
    exact ⟨n, cc, g, p, hp, by simpa only [coe_restrictForm] using hsumW⟩
  choose nn cc g p hp hsumW using hFR

  set F' : ModularForm (ΓB N) k := ∑ i, c i • ∑ j, ιC (cc i j) • g i j with hF'
  have hcoeF' : (⇑F' : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[k] W := by
    rw [hF', coe_finset_sum, hsum, SlashAction.sum_slash]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FunLike.coe_smul, coe_finset_sum, ModularForm.smul_slash, σ_W_apply N W hW,
      hsumW i]
    rfl
  have hqexp : qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] W) =
      ∑ i, c i • ∑ j, ιC (cc i j) • (p i j).map (Int.castRingHom ℂ) := by
    rw [← hcoeF', ← qExpL_apply, hF', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, qExpL_apply, (hp i j)]
  have hcoeff : ∀ n : ℕ, (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] W)).coeff n =
      ∑ i, c i * ∑ j, ιC (cc i j) * (((p i j).coeff n : ℤ) : ℂ) := by
    intro n
    rw [hqexp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_smul, map_sum, smul_eq_mul]
    rfl

  let S : Finset ℂ := (Finset.univ.image c) ∪
    (Finset.univ.biUnion fun i => Finset.univ.image fun j => ιC (cc i j))
  have hS : ∀ z ∈ S, IsAlgebraic ℤ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      rw [IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ]
      exact mem_algebraicClosure_iff.mp (hcK i)
    · obtain ⟨i, -, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      exact isAlgebraic_ιC _
  obtain ⟨y, hy, hyS⟩ := exists_int_forall_isIntegral_mul S hS
  have hyc : ∀ i, IsIntegral ℤ ((y : ℂ) * c i) := fun i =>
    hyS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hycc : ∀ i j, IsIntegral ℤ ((y : ℂ) * ιC (cc i j)) := fun i j =>
    hyS _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
  refine ⟨(y ^ 2).natAbs, ?_, fun n => ?_⟩
  · exact Int.natAbs_ne_zero.mpr (pow_ne_zero 2 hy)
  have hD : (((y ^ 2).natAbs : ℕ) : ℂ) = (y : ℂ) * (y : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (sq_nonneg y)]; push_cast; ring
  rw [hD, hcoeff n, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun j _ => ?_
  have : (y : ℂ) * (y : ℂ) * (c i * (ιC (cc i j) * (((p i j).coeff n : ℤ) : ℂ))) =
      ((y : ℂ) * c i) * (((y : ℂ) * ιC (cc i j)) * (((p i j).coeff n : ℤ) : ℂ)) := by ring
  rw [this]
  exact (hyc i).mul ((hycc i j).mul (isIntegral_intCast _))

end Main

end BDFricke

/-- **Row 4 of SET-AF128 order C** (pin `S_` 225). -/
theorem ModularCurve.exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff (N : ℕ)
    [NeZero N] {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) (a : ℕ)
    (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a *
      (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff n))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, IsIntegral ℤ ((D : ℂ) *
      (UpperHalfPlane.qExpansion 1 ((⇑f : UpperHalfPlane → ℂ) ∣[k] W)).coeff n) :=
  BDFricke.main N f a hf W hW

/-! ## The pin's `R1FrickeInt` engine (`S_…_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff`) -/

namespace R1FrickeInt

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function
open scoped Real Manifold MatrixGroups ModularForm Topology Pointwise

section RN

/-- The pin's `RN N`: the subring of `ℂ` of elements integral after multiplying by a power of `N`. -/
def RN (N : ℕ) : Subring ℂ where
  carrier := {x | ∃ b : ℕ, IsIntegral ℤ ((N : ℂ) ^ b * x)}
  mul_mem' := by
    rintro x y ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    refine ⟨b₁ + b₂, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact h₁.mul h₂
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  add_mem' := by
    rintro x y ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    refine ⟨b₁ + b₂, ?_⟩
    have e : (N : ℂ) ^ (b₁ + b₂) * (x + y) =
        (N : ℂ) ^ b₂ * ((N : ℂ) ^ b₁ * x) + (N : ℂ) ^ b₁ * ((N : ℂ) ^ b₂ * y) := by
      rw [pow_add]; ring
    rw [e]
    have hN : IsIntegral ℤ (N : ℂ) := by
      have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ))
      simpa using this
    exact ((hN.pow b₂).mul h₁).add ((hN.pow b₁).mul h₂)
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  neg_mem' := by
    rintro x ⟨b, h⟩
    exact ⟨b, by rw [mul_neg]; exact h.neg⟩

variable {N : ℕ}

theorem mem_RN_iff {x : ℂ} : x ∈ RN N ↔ ∃ b : ℕ, IsIntegral ℤ ((N : ℂ) ^ b * x) := Iff.rfl

theorem mem_RN_of_isIntegral_mul {a : ℕ} {x : ℂ} (h : IsIntegral ℤ ((N : ℂ) ^ a * x)) : x ∈ RN N :=
  ⟨a, h⟩

theorem mem_RN_of_isIntegral {x : ℂ} (h : IsIntegral ℤ x) : x ∈ RN N :=
  ⟨0, by simpa using h⟩

theorem inv_natCast_mem_RN [NeZero N] : ((N : ℂ))⁻¹ ∈ RN N := by
  refine ⟨1, ?_⟩
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [pow_one, mul_inv_cancel₀ hN]
  exact isIntegral_one

theorem isIntegral_neg_one_zpow (k : ℤ) : IsIntegral ℤ ((-1 : ℂ) ^ (-k)) := by
  rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : (-1 : ℂ) ^ (-k) = 1 := by
      rw [hr, show -(r + r) = 2 * (-r) by ring, zpow_mul]; norm_num
    rw [this]; exact isIntegral_one
  · have : (-1 : ℂ) ^ (-k) = -1 := by
      rw [hr, show -(2 * r + 1) = 2 * (-r - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [this]; exact isIntegral_one.neg

theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k) = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show -k + -k = 2 * (-k) by ring, zpow_mul]
  norm_num

end RN

section Group

variable {N : ℕ}

theorem T_mem_Gamma1 (N : ℕ) : ModularGroup.T ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [ModularGroup.T]

theorem one_mem_strictPeriods (N : ℕ) : (1 : ℝ) ∈ (Γ₁(N)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma1 N)]
  exact AddSubgroup.mem_zmultiples 1

theorem T_pow_mem_Gamma (N : ℕ) : ModularGroup.T ^ N ∈ CongruenceSubgroup.Gamma N := by
  rw [Gamma_mem, ← zpow_natCast]
  simp only [ModularGroup.coe_T_zpow]
  simp

theorem Gamma_le_Gamma1 (N : ℕ) : CongruenceSubgroup.Gamma N ≤ Gamma1 N := by
  intro g hg
  rw [Gamma_mem] at hg
  rw [Gamma1_mem]
  exact ⟨hg.1, hg.2.2.2, hg.2.2.1⟩

theorem conj_mem_Gamma (α : SL(2, ℤ)) {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma N) :
    α * g * α⁻¹ ∈ CongruenceSubgroup.Gamma N :=
  (Gamma_normal N).conj_mem g hg α

theorem coeGL_mul (β γ : SL(2, ℤ)) :
    ((β * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) = (β : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) :=
  map_mul (Matrix.SpecialLinearGroup.mapGL ℝ) β γ

theorem coeGL_inv (β : SL(2, ℤ)) :
    ((β⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) = (β : GL (Fin 2) ℝ)⁻¹ :=
  map_inv (Matrix.SpecialLinearGroup.mapGL ℝ) β

theorem S_conj_eq (γ : SL(2, ℤ)) :
    ModularGroup.S⁻¹ * γ * ModularGroup.S = ModularGroup.S * γ * ModularGroup.S⁻¹ := by
  rw [ModularGroup.S_inv, neg_mul, neg_mul, mul_neg]

theorem S_mul_S : ModularGroup.S * ModularGroup.S = -1 := by
  have h : ModularGroup.S * ModularGroup.S⁻¹ = 1 := mul_inv_cancel _
  rw [ModularGroup.S_inv, mul_neg] at h
  rw [← neg_eq_iff_eq_neg.mpr h.symm]

/-- The Fricke element `!![0, -1; N, 0]` as an element of `GL(2, ℝ)`. -/
def frickeGL (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; (N : ℝ), 0]
    (by rw [Matrix.det_fin_two_of]; simp [NeZero.ne N])

@[scoped simp]
theorem val_frickeGL (N : ℕ) [NeZero N] :
    ((frickeGL N : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0] := rfl

def frickeConjMat (N : ℕ) (δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![δ 1 1, -(δ 1 0 / N); -((N : ℤ) * δ 0 1), δ 0 0]

theorem det_frickeConjMat (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) (hN : (N : ℤ) ≠ 0) :
    (frickeConjMat N δ).det = 1 := by
  obtain ⟨c, hc⟩ := h
  have hdet := Matrix.SpecialLinearGroup.det_coe δ
  rw [Matrix.det_fin_two] at hdet ⊢
  have h1 : (N : ℤ) * c / N = c := by rw [mul_comm]; exact Int.mul_ediv_cancel c hN
  simp only [frickeConjMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hc, h1] at hdet ⊢
  linear_combination hdet

def frickeConjSL (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) (hN : (N : ℤ) ≠ 0) : SL(2, ℤ) :=
  ⟨frickeConjMat N δ, det_frickeConjMat δ h hN⟩

theorem frickeGL_mul_mul_inv [NeZero N] (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) :
    frickeGL N * Matrix.SpecialLinearGroup.mapGL ℝ δ * (frickeGL N)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ
        (frickeConjSL δ h (by exact_mod_cast NeZero.ne N)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  obtain ⟨c, hc⟩ := h
  have hc' : (δ 1 0 / N : ℤ) = c := by rw [hc, Int.mul_ediv_cancel_left _ hN']
  have e00 : (frickeConjSL δ ⟨c, hc⟩ hN' : SL(2, ℤ)) 0 0 = δ 1 1 := rfl
  have e01 : (frickeConjSL δ ⟨c, hc⟩ hN' : SL(2, ℤ)) 0 1 = -(δ 1 0 / N) := rfl
  have e10 : (frickeConjSL δ ⟨c, hc⟩ hN' : SL(2, ℤ)) 1 0 = -((N : ℤ) * δ 0 1) := rfl
  have e11 : (frickeConjSL δ ⟨c, hc⟩ hN' : SL(2, ℤ)) 1 1 = δ 0 0 := rfl
  simp only [Matrix.GeneralLinearGroup.coe_mul, val_frickeGL]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, hc]
  all_goals ring

theorem fricke_conj_mem [NeZero N] {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma1 N) :
    frickeGL N * (δ : GL (Fin 2) ℝ) * (frickeGL N)⁻¹ ∈ Γ₁(N) := by
  rw [Gamma1_mem] at hδ
  obtain ⟨h00, h11, h10⟩ := hδ
  have hdvd : (N : ℤ) ∣ δ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨frickeConjSL δ hdvd hN', ?_, (frickeGL_mul_mul_inv δ hdvd).symm⟩
  show frickeConjSL δ hdvd hN' ∈ Gamma1 N
  rw [Gamma1_mem]
  refine ⟨h11, h00, ?_⟩
  show ((-((N : ℤ) * δ 0 1) : ℤ) : ZMod N) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨-δ 0 1, by ring⟩

/-- The `S`-conjugate of `Γ₁(N)`, read back inside `SL(2, ℤ)`. -/
def GammaS (N : ℕ) : Subgroup SL(2, ℤ) :=
  (ConjAct.toConjAct ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ • Γ₁(N)).comap
    (Matrix.SpecialLinearGroup.mapGL ℝ)

theorem mem_conj_iff (g x : GL (Fin 2) ℝ) (Γ : Subgroup (GL (Fin 2) ℝ)) :
    x ∈ ConjAct.toConjAct g⁻¹ • Γ ↔ g * x * g⁻¹ ∈ Γ := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]

theorem mem_GammaS_iff {γ : SL(2, ℤ)} :
    γ ∈ GammaS N ↔ ((ModularGroup.S * γ * ModularGroup.S⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ Γ₁(N) := by
  rw [GammaS, Subgroup.mem_comap, mem_conj_iff, coeGL_mul, coeGL_mul, coeGL_inv]
  rfl

theorem mem_GammaS_of {γ : SL(2, ℤ)} (h : ModularGroup.S * γ * ModularGroup.S⁻¹ ∈ Gamma1 N) :
    γ ∈ GammaS N :=
  mem_GammaS_iff.mpr ⟨_, h, rfl⟩

theorem conj_mem_Gamma1_of_mem_GammaS {γ : SL(2, ℤ)} (h : γ ∈ GammaS N) :
    ModularGroup.S * γ * ModularGroup.S⁻¹ ∈ Gamma1 N := by
  rw [mem_GammaS_iff] at h
  obtain ⟨γ₁, hγ₁, e⟩ := h
  have : γ₁ = ModularGroup.S * γ * ModularGroup.S⁻¹ :=
    Matrix.SpecialLinearGroup.mapGL_injective e
  rwa [← this]

theorem not_mem_GammaS_iff {γ : SL(2, ℤ)} :
    γ ∉ GammaS N ↔ ModularGroup.S * γ * ModularGroup.S⁻¹ ∉ Gamma1 N :=
  not_congr ⟨conj_mem_Gamma1_of_mem_GammaS, mem_GammaS_of⟩

theorem Gamma_le_GammaS (N : ℕ) : CongruenceSubgroup.Gamma N ≤ GammaS N := fun _ hγ =>
  mem_GammaS_of (Gamma_le_Gamma1 N (conj_mem_Gamma ModularGroup.S hγ))

private instance instFiniteIndexGammaS (N : ℕ) [NeZero N] : (GammaS N).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_GammaS N)

theorem T_pow_mem_GammaS (N : ℕ) : ModularGroup.T ^ N ∈ GammaS N :=
  Gamma_le_GammaS N (T_pow_mem_Gamma N)

theorem STS_mem_GammaS (N : ℕ) :
    ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹ ∈ GammaS N := by
  apply mem_GammaS_of
  have : ModularGroup.S * (ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹) * ModularGroup.S⁻¹ =
      ModularGroup.T := by
    rw [ModularGroup.S_inv]
    simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc, S_mul_S, one_mul]
    rw [mul_assoc, S_mul_S]
    simp
  rw [this]
  exact T_mem_Gamma1 N

theorem natCast_mem_strictPeriods_GammaS (N : ℕ) :
    (N : ℝ) ∈ ((GammaS N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T ^ N, T_pow_mem_GammaS N, ?_⟩
  apply Units.ext
  ext i j
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    ← zpow_natCast, ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom_apply]

theorem GammaS_le_conjS (N : ℕ) :
    ((GammaS N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ • Γ₁(N) :=
  Subgroup.map_comap_le _ _

theorem GammaS_le_conj_g₀ (N : ℕ) [NeZero N] :
    ((GammaS N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (frickeGL N * ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹)⁻¹ • Γ₁(N) := by
  rintro x ⟨γ, hγ, rfl⟩
  rw [mem_conj_iff]
  have hmem := conj_mem_Gamma1_of_mem_GammaS hγ
  have e : frickeGL N * ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ *
      Matrix.SpecialLinearGroup.mapGL ℝ γ *
        (frickeGL N * ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹)⁻¹ =
      frickeGL N * ((ModularGroup.S * γ * ModularGroup.S⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        (frickeGL N)⁻¹ := by
    rw [← S_conj_eq, coeGL_mul, coeGL_mul, coeGL_inv, mul_inv_rev, inv_inv]
    simp only [mul_assoc]
    rfl
  rw [e]
  exact fricke_conj_mem hmem

end Group

section Forms

variable {N : ℕ} [NeZero N] {k w : ℤ}

/-- Restriction of scalars along an inclusion of level subgroups. -/
def restrictMF {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ' ≤ Γ) (f : ModularForm Γ k) :
    ModularForm Γ' k where
  toFun := f
  slash_action_eq' A hA := f.slash_action_eq' A (h hA)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

/-- The pin's `g₀ = frickeGL N * S⁻¹`. -/
def g₀ (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  frickeGL N * ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹

def Gform (f : ModularForm Γ₁(N) k) :
    ModularForm ((GammaS N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k :=
  restrictMF (GammaS_le_conj_g₀ N) (ModularForm.translate f (g₀ N))

theorem coe_Gform (f : ModularForm Γ₁(N) k) : (⇑(Gform f) : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[k] g₀ N := rfl

def Thetaform (ϑ : ModularForm Γ₁(N) w) :
    ModularForm ((GammaS N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) w :=
  restrictMF (GammaS_le_conjS N)
    (ModularForm.translate ϑ ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))

omit [NeZero N] in
theorem coe_Thetaform (ϑ : ModularForm Γ₁(N) w) :
    (⇑(Thetaform ϑ) : ℍ → ℂ) = (⇑ϑ : ℍ → ℂ) ∣[w] ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) :=
  rfl

/-- The pin's diagonal element `!![1, 0; 0, N]`. -/
def diagGL (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 0; 0, (N : ℝ)]
    (by rw [Matrix.det_fin_two_of]; simp [NeZero.ne N])

@[scoped simp]
theorem val_diagGL : ((diagGL N : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(1 : ℝ), 0; 0, (N : ℝ)] := rfl

theorem val_S : (((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(0 : ℝ), -1; 1, 0] := by
  ext i j
  rw [show (((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
    ((ModularGroup.S i j : ℤ) : ℝ) from rfl, ModularGroup.S]
  fin_cases i <;> fin_cases j <;> simp

theorem g₀_eq_diagGL : g₀ N = diagGL N := by
  rw [g₀, mul_inv_eq_iff_eq_mul]
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, val_frickeGL, val_diagGL, val_S]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_diagGL : ((diagGL N).det : ℝ) = (N : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_diagGL, Matrix.det_fin_two_of]; ring

theorem det_diagGL_pos : 0 < ((diagGL N).det : ℝ) := by
  rw [det_diagGL]; exact_mod_cast NeZero.pos N

theorem coe_diagGL_smul (τ : ℍ) : ((diagGL N • τ : ℍ) : ℂ) = (τ : ℂ) / (N : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos det_diagGL_pos]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_diagGL]

theorem denom_diagGL (τ : ℍ) : UpperHalfPlane.denom (diagGL N) τ = N := by
  simp [UpperHalfPlane.denom, val_diagGL]

theorem σ_diagGL : UpperHalfPlane.σ (diagGL N) = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, ite_eq_left det_diagGL_pos]

theorem slash_diagGL_apply (k : ℤ) (φ : ℍ → ℂ) (τ : ℍ) :
    (φ ∣[k] diagGL N) τ = ((N : ℂ))⁻¹ * φ (diagGL N • τ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [ModularForm.slash_apply, σ_diagGL, det_diagGL, denom_diagGL]
  simp only [ContinuousAlgEquiv.refl_apply]
  have habs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [habs]
  push_cast
  rw [show φ (diagGL N • τ) * (N : ℂ) ^ (k - 1) * (N : ℂ) ^ (-k) =
      ((N : ℂ) ^ (k - 1) * (N : ℂ) ^ (-k)) * φ (diagGL N • τ) by ring, ← zpow_add₀ hN,
    show k - 1 + -k = -1 by ring, zpow_neg_one]

theorem qParam_diagGL_smul (τ : ℍ) :
    Periodic.qParam 1 ((diagGL N • τ : ℍ) : ℂ) = Periodic.qParam (N : ℝ) τ := by
  simp only [Periodic.qParam, coe_diagGL_smul]
  congr 1
  push_cast
  ring

theorem natCast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)

theorem coeff_qExpansion_Gform (f : ModularForm Γ₁(N) k) (n : ℕ) :
    (qExpansion (N : ℝ) (⇑(Gform f) : ℍ → ℂ)).coeff n =
      ((N : ℂ))⁻¹ * (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n := by
  set c : ℕ → ℂ := fun n => ((N : ℂ))⁻¹ * (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n with hc
  have hsum : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam (N : ℝ) τ ^ m) (Gform f τ) := by
    intro τ
    have h1 := hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N)) f.holo'
      (ModularFormClass.bdd_at_infty f) (diagGL N • τ)
    have h2 := h1.mul_left ((N : ℂ))⁻¹
    have happ : (Gform f : ℍ → ℂ) τ = ((N : ℂ))⁻¹ * f (diagGL N • τ) := by
      rw [coe_Gform, g₀_eq_diagGL, slash_diagGL_apply]
    rw [happ]
    convert h2 using 1
    funext m
    rw [qParam_diagGL_smul, smul_eq_mul, smul_eq_mul, hc]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique natCast_pos (natCast_mem_strictPeriods_GammaS N)
    hsum n).symm

theorem Gform_slash_S (f : ModularForm Γ₁(N) k) :
    (⇑(Gform f) : ℍ → ℂ) ∣[k] ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (⇑f : ℍ → ℂ) ∣[k] frickeGL N := by
  rw [coe_Gform, ← SlashAction.slash_mul, g₀, inv_mul_cancel_right]

omit [NeZero N] in
theorem slash_neg_one (ϑ : ModularForm Γ₁(N) w) :
    (⇑ϑ : ℍ → ℂ) ∣[w] (((-1 : SL(2, ℤ))) : GL (Fin 2) ℝ) = ((-1 : ℂ) ^ (-w)) • (⇑ϑ : ℍ → ℂ) := by
  funext τ
  have h1 : ((⇑ϑ : ℍ → ℂ) ∣[w] (((-1 : SL(2, ℤ))) : GL (Fin 2) ℝ)) τ =
      ((⇑ϑ : ℍ → ℂ) ∣[w] (-1 : SL(2, ℤ))) τ := rfl
  rw [h1, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) τ = -1 := by
    rw [ModularGroup.denom_apply]
    simp
  rw [hden, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [NeZero N] in
theorem Thetaform_slash_S (ϑ : ModularForm Γ₁(N) w) :
    (⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w] ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      ((-1 : ℂ) ^ (-w)) • (⇑ϑ : ℍ → ℂ) := by
  rw [coe_Thetaform, ← SlashAction.slash_mul, ← coeGL_mul, S_mul_S, slash_neg_one]

omit [NeZero N] in
theorem coeff_qExpansion_Thetaform_slash_S (ϑ : ModularForm Γ₁(N) w) (n : ℕ) :
    (qExpansion 1 ((⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w] ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))).coeff n
      = (-1 : ℂ) ^ (-w) * (qExpansion 1 (⇑ϑ : ℍ → ℂ)).coeff n := by
  rw [Thetaform_slash_S, qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero ϑ one_pos
    (one_mem_strictPeriods N))]
  simp

omit [NeZero N] in
theorem Thetaform_slash (ϑ : ModularForm Γ₁(N) w) (β : SL(2, ℤ)) :
    (⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w] (β : GL (Fin 2) ℝ) =
      (⇑ϑ : ℍ → ℂ) ∣[w] ((ModularGroup.S * β : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  rw [coe_Thetaform, ← SlashAction.slash_mul, ← coeGL_mul]

end Forms

section Arith

theorem dvd_pow_self_of_dvd_pow {g N b : ℕ} (hg : g ≠ 0) (hN : N ≠ 0) (h : g ∣ N ^ b) :
    g ∣ N ^ g := by
  rw [← Nat.factorization_le_iff_dvd hg (pow_ne_zero _ hN)]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ g.primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hp
    have hpN : p ∣ N := hpp.dvd_of_dvd_pow (hpg.trans h)
    have h1 : 1 ≤ N.factorization p := by
      rwa [Nat.Prime.dvd_iff_one_le_factorization hpp hN] at hpN
    calc g.factorization p ≤ g := (Nat.factorization_lt p hg).le
      _ ≤ g * N.factorization p := Nat.le_mul_of_pos_right _ h1
  · rw [Finsupp.notMem_support_iff.mp hp]
    exact Nat.zero_le _

theorem isIntegral_pow_mul_of_isIntegral_mul {N D b : ℕ} (hN : N ≠ 0) (hD : D ≠ 0) {x : ℂ}
    (h1 : IsIntegral ℤ ((N : ℂ) ^ b * x)) (h2 : IsIntegral ℤ ((D : ℂ) * x)) :
    IsIntegral ℤ ((N : ℂ) ^ D * x) := by
  set g : ℕ := Nat.gcd D (N ^ b) with hg
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hD

  have hbez : (g : ℤ) = (D : ℤ) * Nat.gcdA D (N ^ b) + ((N ^ b : ℕ) : ℤ) * Nat.gcdB D (N ^ b) :=
    Nat.gcd_eq_gcd_ab D (N ^ b)
  have hgx : IsIntegral ℤ ((g : ℂ) * x) := by
    have e : (g : ℂ) * x = (Nat.gcdA D (N ^ b) : ℂ) * ((D : ℂ) * x) +
        (Nat.gcdB D (N ^ b) : ℂ) * ((N : ℂ) ^ b * x) := by
      have := congr_arg (fun z : ℤ => (z : ℂ)) hbez
      push_cast at this
      rw [this]; ring
    rw [e]
    exact ((isIntegral_intCast _).mul h2).add ((isIntegral_intCast _).mul h1)

  have hgdvd : g ∣ N ^ D := by
    have h1' : g ∣ N ^ g := dvd_pow_self_of_dvd_pow hg0 hN (Nat.gcd_dvd_right _ _)
    have hle : g ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Nat.gcd_dvd_left _ _)
    exact h1'.trans (Nat.pow_dvd_pow N hle)
  obtain ⟨q, hq⟩ := hgdvd
  have e : (N : ℂ) ^ D * x = (q : ℂ) * ((g : ℂ) * x) := by
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm q, ← hq]; push_cast; ring
  rw [e]
  exact (isIntegral_natCast q).mul hgx

end Arith

section Main

variable {N : ℕ} [NeZero N] {k : ℤ}

theorem coeff_slash_fricke_mem_RN (hN : 2 ≤ N) (hk : Odd k → 3 ≤ N) (f : ModularForm Γ₁(N) k)
    {a : ℕ} (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a * (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n))
    (n : ℕ) :
    (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] frickeGL N)).coeff n ∈ RN N := by
  obtain ⟨w, m₀, a', δ, ϑ, hpar, hm₀, hδ, hsrc, hz, hne, hinv, hint, hdec⟩ :=
    ModularCurve.exists_gamma1_peaked_auxiliary_form N hN k hk

  have hG : ∀ n : ℕ, (qExpansion ((N : ℕ) : ℝ) (⇑(Gform f) : ℍ → ℂ)).coeff n ∈ RN N := by
    intro n
    rw [coeff_qExpansion_Gform]
    exact (RN N).mul_mem inv_natCast_mem_RN (mem_RN_of_isIntegral_mul (hf n))
  have hΘ : ∀ n : ℕ, (qExpansion ((N : ℕ) : ℝ) (⇑(Thetaform ϑ) : ℍ → ℂ)).coeff n ∈ RN N := fun n =>
    mem_RN_of_isIntegral_mul (hsrc n)
  have hΘS₀ : ∀ n : ℕ, n < m₀ → (qExpansion 1 ((⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w]
      ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))).coeff n = 0 := by
    intro n hn
    rw [coeff_qExpansion_Thetaform_slash_S, hz n hn, mul_zero]
  have hΘS₁ : ∃ v ∈ RN N, v * (qExpansion 1 ((⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w]
      ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))).coeff m₀ = 1 := by
    refine ⟨(-1 : ℂ) ^ (-w) * ((qExpansion 1 (⇑ϑ : ℍ → ℂ)).coeff m₀)⁻¹,
      (RN N).mul_mem (mem_RN_of_isIntegral (isIntegral_neg_one_zpow w))
        (mem_RN_of_isIntegral_mul hinv), ?_⟩
    rw [coeff_qExpansion_Thetaform_slash_S, mul_mul_mul_comm, neg_one_zpow_mul_self, one_mul,
      inv_mul_cancel₀ hne]
  have hΘS : ∀ n : ℕ, (qExpansion 1 ((⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w]
      ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))).coeff n ∈ RN N := by
    intro n
    rw [coeff_qExpansion_Thetaform_slash_S]
    exact (RN N).mul_mem (mem_RN_of_isIntegral (isIntegral_neg_one_zpow w))
      (mem_RN_of_isIntegral_mul (hint n))
  have hdecay : ∀ β : SL(2, ℤ),
      (∀ j : ℤ, β * ModularGroup.T ^ j ∉ GammaS N ∧ -(β * ModularGroup.T ^ j) ∉ GammaS N) →
      (β * ModularGroup.S⁻¹ ∉ GammaS N ∧ -(β * ModularGroup.S⁻¹) ∉ GammaS N) →
      ((⇑(Thetaform ϑ) : ℍ → ℂ) ∣[w] (β : GL (Fin 2) ℝ)) =O[atImInfty]
        fun τ : ℍ => Real.exp (-(2 * Real.pi * ((m₀ : ℝ) + δ)) * τ.im) := by
    intro β hT hS
    rw [Thetaform_slash]
    apply hdec (ModularGroup.S * β)
    ·
      constructor
      · intro hmem
        apply hS.2
        apply mem_GammaS_of
        have e : ModularGroup.S * -(β * ModularGroup.S⁻¹) * ModularGroup.S⁻¹ = ModularGroup.S * β := by
          rw [ModularGroup.S_inv]; simp only [mul_neg, neg_neg, mul_assoc, S_mul_S]; simp
        rwa [e]
      · intro hmem
        apply hS.1
        apply mem_GammaS_of
        have e : ModularGroup.S * (β * ModularGroup.S⁻¹) * ModularGroup.S⁻¹ = -(ModularGroup.S * β) := by
          rw [ModularGroup.S_inv]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, S_mul_S]; simp
        rwa [e]
    ·
      intro j
      constructor
      · intro hmem
        apply (hT j).1
        apply mem_GammaS_of
        simpa only [mul_assoc] using hmem
      · intro hmem
        apply (hT j).2
        apply mem_GammaS_of
        have e : ModularGroup.S * -(β * ModularGroup.T ^ j) * ModularGroup.S⁻¹ =
            -(ModularGroup.S * β * ModularGroup.T ^ j * ModularGroup.S⁻¹) := by
          simp only [mul_neg, neg_mul, mul_assoc]
        rwa [e]

  have key := ModularForm.qExpansion_slash_coeff_mem_of_peaked_auxiliary (GammaS N) N (NeZero.pos N)
    (T_pow_mem_GammaS N) (STS_mem_GammaS N) (RN N) hpar (Gform f) hG (Thetaform ϑ) hΘ m₀ hm₀
    hΘS₀ hΘS₁ hΘS δ hδ hdecay n
  rwa [Gform_slash_S] at key

theorem main_general (hN : 2 ≤ N) (hk : Odd k → 3 ≤ N) (f : ModularForm Γ₁(N) k)
    {a : ℕ} (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a * (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n)) :
    ∃ b : ℕ, ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ b *
      (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] frickeGL N)).coeff n) := by
  obtain ⟨D, hD, hBD⟩ := ModularCurve.exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff N
    f a hf (frickeGL N) (val_frickeGL N)
  refine ⟨D, fun n => ?_⟩
  obtain ⟨b, hb⟩ := coeff_slash_fricke_mem_RN hN hk f hf n
  exact isIntegral_pow_mul_of_isIntegral_mul (NeZero.ne N) hD hb (hBD n)

theorem coe_eq_zero_of_odd (hN : N = 2) (hk : Odd k) (f : ModularForm Γ₁(N) k) :
    (⇑f : ℍ → ℂ) = 0 := by
  subst hN
  have hmem : (-1 : SL(2, ℤ)) ∈ Gamma1 2 := by
    rw [Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
      neg_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, and_true]
    decide
  have h1 : (⇑f : ℍ → ℂ) ∣[k] (((-1 : SL(2, ℤ))) : GL (Fin 2) ℝ) = ⇑f :=
    SlashInvariantFormClass.slash_action_eq f _ ⟨-1, hmem, rfl⟩
  rw [slash_neg_one] at h1
  obtain ⟨r, hr⟩ := hk
  have hneg : (-1 : ℂ) ^ (-k) = -1 := by
    rw [hr, show -(2 * r + 1) = 2 * (-r - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  rw [hneg] at h1
  funext τ
  have := congr_fun h1 τ
  simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul] at this
  have h2 : (2 : ℂ) * f τ = 0 := by linear_combination -this
  simpa using h2

theorem slash_eq_self_of_one (hN : N = 1) (f : ModularForm Γ₁(N) k) (W : GL (Fin 2) ℝ)
    (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    (⇑f : ℍ → ℂ) ∣[k] W = ⇑f := by
  subst hN
  have hWS : W = ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    apply Units.ext
    rw [hW, val_S]
    simp
  rw [hWS]
  refine SlashInvariantFormClass.slash_action_eq f _ ⟨ModularGroup.S, ?_, rfl⟩
  show ModularGroup.S ∈ Gamma1 1
  rw [Gamma1_mem]
  refine ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem main (f : ModularForm Γ₁(N) k) (a : ℕ)
    (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a * (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    ∃ b : ℕ, ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ b *
      (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] W)).coeff n) := by
  by_cases hN1 : N = 1
  · refine ⟨a, fun n => ?_⟩
    rw [slash_eq_self_of_one hN1 f W hW]
    exact hf n
  have hN2 : 2 ≤ N := by
    have := NeZero.pos N
    omega
  have hWeq : W = frickeGL N := Units.ext hW
  by_cases hbad : N = 2 ∧ Odd k
  · refine ⟨0, fun n => ?_⟩
    rw [coe_eq_zero_of_odd hbad.1 hbad.2 f, SlashAction.zero_slash, qExpansion_zero]
    simpa using isIntegral_zero
  have hk : Odd k → 3 ≤ N := by
    intro hodd
    by_contra h
    exact hbad ⟨by omega, hodd⟩
  rw [hWeq]
  exact main_general hN2 hk f hf

end Main

end R1FrickeInt

/-- **Row 3 of SET-AF128 order C** (pin `S_` 628). -/
theorem ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff (N : ℕ)
    [NeZero N] {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) (a : ℕ)
    (hf : ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ a *
      (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff n))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    ∃ b : ℕ, ∀ n : ℕ, IsIntegral ℤ ((N : ℂ) ^ b *
      (UpperHalfPlane.qExpansion 1 ((⇑f : UpperHalfPlane → ℂ) ∣[k] W)).coeff n) :=
  R1FrickeInt.main f a hf W hW

/-! ## The pin's `A2ChartInt` engine (`S_…_isIntegral_level_pow_mul_qExpansion_slash_coeff`) -/

namespace A2ChartInt

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function ModularCurve
open R1FrickeInt
open scoped Real Manifold MatrixGroups ModularForm Topology Pointwise

section IntAway

variable {M : ℕ}

/-- Integrality at `p`: `M ^ a * x` is integral over `ℤ`. -/
def IntAt (M : ℕ) (a : ℕ) (x : ℂ) : Prop := IsIntegral ℤ ((M : ℂ) ^ a * x)

theorem IntAt.mono {a b : ℕ} {x : ℂ} (h : IntAt M a x) (hab : a ≤ b) : IntAt M b x := by
  unfold IntAt at h ⊢
  rw [show (M : ℂ) ^ b = (M : ℂ) ^ (b - a) * (M : ℂ) ^ a by rw [← pow_add, Nat.sub_add_cancel hab],
    mul_assoc]
  exact ((BDFricke.isIntegral_natCast M).pow _).mul h

theorem IntAt.mul_right {a : ℕ} {x y : ℂ} (h : IntAt M a x) (hy : IsIntegral ℤ y) :
    IntAt M a (x * y) := by
  unfold IntAt at h ⊢
  rw [← mul_assoc]
  exact h.mul hy

theorem IntAt.mul_left {a : ℕ} {x y : ℂ} (h : IntAt M a x) (hy : IsIntegral ℤ y) :
    IntAt M a (y * x) := by
  rw [mul_comm]; exact h.mul_right hy

theorem intAt_zero (a : ℕ) : IntAt M a 0 := by
  unfold IntAt; rw [mul_zero]; exact isIntegral_zero

theorem intAt_intCast (z : ℤ) : IntAt M 0 (z : ℂ) := by
  unfold IntAt; rw [pow_zero, one_mul]; exact BDFricke.isIntegral_intCast z

theorem intAt_of_zpow (hM : (M : ℂ) ≠ 0) {b : ℕ} {e : ℤ} {x : ℂ}
    (h : IsIntegral ℤ ((M : ℂ) ^ b * ((M : ℂ) ^ e * x))) : IntAt M (b + e.toNat) x := by
  unfold IntAt
  set t : ℕ := e.toNat with ht
  have hte : 0 ≤ (t : ℤ) - e := sub_nonneg.mpr (Int.self_le_toNat e)
  set u : ℕ := ((t : ℤ) - e).toNat with hu
  have hu' : (u : ℤ) = (t : ℤ) - e := Int.toNat_of_nonneg hte
  have key : (M : ℂ) ^ (b + t) * x = (M : ℂ) ^ u * ((M : ℂ) ^ b * ((M : ℂ) ^ e * x)) := by
    have h1 : (M : ℂ) ^ (b + t) = (M : ℂ) ^ ((b : ℤ) + t) := by
      rw [← zpow_natCast]; push_cast; ring_nf
    have h2 : (M : ℂ) ^ u = (M : ℂ) ^ ((t : ℤ) - e) := by rw [← zpow_natCast, hu']
    have h3 : (M : ℂ) ^ b = (M : ℂ) ^ (b : ℤ) := (zpow_natCast _ _).symm
    rw [h1, h2, h3, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hM, ← zpow_add₀ hM]
    congr 2; ring
  rw [key]
  exact ((BDFricke.isIntegral_natCast M).pow u).mul h

/-- Integrality away from `p`: the coefficients of `P` are integral after scaling by one power. -/
def IntAway (M : ℕ) (P : PowerSeries ℂ) : Prop := ∃ a : ℕ, ∀ n : ℕ, IntAt M a (P.coeff n)

end IntAway

section Group

variable {M : ℕ}

theorem T_zpow_mem_Gamma (M : ℕ) : ModularGroup.T ^ (M : ℤ) ∈ CongruenceSubgroup.Gamma M := by
  rw [Gamma_mem]
  simp only [ModularGroup.coe_T_zpow]
  simp

theorem conj_T_zpow_mem_Gamma1 (β : SL(2, ℤ)) : β * ModularGroup.T ^ (M : ℤ) * β⁻¹ ∈ Gamma1 M :=
  R1FrickeInt.Gamma_le_Gamma1 M (R1FrickeInt.conj_mem_Gamma β (T_zpow_mem_Gamma M))

theorem coeGL_one : ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 :=
  map_one (Matrix.SpecialLinearGroup.mapGL ℝ)

def conjMat (M : ℕ) (δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![δ 0 0, (M : ℤ) * δ 0 1; δ 1 0 / M, δ 1 1]

theorem det_conjMat (δ : SL(2, ℤ)) (h : (M : ℤ) ∣ δ 1 0) : (conjMat M δ).det = 1 := by
  obtain ⟨c, hc⟩ := h
  have hdet := Matrix.SpecialLinearGroup.det_coe δ
  rw [Matrix.det_fin_two] at hdet ⊢
  rcases eq_or_ne (M : ℤ) 0 with h0 | h0
  · simp only [conjMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hc, h0, zero_mul, Int.zero_ediv,
      mul_zero, sub_zero] at hdet ⊢
    linear_combination hdet
  · have h1 : (M : ℤ) * c / M = c := by rw [mul_comm]; exact Int.mul_ediv_cancel c h0
    simp only [conjMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hc, h1] at hdet ⊢
    linear_combination hdet

def conjSL (δ : SL(2, ℤ)) (h : (M : ℤ) ∣ δ 1 0) : SL(2, ℤ) := ⟨conjMat M δ, det_conjMat δ h⟩

@[scoped simp] theorem conjSL_apply_00 (δ : SL(2, ℤ)) (h : (M : ℤ) ∣ δ 1 0) : conjSL δ h 0 0 = δ 0 0 := rfl
@[scoped simp] theorem conjSL_apply_01 (δ : SL(2, ℤ)) (h : (M : ℤ) ∣ δ 1 0) :
    conjSL δ h 0 1 = (M : ℤ) * δ 0 1 := rfl
@[scoped simp] theorem conjSL_apply_10 (δ : SL(2, ℤ)) (h : (M : ℤ) ∣ δ 1 0) :
    conjSL δ h 1 0 = δ 1 0 / M := rfl
@[scoped simp] theorem conjSL_apply_11 (δ : SL(2, ℤ)) (h : (M : ℤ) ∣ δ 1 0) : conjSL δ h 1 1 = δ 1 1 := rfl

theorem heckeDiag_mul_mul_inv {δ : SL(2, ℤ)} (h : (M : ℤ) ∣ δ 1 0) (hM : M ≠ 0) :
    ModularForm.heckeDiagMatrix M * Matrix.SpecialLinearGroup.mapGL ℝ δ *
        (ModularForm.heckeDiagMatrix M)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ (conjSL δ h) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  obtain ⟨c, hc⟩ := h
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM
  have h10 : (conjSL δ ⟨c, hc⟩ : SL(2, ℤ)) 1 0 = c := by
    show δ 1 0 / M = c
    rw [hc]; exact Int.mul_ediv_cancel_left _ hM'
  simp only [Matrix.GeneralLinearGroup.coe_mul, ModularForm.val_heckeDiagMatrix hM]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hc]
  all_goals ring

theorem dvd_of_mem_Gamma1_sq {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma1 (M ^ 2)) : (M : ℤ) ∣ δ 1 0 := by
  rw [Gamma1_mem] at hδ
  have : ((M ^ 2 : ℕ) : ℤ) ∣ δ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hδ.2.2
  exact (show (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) from ⟨M, by push_cast; ring⟩).trans this

theorem conjSL_mem_Gamma {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma1 (M ^ 2)) (hM : M ≠ 0) :
    conjSL δ (dvd_of_mem_Gamma1_sq hδ) ∈ CongruenceSubgroup.Gamma M := by
  have hδ' := hδ
  rw [Gamma1_mem] at hδ'
  obtain ⟨h00, h11, h10⟩ := hδ'
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM
  have hdvd : (M : ℕ) ∣ M ^ 2 := ⟨M, by ring⟩

  have h00' : ((δ 0 0 : ℤ) : ZMod M) = 1 := by
    have := congrArg (ZMod.castHom hdvd (ZMod M)) h00
    simpa using this
  have h11' : ((δ 1 1 : ℤ) : ZMod M) = 1 := by
    have := congrArg (ZMod.castHom hdvd (ZMod M)) h11
    simpa using this
  have h10' : ((δ 1 0 / M : ℤ) : ZMod M) = 0 := by
    obtain ⟨c, hc⟩ : ((M ^ 2 : ℕ) : ℤ) ∣ δ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
    rw [hc, show ((M ^ 2 : ℕ) : ℤ) * c = M * (M * c) by push_cast; ring,
      Int.mul_ediv_cancel_left _ hM', ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨c, rfl⟩
  rw [Gamma_mem]
  refine ⟨h00', ?_, h10', h11'⟩
  show (((M : ℤ) * δ 0 1 : ℤ) : ZMod M) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨δ 0 1, rfl⟩

variable [NeZero M]

theorem le_conj_translate (β : SL(2, ℤ)) :
    Γ₁(M ^ 2) ≤ ConjAct.toConjAct ((β : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M)⁻¹ • Γ₁(M) := by
  rintro x ⟨δ, hδ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  have hM : M ≠ 0 := NeZero.ne M
  refine ⟨β * conjSL δ (dvd_of_mem_Gamma1_sq hδ) * β⁻¹,
    R1FrickeInt.Gamma_le_Gamma1 M (R1FrickeInt.conj_mem_Gamma β (conjSL_mem_Gamma hδ hM)), ?_⟩
  rw [map_mul, map_mul, map_inv, ← heckeDiag_mul_mul_inv (dvd_of_mem_Gamma1_sq hδ) hM]
  simp only [_root_.mul_inv_rev, mul_assoc]
  rfl

theorem le_conj_frickeGL (N : ℕ) [NeZero N] :
    Γ₁(N) ≤ ConjAct.toConjAct (frickeGL N)⁻¹ • Γ₁(N) := by
  rintro x ⟨δ, hδ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  have hδ' : δ ∈ Gamma1 N := hδ
  rw [Gamma1_mem] at hδ'
  obtain ⟨h00, h11, h10⟩ := hδ'
  have hdvd : (N : ℤ) ∣ δ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨R1FrickeInt.frickeConjSL δ hdvd hN', ?_, (R1FrickeInt.frickeGL_mul_mul_inv δ hdvd).symm⟩
  show R1FrickeInt.frickeConjSL δ hdvd hN' ∈ Gamma1 N
  rw [Gamma1_mem]
  refine ⟨h11, h00, ?_⟩
  show ((-((N : ℤ) * δ 0 1) : ℤ) : ZMod N) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨-δ 0 1, by ring⟩

/-- The pin's scalar element `!![M, 0; 0, M]`. -/
def scalarGL (M : ℕ) [NeZero M] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(M : ℝ), 0; 0, (M : ℝ)]
    (by rw [Matrix.det_fin_two_of]; simp [NeZero.ne M])

@[scoped simp]
theorem val_scalarGL : ((scalarGL M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(M : ℝ), 0; 0, (M : ℝ)] := rfl

theorem det_scalarGL : ((scalarGL M).det : ℝ) = (M : ℝ) * M := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_scalarGL, Matrix.det_fin_two_of]; ring

theorem det_scalarGL_pos : 0 < ((scalarGL M).det : ℝ) := by
  rw [det_scalarGL]; have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  positivity

theorem scalarGL_smul (τ : ℍ) : scalarGL M • τ = τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos det_scalarGL_pos]
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_scalarGL]
  field_simp

theorem denom_scalarGL (τ : ℍ) : UpperHalfPlane.denom (scalarGL M) τ = M := by
  simp [UpperHalfPlane.denom, val_scalarGL]

theorem σ_scalarGL : UpperHalfPlane.σ (scalarGL M) = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, ite_eq_left det_scalarGL_pos]

theorem slash_scalarGL_apply (k : ℤ) (φ : ℍ → ℂ) (τ : ℍ) :
    (φ ∣[k] scalarGL M) τ = (M : ℂ) ^ (k - 2) * φ τ := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [ModularForm.slash_apply, σ_scalarGL, det_scalarGL, denom_scalarGL, scalarGL_smul]
  simp only [ContinuousAlgEquiv.refl_apply]
  have habs : |((M : ℝ) * M)| = (M : ℝ) * M := abs_of_nonneg (by positivity)
  rw [habs]
  push_cast
  rw [show ((M : ℂ) * M) ^ (k - 1) = (M : ℂ) ^ (k - 1) * (M : ℂ) ^ (k - 1) from mul_zpow _ _ _]
  rw [show φ τ * ((M : ℂ) ^ (k - 1) * (M : ℂ) ^ (k - 1)) * (M : ℂ) ^ (-k)
      = ((M : ℂ) ^ (k - 1) * (M : ℂ) ^ (k - 1) * (M : ℂ) ^ (-k)) * φ τ by ring,
    ← zpow_add₀ hM, ← zpow_add₀ hM]
  congr 2; ring

theorem heckeDiag_mul_frickeGL :
    ModularForm.heckeDiagMatrix M * frickeGL (M ^ 2) =
      scalarGL M * (ModularGroup.S : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, ModularForm.val_heckeDiagMatrix (NeZero.ne M),
    R1FrickeInt.val_frickeGL, val_scalarGL]
  have hS : ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; 1, 0] := by
    ext i j
    rw [show ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((ModularGroup.S i j : ℤ) : ℝ)
      from rfl, ModularGroup.S]
    fin_cases i <;> fin_cases j <;> simp
  rw [hS]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

end Group

section Forms

variable {M : ℕ} [NeZero M] {k : ℤ}

theorem isBoundedAtImInfty_slash (f : ModularForm Γ₁(M) k) (α : SL(2, ℤ)) :
    IsBoundedAtImInfty ((⇑f : ℍ → ℂ) ∣[k] (α : GL (Fin 2) ℝ)) := by
  rw [← OnePoint.isBoundedAt_infty_iff, ← OnePoint.IsBoundedAt.smul_iff]
  apply f.bdd_at_cusps'
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z]
  exact isCusp_SL2Z_iff'.mpr ⟨α, rfl⟩

omit [NeZero M] in
theorem mdifferentiable_slash (f : ModularForm Γ₁(M) k) (α : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((⇑f : ℍ → ℂ) ∣[k] (α : GL (Fin 2) ℝ)) :=
  f.holo'.slash k _

omit [NeZero M] in
theorem natCast_mem_strictPeriods_conj (β : SL(2, ℤ)) :
    (M : ℝ) ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ β)⁻¹ • Γ₁(M)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    inv_inv, ConjAct.toConjAct_smul]
  refine ⟨_, conj_T_zpow_mem_Gamma1 (M := M) β, ?_⟩
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (M : ℤ)) =
      Matrix.GeneralLinearGroup.upperRightHom (M : ℝ) := by
    apply Units.ext
    ext i j
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom_apply]
  rw [map_mul, map_mul, map_inv, hT]

omit [NeZero M] in
theorem periodic_slash (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) :
    Periodic (((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) ∘ ofComplex) (M : ℝ) := by
  have := SlashInvariantFormClass.periodic_comp_ofComplex
    (SlashInvariantForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ β))
    (natCast_mem_strictPeriods_conj (M := M) β)
  rwa [SlashInvariantForm.coe_translate] at this

theorem natCast_pos_local : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)

theorem hasSum_slash (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (τ : ℍ) :
    HasSum (fun n : ℕ => (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ))).coeff n •
      Periodic.qParam (M : ℝ) τ ^ n) (((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) τ) :=
  hasSum_qExpansion natCast_pos_local (periodic_slash f β) (mdifferentiable_slash f β)
    (isBoundedAtImInfty_slash f β) τ

theorem analyticAt_cuspFunction_slash (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ))) 0 :=
  analyticAt_cuspFunction_zero natCast_pos_local (periodic_slash f β) (mdifferentiable_slash f β)
    (isBoundedAtImInfty_slash f β)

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

theorem coeff_slash_eq_of_hasSum (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) {c : ℕ → ℂ}
    (hc : ∀ τ : ℍ, HasSum (fun n : ℕ => c n • Periodic.qParam (M : ℝ) τ ^ n)
      (((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) τ)) (n : ℕ) :
    (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ))).coeff n = c n :=
  (qExpansion_coeff_unique' (natCast_pos_local (M := M)) (analyticAt_cuspFunction_slash f β) hc n).symm

scoped instance instNeZeroPowTwo : NeZero (M ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne M)⟩

def Fform (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) : ModularForm Γ₁(M ^ 2) k :=
  ModularCurve.restrictForm (le_conj_translate β)
    (ModularForm.translate f ((β : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M))

theorem coe_Fform (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) :
    (⇑(Fform f β) : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[k] ((β : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M) :=
  rfl

theorem Fform_apply (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (τ : ℍ) :
    Fform f β τ = (M : ℂ) ^ (k - 1) *
      ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) (ModularForm.heckeDiagMatrix M • τ) := by
  rw [show (Fform f β : ℍ → ℂ) τ = ((⇑f : ℍ → ℂ) ∣[k] ((β : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M)) τ
    from rfl, SlashAction.slash_mul, ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne M)]

theorem qParam_heckeDiag_smul (τ : ℍ) :
    Periodic.qParam (M : ℝ) ((ModularForm.heckeDiagMatrix M • τ : ℍ) : ℂ) = Periodic.qParam 1 τ := by
  simp only [Periodic.qParam]
  rw [ModularForm.coe_heckeDiagMatrix_smul (NeZero.ne M)]
  congr 1
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  push_cast
  field_simp

theorem coeff_qExpansion_Fform (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (n : ℕ) :
    (qExpansion 1 (Fform f β)).coeff n =
      (M : ℂ) ^ (k - 1) * (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ))).coeff n := by
  set c : ℕ → ℂ := fun n => (M : ℂ) ^ (k - 1) *
    (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ))).coeff n with hc
  have hsum : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (Fform f β τ) := by
    intro τ
    have := (hasSum_slash f β (ModularForm.heckeDiagMatrix M • τ)).mul_left ((M : ℂ) ^ (k - 1))
    rw [qParam_heckeDiag_smul, ← Fform_apply] at this
    convert this using 1
    funext m
    simp only [hc, smul_eq_mul]; ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (R1FrickeInt.one_mem_strictPeriods (M ^ 2))
    hsum n).symm

def FWform (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) : ModularForm Γ₁(M ^ 2) k :=
  ModularCurve.restrictForm (le_conj_frickeGL (M ^ 2))
    (ModularForm.translate (Fform f β) (R1FrickeInt.frickeGL (M ^ 2)))

theorem coe_FWform (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) :
    (⇑(FWform f β) : ℍ → ℂ) = (⇑(Fform f β) : ℍ → ℂ) ∣[k] frickeGL (M ^ 2) := rfl

theorem slash_scalarGL_S (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) :
    (⇑f : ℍ → ℂ) ∣[k] ((β : GL (Fin 2) ℝ) * scalarGL M * (ModularGroup.S : GL (Fin 2) ℝ)) =
      (M : ℂ) ^ (k - 2) • ((⇑f : ℍ → ℂ) ∣[k] ((β * ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
  have h1 : (⇑f : ℍ → ℂ) ∣[k] ((β : GL (Fin 2) ℝ) * scalarGL M) =
      (M : ℂ) ^ (k - 2) • ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) := by
    funext τ
    rw [SlashAction.slash_mul, slash_scalarGL_apply, Pi.smul_apply, smul_eq_mul]
  rw [SlashAction.slash_mul, h1, R1FrickeInt.coeGL_mul, SlashAction.slash_mul]
  exact ModularForm.SL_smul_slash k ModularGroup.S _ _

theorem FWform_apply (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (τ : ℍ) :
    FWform f β τ = (M : ℂ) ^ (2 * k - 3) *
      ((⇑f : ℍ → ℂ) ∣[k] ((β * ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))
        (ModularForm.heckeDiagMatrix M • τ) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have e1 : (FWform f β : ℍ → ℂ) τ = (((⇑f : ℍ → ℂ) ∣[k] ((β : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M))
      ∣[k] R1FrickeInt.frickeGL (M ^ 2)) τ := rfl
  have e2 : (β : GL (Fin 2) ℝ) * ModularForm.heckeDiagMatrix M * R1FrickeInt.frickeGL (M ^ 2) =
      ((β : GL (Fin 2) ℝ) * scalarGL M * (ModularGroup.S : GL (Fin 2) ℝ)) * ModularForm.heckeDiagMatrix M := by
    rw [mul_assoc, heckeDiag_mul_frickeGL, ← mul_assoc, ← mul_assoc]
  rw [e1, ← SlashAction.slash_mul, e2, SlashAction.slash_mul,
    ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne M), slash_scalarGL_S, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, ← zpow_add₀ hM]
  congr 2; ring

theorem coeff_qExpansion_FWform (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (n : ℕ) :
    (qExpansion 1 (FWform f β)).coeff n = (M : ℂ) ^ (2 * k - 3) *
      (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] ((β * ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))).coeff n := by
  set c : ℕ → ℂ := fun n => (M : ℂ) ^ (2 * k - 3) *
    (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] ((β * ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ))).coeff n
    with hc
  have hsum : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (FWform f β τ) := by
    intro τ
    have := (hasSum_slash f (β * ModularGroup.S) (ModularForm.heckeDiagMatrix M • τ)).mul_left
      ((M : ℂ) ^ (2 * k - 3))
    rw [qParam_heckeDiag_smul, ← FWform_apply] at this
    convert this using 1
    funext m
    simp only [hc, smul_eq_mul]; ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (R1FrickeInt.one_mem_strictPeriods (M ^ 2))
    hsum n).symm

end Forms

section Moves

variable {M : ℕ} [NeZero M] {k : ℤ}

def qM (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) : PowerSeries ℂ :=
  qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ))

def zeta (M : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / M)

theorem zeta_pow_M : zeta M ^ M = 1 := (Complex.isPrimitiveRoot_exp M (NeZero.ne M)).pow_eq_one

theorem isIntegral_zeta : IsIntegral ℤ (zeta M) :=
  (Complex.isPrimitiveRoot_exp M (NeZero.ne M)).isIntegral (NeZero.pos M)

theorem isIntegral_zeta_inv : IsIntegral ℤ (zeta M)⁻¹ := by
  have hM : 0 < M := NeZero.pos M
  have : (zeta M)⁻¹ = zeta M ^ (M - 1) := by
    have hz : zeta M ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
    rw [eq_comm, ← mul_inv_eq_one₀ (inv_ne_zero hz), inv_inv, ← pow_succ, Nat.sub_add_cancel hM,
      zeta_pow_M]
  rw [this]; exact isIntegral_zeta.pow _

omit [NeZero M] in
theorem qParam_vadd (t : ℝ) (τ : ℍ) :
    Periodic.qParam (M : ℝ) (((t +ᵥ τ : ℍ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * t / M) * Periodic.qParam (M : ℝ) τ := by
  simp only [Periodic.qParam, UpperHalfPlane.coe_vadd]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coeff_qM_mul_T_zpow (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (j : ℤ) (n : ℕ) :
    (qM f (β * ModularGroup.T ^ j)).coeff n =
      Complex.exp (2 * π * Complex.I * j / M) ^ n * (qM f β).coeff n := by
  unfold qM
  apply coeff_slash_eq_of_hasSum
  intro τ
  have happ : ((⇑f : ℍ → ℂ) ∣[k] ((β * ModularGroup.T ^ j : SL(2, ℤ)) : GL (Fin 2) ℝ)) τ =
      ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) ((j : ℝ) +ᵥ τ) := by
    rw [R1FrickeInt.coeGL_mul, SlashAction.slash_mul]
    set φ : ℍ → ℂ := (⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ) with hφ
    have h1 : (φ ∣[k] ((ModularGroup.T ^ j : SL(2, ℤ)) : GL (Fin 2) ℝ)) τ =
        (φ ∣[k] (ModularGroup.T ^ j : SL(2, ℤ))) τ := rfl
    rw [h1, ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul]
    have hden : UpperHalfPlane.denom (ModularGroup.T ^ j : SL(2, ℤ)) τ = 1 := by
      rw [ModularGroup.denom_apply]
      simp only [ModularGroup.coe_T_zpow]
      simp
    rw [hden, one_zpow, mul_one]
  rw [happ]
  have := hasSum_slash f β ((j : ℝ) +ᵥ τ)
  convert this using 1
  funext m
  rw [qParam_vadd, mul_pow, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem coeff_qM_mul_neg_one (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) (n : ℕ) :
    (qM f (β * (-1))).coeff n = (-1 : ℂ) ^ (-k) * (qM f β).coeff n := by
  unfold qM
  apply coeff_slash_eq_of_hasSum
  intro τ
  have happ : ((⇑f : ℍ → ℂ) ∣[k] ((β * (-1) : SL(2, ℤ)) : GL (Fin 2) ℝ)) τ =
      (-1 : ℂ) ^ (-k) * ((⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ)) τ := by
    rw [R1FrickeInt.coeGL_mul, SlashAction.slash_mul]
    set φ : ℍ → ℂ := (⇑f : ℍ → ℂ) ∣[k] (β : GL (Fin 2) ℝ) with hφ
    have h1 : (φ ∣[k] (((-1 : SL(2, ℤ))) : GL (Fin 2) ℝ)) τ = (φ ∣[k] (-1 : SL(2, ℤ))) τ := rfl
    rw [h1, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul, one_smul]
    have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) τ = -1 := by
      rw [ModularGroup.denom_apply]
      simp
    rw [hden, mul_comm]
  rw [happ]
  have := (hasSum_slash f β τ).mul_left ((-1 : ℂ) ^ (-k))
  convert this using 1
  funext m
  simp only [smul_eq_mul]; ring

theorem intAway_mul_T_zpow (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ)) {j : ℤ} (hj : j = 1 ∨ j = -1)
    (h : IntAway M (qM f β)) : IntAway M (qM f (β * ModularGroup.T ^ j)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  rw [coeff_qM_mul_T_zpow]
  refine (ha n).mul_left (IsIntegral.pow ?_ n)
  rcases hj with rfl | rfl
  · have : Complex.exp (2 * π * Complex.I * ((1 : ℤ) : ℂ) / M) = zeta M := by
      unfold zeta; congr 1; push_cast; ring
    rw [this]; exact isIntegral_zeta
  · have : Complex.exp (2 * π * Complex.I * ((-1 : ℤ) : ℂ) / M) = (zeta M)⁻¹ := by
      unfold zeta; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [this]; exact isIntegral_zeta_inv

theorem intAway_mul_neg_one (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ))
    (h : IntAway M (qM f β)) : IntAway M (qM f (β * (-1))) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  rw [coeff_qM_mul_neg_one]
  exact (ha n).mul_left (R1FrickeInt.isIntegral_neg_one_zpow k)

theorem intAway_mul_S (f : ModularForm Γ₁(M) k) (β : SL(2, ℤ))
    (h : IntAway M (qM f β)) : IntAway M (qM f (β * ModularGroup.S)) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  obtain ⟨a, ha⟩ := h

  set a' : ℕ := a + (1 - k).toNat with ha'
  have hF : ∀ n : ℕ, IsIntegral ℤ ((((M ^ 2 : ℕ) : ℂ)) ^ a' * (qExpansion 1 (⇑(Fform f β) : ℍ → ℂ)).coeff n) := by
    intro n
    rw [coeff_qExpansion_Fform]

    have hnat : (0 : ℤ) ≤ 2 * (a' : ℤ) + (k - 1) - a := by
      have : (1 - k : ℤ) ≤ ((1 - k).toNat : ℤ) := Int.self_le_toNat _
      simp only [ha', Nat.cast_add]; omega
    set u : ℕ := (2 * (a' : ℤ) + (k - 1) - a).toNat with hu
    have hu' : (u : ℤ) = 2 * (a' : ℤ) + (k - 1) - a := Int.toNat_of_nonneg hnat
    have key : (((M ^ 2 : ℕ) : ℂ)) ^ a' * ((M : ℂ) ^ (k - 1) * (qM f β).coeff n) =
        (M : ℂ) ^ u * ((M : ℂ) ^ a * (qM f β).coeff n) := by
      have e1 : (((M ^ 2 : ℕ) : ℂ)) ^ a' = (M : ℂ) ^ (2 * (a' : ℤ)) := by
        push_cast; rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]; norm_num
      have e2 : (M : ℂ) ^ u = (M : ℂ) ^ (2 * (a' : ℤ) + (k - 1) - a) := by rw [← zpow_natCast, hu']
      have e3 : (M : ℂ) ^ a = (M : ℂ) ^ (a : ℤ) := (zpow_natCast _ _).symm
      rw [e1, e2, e3, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hM, ← zpow_add₀ hM]
      congr 2; ring
    change IsIntegral ℤ ((((M ^ 2 : ℕ) : ℂ)) ^ a' * ((M : ℂ) ^ (k - 1) * (qM f β).coeff n))
    rw [key]
    exact ((BDFricke.isIntegral_natCast M).pow u).mul (ha n)

  obtain ⟨b, hb⟩ := ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff (M ^ 2)
    (Fform f β) a' hF (R1FrickeInt.frickeGL (M ^ 2)) (R1FrickeInt.val_frickeGL (M ^ 2))

  refine ⟨2 * b + (2 * k - 3).toNat, fun n => ?_⟩
  have hbn := hb n
  rw [← coe_FWform, coeff_qExpansion_FWform] at hbn
  have e1 : (((M ^ 2 : ℕ) : ℂ)) ^ b = (M : ℂ) ^ (2 * b) := by push_cast; rw [← pow_mul]
  rw [e1] at hbn
  exact intAt_of_zpow hM hbn

theorem qParam_one_eq_pow (τ : ℍ) : Periodic.qParam 1 τ = Periodic.qParam (M : ℝ) τ ^ M := by
  simp only [Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  push_cast
  field_simp

theorem intAway_one (f : ModularForm Γ₁(M) k) {p : PowerSeries ℤ} (hp : IsIntegralQExp f p) :
    IntAway M (qM f 1) := by
  classical
  refine ⟨0, fun n => ?_⟩

  set c : ℕ → ℂ := fun n => if (M : ℕ) ∣ n then ((PowerSeries.coeff (n / M) p : ℤ) : ℂ) else 0 with hc
  have hslash1 : ((⇑f : ℍ → ℂ) ∣[k] ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ)) = ⇑f := by
    rw [coeGL_one, SlashAction.slash_one]
  have hcoeff : (qM f 1).coeff n = c n := by
    unfold qM
    apply coeff_slash_eq_of_hasSum
    intro τ
    rw [hslash1]
    have h1 := hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (R1FrickeInt.one_mem_strictPeriods M)) f.holo'
      (ModularFormClass.bdd_at_infty f) τ
    have hMpos : 0 < M := NeZero.pos M
    have hinj : Function.Injective fun m : ℕ => M * m := mul_right_injective₀ hMpos.ne'
    have hsupp : ∀ x ∉ Set.range (fun m : ℕ => M * m),
        (fun m => c m • Periodic.qParam (M : ℝ) τ ^ m) x = 0 := by
      intro x hx
      have : ¬ (M : ℕ) ∣ x := by
        rintro ⟨y, rfl⟩; exact hx ⟨y, rfl⟩
      simp [hc, this]
    refine (hinj.hasSum_iff hsupp).1 ?_
    convert h1 using 1
    funext m
    simp only [comp_apply, hc, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hMpos]
    rw [qParam_one_eq_pow (M := M) τ, ← pow_mul, hp.coeff m]
  rw [hcoeff, hc]
  dsimp only
  split_ifs
  · exact intAt_intCast _
  · exact intAt_zero 0

end Moves

section Main

variable {M : ℕ} [NeZero M] {k : ℤ}

theorem intAway_all (f : ModularForm Γ₁(M) k) {p : PowerSeries ℤ} (hp : IsIntegralQExp f p)
    (γ : SL(2, ℤ)) : IntAway M (qM f γ) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hmem using Subgroup.closure_induction_right with
  | one => exact intAway_one f hp
  | mul_right x hx y hy ih =>
    rcases hy with rfl | rfl
    · exact intAway_mul_S f x ih
    · simpa using intAway_mul_T_zpow f x (j := 1) (Or.inl rfl) ih
  | mul_inv_cancel x hx y hy ih =>
    rcases hy with rfl | rfl
    ·
      have hS : (ModularGroup.S : SL(2, ℤ))⁻¹ = ModularGroup.S * (-1) := by
        ext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [hS, ← mul_assoc]
      exact intAway_mul_neg_one f _ (intAway_mul_S f x ih)
    · rw [show (ModularGroup.T : SL(2, ℤ))⁻¹ = ModularGroup.T ^ (-1 : ℤ) by rw [zpow_neg, zpow_one]]
      exact intAway_mul_T_zpow f x (Or.inr rfl) ih

theorem main (f : ModularForm Γ₁(M) k) {p : PowerSeries ℤ} (hp : IsIntegralQExp f p) (γ : SL(2, ℤ)) :
    ∃ a : ℕ, ∀ n : ℕ, IsIntegral ℤ ((M : ℂ) ^ a *
      (qExpansion M ((⇑f : ℍ → ℂ) ∣[k] γ)).coeff n) := by
  obtain ⟨a, ha⟩ := intAway_all f hp γ
  exact ⟨a, ha⟩

end Main

end A2ChartInt

/-- **Row 2 of SET-AF128 order C** (pin `S_` 709). -/
theorem ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_coeff (M : ℕ) [NeZero M]
    {k : ℤ} (f : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    {p : PowerSeries ℤ} (hp : ModularCurve.IsIntegralQExp f p) (γ : SL(2, ℤ)) :
    ∃ a : ℕ, ∀ n : ℕ, IsIntegral ℤ ((M : ℂ) ^ a *
      (UpperHalfPlane.qExpansion M ((⇑f : UpperHalfPlane → ℂ) ∣[k] γ)).coeff n) :=
  A2ChartInt.main f hp γ

/-- **Row 1 of SET-AF128 order C** (pin `S_` 83). -/
theorem ModularCurve.exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0 (M : ℕ) [NeZero M] {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    {p : PowerSeries ℤ} (hp : ModularCurve.IsIntegralQExp f p)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) :
    ∃ (a : ℕ) (f₁ : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
      (p₁ : PowerSeries ℤ), ModularCurve.IsIntegralQExp f₁ p₁ ∧
        (⇑f₁ : UpperHalfPlane → ℂ) = ((M : ℂ) ^ a) • ((⇑f : UpperHalfPlane → ℂ) ∣[k] γ) := by
  classical
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h1per : (1 : ℝ) ∈ Γ₁(M).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  obtain ⟨D, f₁', p₁', hD, hp₁', hf₁'⟩ :=
    ModularCurve.exists_isIntegralQExp_smul_slash_of_mem_Gamma0 M f hp γ hγ
  have hDC : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD
  set g : ModularForm Γ₁(M) k := ((D : ℂ)⁻¹) • f₁' with hgdef
  have hg : (⇑g : ℍ → ℂ) = ((⇑f : ℍ → ℂ) ∣[k] γ) := by
    rw [hgdef, FunLike.coe_smul, hf₁', smul_smul, inv_mul_cancel₀ hDC, one_smul]
  have hqg : ∀ n : ℕ, (qExpansion 1 (⇑g : ℍ → ℂ)).coeff n =
      ((D : ℂ)⁻¹) * ((PowerSeries.coeff n p₁' : ℤ) : ℂ) := by
    intro n
    rw [hgdef, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1per, map_smul,
      smul_eq_mul, ← hp₁'.coeff n]
  have hper : Function.Periodic ((⇑g : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex g h1per
  have hfact : Fact (IsCusp OnePoint.infty Γ₁(M)) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1per⟩
  have hbdd : IsBoundedAtImInfty (⇑g : ℍ → ℂ) := ModularFormClass.bdd_at_infty g
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑g : ℍ → ℂ) := ModularFormClass.holo g
  have hPC : ∀ n : ℕ, (qExpansion (M : ℝ) ((⇑f : ℍ → ℂ) ∣[k] γ)).coeff (M * n) =
      (qExpansion 1 (⇑g : ℍ → ℂ)).coeff n := by
    intro n
    have h := UpperHalfPlane.qExpansion_coeff_nat_mul one_pos hper hhol hbdd hMpos (M * n)
    rw [mul_one, ite_eq_left (dvd_mul_right M n), Nat.mul_div_cancel_left n hMpos] at h
    rw [← hg]
    exact h
  obtain ⟨a, ha⟩ :=
    ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_coeff M f hp γ
  set r : ℕ → ℚ := fun n => (M : ℚ) ^ a * ((D : ℚ)⁻¹ * ((PowerSeries.coeff n p₁' : ℤ) : ℚ)) with hrdef
  have hrC : ∀ n : ℕ, algebraMap ℚ ℂ (r n) =
      (M : ℂ) ^ a * (qExpansion 1 (⇑g : ℍ → ℂ)).coeff n := by
    intro n
    rw [hqg n, hrdef]
    simp only [eq_ratCast]
    push_cast
    ring
  have hrint : ∀ n : ℕ, IsIntegral ℤ (r n) := by
    intro n
    have h := ha (M * n)
    rw [hPC n, ← hrC n] at h
    exact (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ) (R := ℤ)).mp h
  have hrZ : ∀ n : ℕ, ∃ m : ℤ, (m : ℚ) = r n := by
    intro n
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hrint n)
    exact ⟨y, by simpa using hy⟩
  choose m hm using hrZ
  refine ⟨a, ((M : ℂ) ^ a) • g, PowerSeries.mk m, ?_, ?_⟩
  · unfold ModularCurve.IsIntegralQExp
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1per]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_smul, smul_eq_mul, eq_intCast, ← hrC n,
      ← hm n, eq_ratCast, Rat.cast_intCast]
  · rw [FunLike.coe_smul, hg]

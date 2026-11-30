/-
  `q`-expansion integrality at `Γ₁`: coefficients lie in the span of the integral forms.

    The `Γ₁`-level basis form of the integrality statement: every coefficient of the `q`-expansion of a
    modular form of level `Γ₁(N)` lies in the `ℚ`-span of the coefficients of the integral basis, and
    hence in the `q`-expansion of the forms with rational coefficients.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_exists_sum_smul_eq_of_qExpansion_coeff_mem.lean` and `P2M/Sol/S_ModularCurve_exists_sum_smul_eq_of_qExpansion_coeff_mem.lean`.
  `Theorems/Thm_ModularCurve_exists_sum_smul_eq_of_isIntegralQExp_gamma1.lean` and `P2M/Sol/S_ModularCurve_exists_sum_smul_eq_of_isIntegralQExp_gamma1.lean`.

  ## Port deltas

  Both rows are transcribed in full; their only non-mathlib input is
  `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` (the gate row of order B, in
  `ModularFormIntegralBasis`), which is itself blocked on two absent `ModularForm` premises — see
  `lean/tmp/af128/B-REPORT.md`. **BLOCKED (SET-AF128 order B)**: the build of this module is silent but
  its rows inherit that `sorryAx`.

  * The pin's `S_` file for the first row declares its own `Γ1`/`one_mem_strictPeriods`; transcribed
    verbatim (the pin's `Γ1` is the same coercion `Γ₁ℝ`).
  * `v4.34.0` drift, proof-side only: `FunLike.coe_smul` / `FunLike.coe_add` / `FunLike.coe_zero`
    for the pin's `ModularForm.IsGLPos.coe_smul` / `ModularForm.coe_add` / `ModularForm.coe_zero`
    (deprecated aliases). The pin's second row is declared **before** the first here, because it is
    the first one's premise and both now live in one module.

  spec-pin: Theorems/Thm_ModularCurve_exists_sum_smul_eq_of_qExpansion_coeff_mem.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_sum_smul_eq_of_qExpansion_coeff_mem.lean
  spec-pin: Theorems/Thm_ModularCurve_exists_sum_smul_eq_of_isIntegralQExp_gamma1.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_sum_smul_eq_of_isIntegralQExp_gamma1.lean
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
import FLTForHuman.NumberTheory.AdelicLevel.Level
import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
import FLTForHuman.NumberTheory.AdelicBox
import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
import FLTForHuman.ModularForms.WeightOne.ModularFormIntegralBasis
import FLTForHuman.RingTheory.PowerSeries.CoeffMem
import FLTForHuman.ModularForms.WeightOne.Gamma1IntegralBasis
import FLTForHuman.ModularForms.WeightOne.Gamma0Integral
import FLTForHuman.ModularForms.WeightOne.Gamma1Basis

set_option autoImplicit false

open MeasureTheory
open scoped NNReal ENNReal ModularForm MatrixGroups

noncomputable section

namespace QExpansionIntegralityGamma1

namespace SPLIT

open UpperHalfPlane

abbrev Γ1 (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

theorem one_mem_strictPeriods {N : ℕ} : (1 : ℝ) ∈ (Γ1 N).strictPeriods := by simp [Γ1]

variable {N : ℕ} {k : ℤ}

theorem qExpansion_coe_smul (c : ℂ) (G : ModularForm (Γ1 N) k) :
    qExpansion 1 (⇑(c • G) : ℍ → ℂ) = c • qExpansion 1 (⇑G : ℍ → ℂ) := by
  rw [FunLike.coe_smul]; exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods c G

theorem qExpansion_coe_sum {n : ℕ} (c : Fin n → ℂ) (G : Fin n → ModularForm (Γ1 N) k) :
    qExpansion 1 (⇑(∑ i, c i • G i) : ℍ → ℂ) = ∑ i, c i • qExpansion 1 (⇑(G i) : ℍ → ℂ) := by
  classical
  have key : ∀ s : Finset (Fin n), qExpansion 1 (⇑(∑ i ∈ s, c i • G i) : ℍ → ℂ) = ∑ i ∈ s, c i • qExpansion 1 (⇑(G i) : ℍ → ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, FunLike.coe_zero, qExpansion_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
        ModularForm.qExpansion_add one_pos one_mem_strictPeriods (c a • G a) (∑ i ∈ s, c i • G i), ih, qExpansion_coe_smul]
  exact key Finset.univ

theorem coe_sum {n : ℕ} (c : Fin n → ℂ) (G : Fin n → ModularForm (Γ1 N) k) :
    (⇑(∑ i, c i • G i) : ℍ → ℂ) = ∑ i, c i • (⇑(G i) : ℍ → ℂ) := by
  rw [show (⇑(∑ i, c i • G i) : ℍ → ℂ) = FunLike.coeAddMonoidHom (ModularForm _ k) ℍ ℂ (∑ i, c i • G i) from rfl, map_sum]
  rfl

end SPLIT

end QExpansionIntegralityGamma1

open QExpansionIntegralityGamma1.SPLIT UpperHalfPlane in
theorem ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1
    (N : ℕ) [NeZero N] {k : ℤ}
    (F : ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) :
    ∃ (n : ℕ) (c : Fin n → ℂ)
      (G : Fin n → ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k)
      (r : Fin n → PowerSeries ℤ),
      (∀ i, ModularCurve.IsIntegralQExp (G i) (r i)) ∧
      (⇑F : UpperHalfPlane → ℂ) = ∑ i, c i • (⇑(G i) : UpperHalfPlane → ℂ) := by
  classical
  obtain ⟨n, b, hb⟩ := ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast N k
  have hrat : ∀ (i : Fin n) (m : ℕ), ∃ r : ℚ, (UpperHalfPlane.qExpansion 1 (⇑(b i) : UpperHalfPlane → ℂ)).coeff m = (r : ℂ) := by
    intro i m
    obtain ⟨r, hr⟩ := hb i m
    exact ⟨r, hr.symm⟩
  choose D r hD hint using fun i => ModularCurve.exists_isIntegralQExp_smul_of_ratCast_qExpansion N (b i) (hrat i)
  refine ⟨n, fun i => b.repr F i / (D i : ℂ), fun i => ((D i : ℂ)) • b i, r, fun i => ?_, ?_⟩
  · rw [FunLike.coe_smul]; exact hint i
  · have hsum := b.sum_repr F
    have hcoe : (⇑F : UpperHalfPlane → ℂ) = ∑ i, b.repr F i • (⇑(b i) : UpperHalfPlane → ℂ) := by
      conv_lhs => rw [← hsum]
      rw [show (⇑(∑ i, b.repr F i • b i) : UpperHalfPlane → ℂ) = FunLike.coeAddMonoidHom (ModularForm _ k) UpperHalfPlane ℂ (∑ i, b.repr F i • b i) from rfl, map_sum]
      rfl
    rw [hcoe]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FunLike.coe_smul, smul_smul, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr (hD i))]

open QExpansionIntegralityGamma1.SPLIT UpperHalfPlane in
theorem ModularCurve.exists_sum_smul_eq_of_qExpansion_coeff_mem
    (N : ℕ) [NeZero N] {k : ℤ} (K₀ : IntermediateField ℚ ℂ)
    (F : ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hF : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 (⇑F : UpperHalfPlane → ℂ)).coeff n ∈ K₀) :
    ∃ (n : ℕ) (c : Fin n → ℂ)
      (G : Fin n → ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k)
      (r : Fin n → PowerSeries ℤ),
      (∀ i, c i ∈ K₀) ∧ (∀ i, ModularCurve.IsIntegralQExp (G i) (r i)) ∧
      (⇑F : UpperHalfPlane → ℂ) = ∑ i, c i • (⇑(G i) : UpperHalfPlane → ℂ) := by
  classical
  obtain ⟨n, c, G, r, hG, hsum⟩ := ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1 N F
  let g : Fin n → PowerSeries ℂ := fun i => (r i).map (Int.castRingHom ℂ)
  have hgq : ∀ i, g i = qExpansion 1 (⇑(G i) : UpperHalfPlane → ℂ) := fun i => hG i
  have hg : ∀ (i : Fin n) (m : ℕ), (g i).coeff m ∈ K₀.toSubfield := by
    intro i m
    simp only [g, PowerSeries.coeff_map, eq_intCast]
    exact intCast_mem _ _

  have hF' : F = ∑ i, c i • G i := DFunLike.coe_injective (by
    show (⇑F : UpperHalfPlane → ℂ) = ⇑(∑ i, c i • G i); rw [hsum, coe_sum])
  have hqF : qExpansion 1 (⇑F : UpperHalfPlane → ℂ) = ∑ i, c i • g i := by
    rw [hF', qExpansion_coe_sum]; simp only [hgq]
  have hcoef : ∀ m : ℕ, (∑ i, c i • g i).coeff m ∈ K₀.toSubfield := fun m => by rw [← hqF]; exact hF m
  obtain ⟨c', hc', heq⟩ := PowerSeries.exists_sum_smul_eq_of_forall_coeff_mem K₀.toSubfield g hg c hcoef
  refine ⟨n, c', G, r, fun i => hc' i, hG, ?_⟩

  have hq : qExpansion 1 (⇑(∑ i, c' i • G i) : UpperHalfPlane → ℂ) = qExpansion 1 (⇑F : UpperHalfPlane → ℂ) := by
    rw [qExpansion_coe_sum, hqF, ← heq]; simp only [hgq]
  have hform : (∑ i, c' i • G i) = F := by
    have h0 : qExpansion 1 (⇑((∑ i, c' i • G i) - F) : UpperHalfPlane → ℂ) = 0 := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods (∑ i, c' i • G i) F, hq, sub_self]
    exact sub_eq_zero.mp ((ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods _).mp h0)
  rw [← hform, coe_sum]

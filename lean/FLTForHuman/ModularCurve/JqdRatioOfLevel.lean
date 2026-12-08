/-
  # The `j`-ratio at level `d` as a ratio of level-`N` forms

  For `d ∣ N` the `d`-th `q`-rescaling of `j` is the quotient of two level-`N` modular forms of
  weight `12`: this is `exists_gamma0_qExpansion_div_eq_jqNModC` at level `N`, restricted along
  `Γ₀(N) ≤ Γ₀(d)` and multiplied through by the denominator.  The three bookkeeping rows are
  that the coefficient embedding commutes with `qExpand` (`coeffEmb_qExpand_eq`), that it sends
  `jq` to `jqModC ℂ` (`coeffEmb_jq_eq`), and hence that it sends `qExpand ℚ d jq` to
  `jqNModC ℂ d` (`coeffEmb_qExpand_jq_eq`).

  The statement is the pin's
  `ModularCurve.exists_modularForm_mul_qExpansion_eq_coeffEmb_qExpand_jq`.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_modularForm_mul_qExpansion_eq_coeffEmb_qExpand_jq.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_modularForm_mul_qExpansion_eq_coeffEmb_qExpand_jq.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_modularForm_mul_qExpansion_eq_coeffEmb_qExpand_jq.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_modularForm_mul_qExpansion_eq_coeffEmb_qExpand_jq.lean
-/
import FLTForHuman.ModularCurve.X1.IntegralityJqNModC
import FLTForHuman.ModularCurve.X1.GenusBound

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups

namespace ModularCurve
namespace JqdRatioOfLevel

open ModularCurve

/-- The coefficient embedding commutes with the `d`-th `q`-rescaling. -/
theorem coeffEmb_qExpand_eq (d : ℕ) [NeZero d] (x : LaurentSeries ℚ) :
    coeffEmb ℂ (qExpand ℚ d x) = qExpand ℂ d (coeffEmb ℂ x) := by
  ext k
  by_cases hk : (d : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [coeffEmb_coeff, qExpand_coeff_mul, qExpand_coeff_mul, coeffEmb_coeff]
  · rw [coeffEmb_coeff, qExpand_coeff_of_not_dvd (hk := hk), qExpand_coeff_of_not_dvd (hk := hk),
      map_zero]

/-- The coefficient embedding sends `jq` to `jqModC ℂ`. -/
theorem coeffEmb_jq_eq : coeffEmb ℂ jq = jqModC ℂ := by
  rw [← jqModC_rat]
  exact map_jqModC (algebraMap ℚ ℂ)

/-- The coefficient embedding sends `qExpand ℚ d jq` to `jqNModC ℂ d`. -/
theorem coeffEmb_qExpand_jq_eq (d : ℕ) [NeZero d] :
    coeffEmb ℂ (qExpand ℚ d jq) = jqNModC ℂ d := by
  rw [coeffEmb_qExpand_eq, coeffEmb_jq_eq]
  rfl

/-- `Γ₀(N) ≤ Γ₀(d)` for `d ∣ N`. -/
theorem Gamma0_le_of_dvd {d N : ℕ} (hd : d ∣ N) :
    CongruenceSubgroup.Gamma0 N ≤ CongruenceSubgroup.Gamma0 d := by
  intro A hA
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hA ⊢
  exact (Int.natCast_dvd_natCast.mpr hd).trans hA

/-- `Γ₀(N) ≤ Γ₀(d)` after coercion to `GL(2, ℝ)`. -/
theorem Gamma0GL_le_of_dvd {d N : ℕ} (hd : d ∣ N) :
    ((CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ((CongruenceSubgroup.Gamma0 d : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
  Subgroup.map_mono (Gamma0_le_of_dvd hd)

/-- A modular form at a smaller level, as a modular form at a larger one. -/
def restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hle : Γ' ≤ Γ) {k : ℤ} (f : ModularForm Γ k) :
    ModularForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := SlashInvariantForm.slash_action_eqn f γ (hle hγ)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono hle)

/-- Restriction does not change the underlying function. -/
theorem coe_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hle : Γ' ≤ Γ) {k : ℤ}
    (f : ModularForm Γ k) : ((restrict hle f : ModularForm Γ' k) : ℍ → ℂ) = f := rfl

/-- Restriction preserves non-vanishing. -/
theorem restrict_ne_zero {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hle : Γ' ≤ Γ) {k : ℤ}
    {f : ModularForm Γ k} (hf : f ≠ 0) : restrict hle f ≠ 0 := by
  intro h
  apply hf
  apply DFunLike.ext
  intro z
  have hz := congrArg (fun g : ModularForm Γ' k => (g : ℍ → ℂ) z) h
  rw [coe_restrict] at hz
  simpa using hz

/-- `1` is a strict period of `Γ₀(d)`. -/
theorem one_mem_strictPeriods (d : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 d : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

/-- The `q`-expansion of a nonvanishing level-`d` form is nonzero as a Laurent series. -/
theorem qExpansion_coe_ne_zero {d : ℕ} {k : ℤ} (f : ModularForm (CongruenceSubgroup.Gamma0 d) k)
    (hf : f ≠ 0) : ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) ≠ 0 := by
  intro h
  apply hf
  rw [← ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods d)]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  simpa using h

end JqdRatioOfLevel

open UpperHalfPlane in
open JqdRatioOfLevel in
/-- **The `d`-th rescaling of `j` is a ratio of level-`N` forms** for `d ∣ N`. -/
theorem exists_modularForm_mul_qExpansion_eq_coeffEmb_qExpand_jq (N d : ℕ)
    [NeZero N] [NeZero d] (hd : d ∣ N) :
    ∃ (k : ℤ) (g h : ModularForm (CongruenceSubgroup.Gamma0 N) k), h ≠ 0 ∧
      ModularCurve.coeffEmb ℂ (ModularCurve.qExpand ℚ d ModularCurve.jq) *
          ((qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
        ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
  obtain ⟨G, H, hH, hdiv⟩ := ModularCurve.exists_gamma0_qExpansion_div_eq_jqNModC d
  have hle := Gamma0GL_le_of_dvd hd
  refine ⟨12, restrict hle G, restrict hle H, restrict_ne_zero hle hH, ?_⟩
  rw [coe_restrict, coe_restrict, JqdRatioOfLevel.coeffEmb_qExpand_jq_eq, ← hdiv]
  exact div_mul_cancel₀ _ (qExpansion_coe_ne_zero H hH)

end ModularCurve

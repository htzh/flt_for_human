/-
  The Haar character of the completed field: the tail of the pin's
  `LocalHaarModulus.MainTheorem` block.

  `distribHaarChar_eq_one_of_mem_range` evaluates the distributive Haar character
  on the units of the completed integers, `distribHaarChar_mk0_irreducible` on a
  uniformizer, `distribHaarChar_adicCompletion` on all of `(v.adicCompletion F)ˣ`
  (`|N v| ^ (-ord x)`), and `measure_smul_integers` restates the last as the
  scaling of the Haar measure of the completed integers.

  Transcribed from the pin's `M4aLocalCFT.LocalHaarModulus` block, declared lines
  1415–1517 of file A, pinned `aa2d8b3`:
  `https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_NumberField_TateGlobal_zetaIntegral_mul_eulerFactors_eq.lean`

  The four declarations close the pin's `noncomputable section` that
  `Coordinates.lean` left at the dispatch boundary; the module continues the same
  sub-namespace dispatch 1 opened.  Chapter-prefix rename (work order §3.1)
  `M4aLocalCFT.LocalHaarModulus` → `NumberField.TateGlobal.LocalHaarModulus`, i.e.
  `M4aLocalCFT.LocalHaarModulus.distribHaarChar_adicCompletion` ≡
  `NumberField.TateGlobal.LocalHaarModulus.distribHaarChar_adicCompletion`, and
  likewise for the other three.  The pin's later text refers to them through the
  sub-namespace (`LocalHaarModulus.distribHaarChar_adicCompletion` at A
  1929/2077/3499/4865, `M4aLocalCFT.LocalHaarModulus.measure_smul_integers` at A
  3499).  The proofs qualify dispatch 1's
  `LocalHaarModulus.measure_integers_eq_card_mul` and
  `LocalHaarModulus.card_residueField_eq_absNorm`, both of which resolve from
  inside the sub-namespace.

  Build notes: the pin's `p2m_*` scaffolding is dropped; chapter-prefix rename as
  in work order §3.1.  No file-wide option beyond `set_option autoImplicit false`.
-/
module

public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Coordinates

@[expose] public section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing NumberField
open NumberField.AdelicLevel MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Pointwise NumberField.TateGlobal

section Fold_LocalHaarModulus_MainTheorem

noncomputable section

namespace NumberField

namespace TateGlobal

namespace LocalHaarModulus

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

section MainTheorem

variable {F v}

set_option linter.style.haveILetI false in
-- pin: distribHaarChar_eq_one_of_mem_range (S_NumberField_TateGlobal_zetaIntegral_mul_eulerFactors_eq.lean:1415)
-- The `letI`/`haveI` supply the `MeasurableSpace`/`BorelSpace` instances
-- that `distribHaarChar_eq_of_measure_smul_eq_mul` and `distribHaarChar` need.
theorem distribHaarChar_eq_one_of_mem_range (x : (v.adicCompletion F)ˣ)
    (hx : x ∈ (Units.map ((v.adicCompletionIntegers F).subtype.toMonoidHom)).range) :
    distribHaarChar (v.adicCompletion F) x = 1 := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  haveI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  obtain ⟨u, rfl⟩ := hx
  set S := (v.adicCompletionIntegers F : Set (v.adicCompletion F)) with hS
  have hK : IsCompact S := NumberField.isCompactAdicCompletionIntegers F v
  have hO : IsOpen S := NumberField.isOpenAdicCompletionIntegers F v
  obtain ⟨μ⟩ : Nonempty {μ : Measure (v.adicCompletion F) // μ.IsAddHaarMeasure ∧ μ.Regular} :=
    ⟨⟨(MeasureTheory.Measure.addHaarMeasure
        ⟨⟨S, hK⟩, by
          rw [interior_eq_iff_isOpen.mpr hO]
          exact ⟨0, Subring.zero_mem _⟩⟩),
      inferInstance, inferInstance⟩⟩
  obtain ⟨μ, hHaar, hReg⟩ := μ
  haveI := hHaar; haveI := hReg
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := S)
    (hO.measure_ne_zero μ ⟨0, Subring.zero_mem _⟩) (hK.measure_lt_top.ne) ?_
  have hset : ((Units.map ((v.adicCompletionIntegers F).subtype.toMonoidHom)) u : _) • S = S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mul_mem ((u : v.adicCompletionIntegers F).2) hz
    · intro hy
      set w : v.adicCompletionIntegers F := ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) :
        v.adicCompletionIntegers F) with hw
      refine ⟨(w : v.adicCompletion F) * y, mul_mem w.2 hy, ?_⟩
      have hcancel : ((u : v.adicCompletionIntegers F) : v.adicCompletion F)
          * (w : v.adicCompletion F) = 1 := by
        have : ((u : v.adicCompletionIntegers F) * w : v.adicCompletionIntegers F)
            = (1 : v.adicCompletionIntegers F) := by
          rw [hw]
          exact_mod_cast u.mul_inv
        calc ((u : v.adicCompletionIntegers F) : v.adicCompletion F) * (w : v.adicCompletion F)
            = (((u : v.adicCompletionIntegers F) * w : v.adicCompletionIntegers F) :
                v.adicCompletion F) := by rw [Subring.coe_mul]
          _ = 1 := by rw [this]; rfl
      show ((u : v.adicCompletionIntegers F) : v.adicCompletion F)
          * ((w : v.adicCompletion F) * y) = y
      rw [← mul_assoc, hcancel, one_mul]
  rw [hset, ENNReal.coe_one, one_mul]

set_option linter.style.haveILetI false in
-- pin: distribHaarChar_mk0_irreducible (S_NumberField_TateGlobal_zetaIntegral_mul_eulerFactors_eq.lean:1458)
-- The `letI`/`haveI` supply the `MeasurableSpace`/`BorelSpace` instances
-- that `distribHaarChar_eq_of_measure_smul_eq_mul` and `distribHaarChar` need.
theorem distribHaarChar_mk0_irreducible {ϖ : v.adicCompletionIntegers F} (hϖ : Irreducible ϖ)
    (h0 : ((ϖ : v.adicCompletionIntegers F) : v.adicCompletion F) ≠ 0) :
    distribHaarChar (v.adicCompletion F) (Units.mk0 _ h0)
      = ((Nat.card (ResidueField (v.adicCompletionIntegers F)) : ℝ≥0))⁻¹ := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  haveI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  set S := (v.adicCompletionIntegers F : Set (v.adicCompletion F)) with hS
  have hK : IsCompact S := NumberField.isCompactAdicCompletionIntegers F v
  have hO : IsOpen S := NumberField.isOpenAdicCompletionIntegers F v
  set μ : Measure (v.adicCompletion F) := MeasureTheory.Measure.addHaarMeasure
    ⟨⟨S, hK⟩, by
      rw [interior_eq_iff_isOpen.mpr hO]
      exact ⟨0, Subring.zero_mem _⟩⟩ with hμ
  have hq0 : (Nat.card (ResidueField (v.adicCompletionIntegers F)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp Nat.card_pos
  have hS0 : μ S ≠ 0 := hO.measure_ne_zero μ ⟨0, Subring.zero_mem _⟩
  have hSfin : μ S ≠ ⊤ := hK.measure_lt_top.ne
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := S) hS0 hSfin ?_
  have hcount := LocalHaarModulus.measure_integers_eq_card_mul μ hϖ
  show μ (((ϖ : v.adicCompletionIntegers F) : v.adicCompletion F) • S)
      = ((Nat.card (ResidueField (v.adicCompletionIntegers F)) : ℝ≥0))⁻¹ * μ S
  rw [ENNReal.coe_inv (by exact_mod_cast Nat.pos_iff_ne_zero.mp Nat.card_pos), ENNReal.coe_natCast]
  rw [hcount]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top _), one_mul]

-- pin: distribHaarChar_adicCompletion (S_NumberField_TateGlobal_zetaIntegral_mul_eulerFactors_eq.lean:1483)
theorem distribHaarChar_adicCompletion (x : (v.adicCompletion F)ˣ) :
    distribHaarChar (v.adicCompletion F) x
      = ((Ideal.absNorm v.asIdeal : ℝ≥0))
          ^ (-(IsDiscreteValuationRing.ord (v.adicCompletionIntegers F) (Additive.ofMul x))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  have h0 : ((ϖ : v.adicCompletionIntegers F) : v.adicCompletion F) ≠ 0 := by
    simpa using (Subtype.coe_injective.ne_iff.mpr hϖ.ne_zero)
  set w : (v.adicCompletion F)ˣ := Units.mk0 _ h0 with hw
  set k : ℤ := IsDiscreteValuationRing.ord (v.adicCompletionIntegers F) (Additive.ofMul x) with hk
  set y : (v.adicCompletion F)ˣ := x * w ^ (-k) with hy
  have hordw : IsDiscreteValuationRing.ord (v.adicCompletionIntegers F) (Additive.ofMul w) = 1 :=
    IsDiscreteValuationRing.ord_ofMul_mk0_of_irreducible (v.adicCompletionIntegers F) hϖ h0
  have hordy : IsDiscreteValuationRing.ord (v.adicCompletionIntegers F) (Additive.ofMul y) = 0 := by
    have hmul : Additive.ofMul y = Additive.ofMul x + (-k) • Additive.ofMul w := rfl
    rw [hmul, map_add, map_zsmul, hordw, smul_eq_mul, mul_one, ← hk, add_neg_cancel]
  have hyunit : distribHaarChar (v.adicCompletion F) y = 1 :=
    distribHaarChar_eq_one_of_mem_range y
      ((IsDiscreteValuationRing.ord_eq_zero_iff (v.adicCompletionIntegers F) y).mp hordy)
  have hxy : x = y * w ^ k := by
    rw [hy, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hqw : distribHaarChar (v.adicCompletion F) w
      = ((Nat.card (ResidueField (v.adicCompletionIntegers F)) : ℝ≥0))⁻¹ :=
    distribHaarChar_mk0_irreducible hϖ h0
  rw [hxy, map_mul, map_zpow, hyunit, one_mul, hqw, inv_zpow, ← zpow_neg,
    LocalHaarModulus.card_residueField_eq_absNorm]

set_option linter.overlappingInstances false in
-- pin: measure_smul_integers (S_NumberField_TateGlobal_zetaIntegral_mul_eulerFactors_eq.lean:1509)
-- The pin's statement keeps both `[μ.IsAddHaarMeasure]` and `[μ.Regular]`;
-- the linter's suggestion to drop one would change the statement.
theorem measure_smul_integers [MeasurableSpace (v.adicCompletion F)]
    [BorelSpace (v.adicCompletion F)] (μ : Measure (v.adicCompletion F))
    [μ.IsAddHaarMeasure] [μ.Regular] (x : (v.adicCompletion F)ˣ) :
    μ ((x : v.adicCompletion F) • (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      = (((Ideal.absNorm v.asIdeal : ℝ≥0))
          ^ (-(IsDiscreteValuationRing.ord (v.adicCompletionIntegers F) (Additive.ofMul x))) : ℝ≥0)
        * μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  rw [← distribHaarChar_adicCompletion, distribHaarChar_mul]
  rfl


end MainTheorem

end LocalHaarModulus

end TateGlobal

end NumberField

end

end Fold_LocalHaarModulus_MainTheorem

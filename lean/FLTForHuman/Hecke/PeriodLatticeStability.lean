/-
Layer 3 — matching the algebraic Hecke correspondence with the classical
`q`-expansion operator `CuspForm.heckeTLinH`, and period-lattice stability.

* `diffEquiv_hecke_comm`: the concrete period-normalized dictionary
  `periodNormalizedEquiv` intertwines `CuspForm.heckeTLinH 2 hℓ hℓM` with the
  algebraic correspondence `heckeCorrespondenceFirstKind`.  The proof compares
  `q`-expansions using `diffQExp_periodNormalizedEquiv`, the `q`-expansion law
  `qCoeff_heckeTLinH`, the diamond dictionary `diffEquiv_diamond`, and the
  algebraic correspondence formula from `Hecke/QExpCorrespondence.lean`, then
  applies `diffQExp_injective`.
* `hecke_dualMap_mem_lattice`: period-lattice stability of the classical Hecke
  operator, from `diffEquiv_hecke_comm`, `periodLattice_eq`, and
  `heckeCorrespondenceFirstKind_periodLattice_stable`.

There is no bridge parameter `B` and no `HasBridge` instance.
-/
module

public import FLTForHuman.Hecke.AlgHeckeCorrespondence
public import FLTForHuman.Modular.Forms.CuspFormHecke
public import FLTForHuman.Hecke.QExpCorrespondence
public import FLTForHuman.Modular.Interface.PeriodDictionary
public import FLTForHuman.Modular.Interface.CuspOrder
public import FLTForHuman.Modular.Interface.DiamondDictionary
public import FLTForHuman.Modular.Interface.HeckeWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve

namespace Hecke

/-- The period-normalization scalar `(2πi)⁻¹`. -/
private def periodNorm : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- Coefficients of `diffQExp` of a `periodNormalizedEquiv` image are the
normalized `q`-expansion coefficients of the cusp form. -/
private lemma coeff_diffQExp_periodNormalizedEquiv
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ])).coeff n =
      periodNorm *
        (if 0 ≤ n then
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n.toNat else 0) := by
  simpa [periodNorm] using
    (ModularCurve.coeff_diffQExp_periodNormalizedEquiv M H f n)

/-- Coefficients of `diffQExp` after the diamond automorphism pull-back are the
normalized `q`-expansion coefficients of `CuspForm.diamondLinH 2 d f`. -/
private lemma coeff_diffQExp_pullbackAlong_diamondAut
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (f : SH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
        (periodNormalizedEquiv M H f : Ω[XH M H⁄ℂ]))).coeff n =
      periodNorm *
        (if 0 ≤ n then
          ModularFormClass.qCoeff
            (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) n.toNat else 0) := by
  rw [← diffEquiv_diamond M H d f]
  exact coeff_diffQExp_periodNormalizedEquiv M H
    (CuspForm.diamondLinH 2 d f) n

/-- **Matching the algebraic correspondence with the classical Hecke operator.** -/
theorem diffEquiv_hecke_comm
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ f : SH M H,
      periodNormalizedEquiv M H (CuspForm.heckeTLinH 2 hℓ hℓM f) =
        heckeCorrespondenceFirstKind M H ℓ (periodNormalizedEquiv M H f) := by
  classical
  intro f
  apply diffQExp_injective M H
  ext n
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  have hcorr_coe :
      ((heckeCorrespondenceFirstKind M H ℓ (periodNormalizedEquiv M H f) :
          FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
        Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
          ((periodNormalizedEquiv M H f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) := rfl
  have hcorr :
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          ((heckeCorrespondenceFirstKind M H ℓ (periodNormalizedEquiv M H f) :
              FirstKind (XH M H)) : Ω[XH M H⁄ℂ])).coeff n =
        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            ((periodNormalizedEquiv M H f : FirstKind (XH M H)) :
              Ω[XH M H⁄ℂ])).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if (ℓ : ℤ) ∣ n then
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                  ((periodNormalizedEquiv M H f : FirstKind (XH M H)) :
                    Ω[XH M H⁄ℂ]))).coeff (n / ℓ)
            else 0) := by
    rw [hcorr_coe]
    exact diffQExp_correspondence_coeff M H hℓ hℓM
      ((periodNormalizedEquiv M H f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) n
  have hleft := coeff_diffQExp_periodNormalizedEquiv M H
    (CuspForm.heckeTLinH 2 hℓ hℓM f) n
  have hterm1 := coeff_diffQExp_periodNormalizedEquiv M H f (n * ℓ)
  have hterm2 := coeff_diffQExp_pullbackAlong_diamondAut M H d f (n / ℓ)
  rw [hleft, hcorr, hterm1, hterm2]
  by_cases hn : 0 ≤ n
  · have hℓposZ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
    have hprod_nonneg : 0 ≤ n * (ℓ : ℤ) := mul_nonneg hn hℓposZ.le
    have hnat : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
    have htoNat_mul : (n * (ℓ : ℤ)).toNat = n.toNat * ℓ := by
      conv_lhs => rw [hnat]
      rfl
    rw [ite_eq_left hn, ite_eq_left hprod_nonneg]
    by_cases hdiv : (ℓ : ℤ) ∣ n
    · have hdiv_nat : ℓ ∣ n.toNat := by
        have hdiv' : (ℓ : ℤ) ∣ ((n.toNat : ℕ) : ℤ) := by
          rw [← hnat]
          exact hdiv
        exact Int.natCast_dvd_natCast.mp hdiv'
      have hquot_nonneg : 0 ≤ n / (ℓ : ℤ) := by
        obtain ⟨k, hk⟩ := hdiv
        rw [Int.ediv_eq_of_eq_mul_right (by exact_mod_cast (NeZero.ne ℓ)) hk]
        have hk_nonneg : 0 ≤ k := by
          have hprod_nonneg : 0 ≤ (ℓ : ℤ) * k := by rw [← hk]; exact hn
          exact nonneg_of_mul_nonneg_right hprod_nonneg hℓposZ
        exact hk_nonneg
      have hquot_cast : n / (ℓ : ℤ) = ((n.toNat / ℓ : ℕ) : ℤ) := by
        conv_lhs => rw [hnat]
        exact (Int.natCast_div n.toNat ℓ).symm
      rw [ite_eq_left hdiv, ite_eq_left hquot_nonneg, htoNat_mul, hquot_cast,
        Int.toNat_natCast]
      have hq := qCoeff_heckeTLinH M H hℓ hℓM f n.toNat
      rw [ite_eq_left hdiv_nat] at hq
      rw [hq]
      ring
    · have hdiv_nat : ¬ ℓ ∣ n.toNat := by
        intro h
        apply hdiv
        rw [hnat]
        exact Int.natCast_dvd_natCast.mpr h
      rw [ite_eq_right hdiv]
      have hq := qCoeff_heckeTLinH M H hℓ hℓM f n.toNat
      rw [ite_eq_right hdiv_nat] at hq
      rw [htoNat_mul, hq]
      ring
  · have hneg : n < 0 := lt_of_not_ge hn
    have hℓposZ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
    have hprod_neg : n * (ℓ : ℤ) < 0 := by nlinarith
    have hquot_neg : n / (ℓ : ℤ) < 0 := by
      change n.ediv (ℓ : ℤ) < 0
      rw [Int.ediv_of_neg_of_pos hneg hℓposZ]
      have hnonneg : 0 ≤ (-n - 1) / (ℓ : ℤ) :=
        Int.ediv_nonneg (by omega) hℓposZ.le
      omega
    have hnot : ¬ 0 ≤ n / (ℓ : ℤ) := not_le.mpr hquot_neg
    rw [ite_eq_right hn, ite_eq_right (not_le.mpr hprod_neg)]
    by_cases hdiv : (ℓ : ℤ) ∣ n
    · rw [ite_eq_left hdiv, ite_eq_right hnot]
      simp
    · rw [ite_eq_right hdiv]
      simp

/-- Conjugating a linear endomorphism by a linear equivalence conjugates its dual. -/
private theorem dualMap_conj_apply
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (T : W →ₗ[ℂ] W) (u : Module.Dual ℂ W) :
    (e.symm.toLinearMap.comp (T.comp e.toLinearMap)).dualMap (e.dualMap u) =
      e.dualMap (T.dualMap u) := by
  apply LinearMap.ext
  intro v
  simp [LinearMap.dualMap_apply, LinearEquiv.dualMap_apply]

/-- **Period-lattice stability of the classical diamond operator
`CuspForm.diamondLinH 2 d`.** -/
theorem diamondOp_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∀ (d : (ZMod M)ˣ) (w : Module.Dual ℂ (SH M H)),
      w ∈ ΛH M H → (CuspForm.diamondLinH 2 d).dualMap w ∈ ΛH M H := by
  classical
  intro d w hw
  have hcomp :
      CuspForm.diamondLinH 2 d =
        (periodNormalizedEquiv M H).symm.toLinearMap.comp
          ((pullbackAlongFirstKind M H (diamondAutXH M H d)).comp
            (periodNormalizedEquiv M H).toLinearMap) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply (periodNormalizedEquiv M H).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [diffEquiv_diamond M H d f, coe_pullbackAlongFirstKind]
  have hw' : w ∈ Submodule.map
      ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [periodLattice_eq M H]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (CuspForm.diamondLinH 2 d).dualMap w =
      (periodNormalizedEquiv M H).dualMap
        ((pullbackAlongFirstKind M H (diamondAutXH M H d)).dualMap u) := by
    rw [← huw, hcomp]
    exact dualMap_conj_apply (periodNormalizedEquiv M H)
      (pullbackAlongFirstKind M H (diamondAutXH M H d)) u
  rw [hdual]
  have hstab := pullbackAlongFirstKind_periodLattice_stable M H (diamondAutXH M H d) u hu
  have hmem : (periodNormalizedEquiv M H).dualMap
      ((pullbackAlongFirstKind M H (diamondAutXH M H d)).dualMap u) ∈
      Submodule.map ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [periodLattice_eq M H] at hmem

/-- **Period-lattice stability of the classical Hecke operator `CuspForm.heckeTLinH`.** -/
theorem hecke_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ w ∈ ΛH M H,
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap w ∈ ΛH M H := by
  classical
  have hcomp :
      (CuspForm.heckeTLinH 2 hℓ hℓM) =
        (periodNormalizedEquiv M H).symm.toLinearMap.comp
          ((heckeCorrespondenceFirstKind M H ℓ).comp
            (periodNormalizedEquiv M H).toLinearMap) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← diffEquiv_hecke_comm M H hℓ hℓM f]
    exact ((periodNormalizedEquiv M H).symm_apply_apply _).symm
  intro w hw
  have hw' : w ∈ Submodule.map
      ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [periodLattice_eq M H]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap w =
      (periodNormalizedEquiv M H).dualMap
        ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) := by
    rw [← huw, hcomp]
    exact dualMap_conj_apply (periodNormalizedEquiv M H)
      (heckeCorrespondenceFirstKind M H ℓ) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H ℓ u hu
  have hmem : (periodNormalizedEquiv M H).dualMap
      ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) ∈
      Submodule.map ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [periodLattice_eq M H] at hmem

/-- **Matching the algebraic correspondence with the classical `U_q` operator** at
`q ∣ M`. -/
theorem diffEquiv_heckeU_comm
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ f : SH M H,
      periodNormalizedEquiv M H (CuspForm.heckeULinH 2 q f) =
        heckeCorrespondenceFirstKind M H q (periodNormalizedEquiv M H f) := by
  classical
  intro f
  apply diffQExp_injective M H
  ext n
  have hcorr_coe :
      ((heckeCorrespondenceFirstKind M H q (periodNormalizedEquiv M H f) :
          FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
        Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H q)
          (ModularCurve.heckeAlphaHBar ℂ M H q)
          ((periodNormalizedEquiv M H f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) := rfl
  have hcorr :
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          ((heckeCorrespondenceFirstKind M H q (periodNormalizedEquiv M H f) :
              FirstKind (XH M H)) : Ω[XH M H⁄ℂ])).coeff n =
        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            ((periodNormalizedEquiv M H f : FirstKind (XH M H)) :
              Ω[XH M H⁄ℂ])).coeff (n * q) := by
    rw [hcorr_coe]
    exact diffQExp_correspondenceDvd_coeff M H hq hqM
      ((periodNormalizedEquiv M H f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) n
  have hleft := coeff_diffQExp_periodNormalizedEquiv M H
    (CuspForm.heckeULinH 2 q f) n
  have hterm := coeff_diffQExp_periodNormalizedEquiv M H f (n * q)
  rw [hleft, hcorr, hterm]
  by_cases hn : 0 ≤ n
  · have hqposZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
    have hprod_nonneg : 0 ≤ n * (q : ℤ) := mul_nonneg hn hqposZ.le
    have hnat : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
    have htoNat_mul : (n * (q : ℤ)).toNat = n.toNat * q := by
      conv_lhs => rw [hnat]
      rfl
    rw [ite_eq_left hn, ite_eq_left hprod_nonneg, htoNat_mul]
    rw [qCoeff_heckeULinH M H hq hqM f n.toNat]
  · have hqposZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
    have hprod_neg : n * (q : ℤ) < 0 := by nlinarith
    rw [ite_eq_right hn, ite_eq_right (not_le.mpr hprod_neg)]

/-- **Period-lattice stability of the classical `U_q` operator** at `q ∣ M`. -/
theorem heckeULinH_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ w ∈ ΛH M H,
      (CuspForm.heckeULinH 2 q).dualMap w ∈ ΛH M H := by
  classical
  have hcomp :
      (CuspForm.heckeULinH 2 q) =
        (periodNormalizedEquiv M H).symm.toLinearMap.comp
          ((heckeCorrespondenceFirstKind M H q).comp
            (periodNormalizedEquiv M H).toLinearMap) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← diffEquiv_heckeU_comm M H hq hqM f]
    exact ((periodNormalizedEquiv M H).symm_apply_apply _).symm
  intro w hw
  have hw' : w ∈ Submodule.map
      ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [periodLattice_eq M H]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (CuspForm.heckeULinH 2 q).dualMap w =
      (periodNormalizedEquiv M H).dualMap
        ((heckeCorrespondenceFirstKind M H q).dualMap u) := by
    rw [← huw, hcomp]
    exact dualMap_conj_apply (periodNormalizedEquiv M H)
      (heckeCorrespondenceFirstKind M H q) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H q u hu
  have hmem : (periodNormalizedEquiv M H).dualMap
      ((heckeCorrespondenceFirstKind M H q).dualMap u) ∈
      Submodule.map ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [periodLattice_eq M H] at hmem

/-- Milestone M1: the transported Hecke operator on `SH M H`. -/
noncomputable def transportedHeckeOperator (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    SH M H →ₗ[ℂ] SH M H :=
  (periodNormalizedEquiv M H).symm.toLinearMap.comp
    ((heckeCorrespondenceFirstKind M H ℓ).comp
      (periodNormalizedEquiv M H).toLinearMap)

/-- **Period-lattice stability of the transported Hecke operator (M1).** -/
theorem transportedHeckeOperator_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    ∀ w ∈ ΛH M H,
      (transportedHeckeOperator M H ℓ).dualMap w ∈ ΛH M H := by
  intro w hw
  have hw' : w ∈ Submodule.map
      ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [periodLattice_eq M H]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (transportedHeckeOperator M H ℓ).dualMap w =
      (periodNormalizedEquiv M H).dualMap
        ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) := by
    rw [← huw]
    exact dualMap_conj_apply (periodNormalizedEquiv M H)
      (heckeCorrespondenceFirstKind M H ℓ) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H ℓ u hu
  have hmem : (periodNormalizedEquiv M H).dualMap
      ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) ∈
      Submodule.map ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [periodLattice_eq M H] at hmem

end Hecke

/-- **The period lattice of `Γ_H(M)` is stable under the Hecke operators `T_ℓ`
(`ℓ` prime, `ℓ ∤ M`) and `U_q` (`q ∣ M`) and under the diamond operators**, proved
through algebraic correspondences, `q`-expansions, and `periodLattice_eq` only. -/
theorem periodLatticeOf_gammaH_heckeDiamondStable (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈
          periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (∀ (q : ℕ), q.Prime → q ∣ M →
        ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.heckeULinH 2 q).dualMap v ∈
          periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (∀ (d : (ZMod M)ˣ),
        ∀ v ∈ periodLatticeOf (CohCarrier.GammaH M H),
        (CuspForm.diamondLinH 2 d).dualMap v ∈
          periodLatticeOf (CohCarrier.GammaH M H)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ hℓM v hv
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    exact Hecke.hecke_dualMap_mem_lattice M H hℓ hℓM v hv
  · intro q hq hqM v hv
    haveI : NeZero q := ⟨hq.ne_zero⟩
    exact Hecke.heckeULinH_dualMap_mem_lattice M H hq hqM v hv
  · intro d v hv
    exact Hecke.diamondOp_dualMap_mem_lattice M H d v hv

end ModularCurve

end

/-
Layer 3 — matching the algebraic Hecke correspondence with the classical
`q`-expansion operator `CuspForm.heckeTLinH`, and period-lattice stability.

* `diffEquiv_hecke_comm`: the period-normalized differential dictionary
  intertwines `CuspForm.heckeTLinH 2 hℓ hℓM` with the algebraic correspondence
  `heckeCorrespondenceFirstKind`.  The proof compares `q`-expansions using
  `B.diffQExp_diffEquiv`, the `q`-expansion law `qCoeff_heckeTLinH`, the diamond
  dictionary `B.diffEquiv_diamond` / `B.diamondOp_qExpansion`, and the algebraic
  correspondence formula from `Hecke/QExpCorrespondence.lean`, then applies
  `B.diffQExp_injective`.
* `hecke_dualMap_mem_lattice`: period-lattice stability of the classical Hecke
  operator, from `diffEquiv_hecke_comm`, `B.latticeEq`, and
  `heckeCorrespondenceFirstKind_periodLattice_stable`.

The earlier M1 transported operator is kept as an internal check on `B.latticeEq`.
-/
import FLTForHuman.Hecke.AlgHeckeCorrespondence
import FLTForHuman.Hecke.CuspFormHecke
import FLTForHuman.Hecke.QExpCorrespondence
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve

namespace Hecke

/-- The period-normalization scalar `(2πi)⁻¹`. -/
private def periodNorm : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

private lemma periodNorm_ne_zero : periodNorm ≠ 0 := by
  unfold periodNorm
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine inv_ne_zero (mul_ne_zero (mul_ne_zero ?_ hpi) Complex.I_ne_zero)
  norm_num

/-- Coefficients of `diffQExp` of a `diffEquiv` image are the normalized
`q`-expansion coefficients of the cusp form (and vanish in negative degrees). -/
private lemma coeff_diffQExp_diffEquiv
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H) (f : SH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (B.diffEquiv f : Ω[XH M H⁄ℂ])).coeff n =
      periodNorm *
        (if 0 ≤ n then
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n.toNat else 0) := by
  rw [B.diffQExp_diffEquiv f]
  rw [HahnSeries.coeff_smul, smul_eq_mul]
  congr 1
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn]
    have hcast : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
    rw [hcast, HahnSeries.ofPowerSeries_apply_coeff]
    rfl
  · rw [ite_eq_right hn]
    have hneg : n < 0 := lt_of_not_ge hn
    exact ModularCurve.coe_powerSeries_coeff_of_neg
      (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)) hneg

/-- `B.diamondOp` and the legacy `CuspForm.diamondLinH` have the same
`q`-coefficients, since both are slash by the same `Γ₀(M)` lift. -/
private lemma qCoeff_diamondOp_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H) (d : (ZMod M)ˣ) (f : SH M H) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(B.diamondOp d f) : UpperHalfPlane → ℂ) n =
      ModularFormClass.qCoeff
        (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) n := by
  change (UpperHalfPlane.qExpansion 1
      (⇑(B.diamondOp d f) : UpperHalfPlane → ℂ)).coeff n =
    (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ)).coeff n
  rw [B.diamondOp_qExpansion d f,
    CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) d f]

/-- Coefficients of `diffQExp` after the diamond automorphism pull-back are the
normalized `q`-expansion coefficients of `diamondLinH 2 d f`. -/
private lemma coeff_diffQExp_pullbackAlong_diamondAut
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H) (d : (ZMod M)ˣ) (f : SH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (Differential.pullbackAlong (B.diamondAut d).toAlgHom
        (B.diffEquiv f : Ω[XH M H⁄ℂ]))).coeff n =
      periodNorm *
        (if 0 ≤ n then
          ModularFormClass.qCoeff
            (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) n.toNat else 0) := by
  rw [← B.diffEquiv_diamond d f]
  rw [coeff_diffQExp_diffEquiv M H B (B.diamondOp d f) n]
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, qCoeff_diamondOp_eq M H B d f n.toNat]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **Matching the algebraic correspondence with the classical Hecke operator.** -/
theorem diffEquiv_hecke_comm
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (B : ModularCurveBridgeData M H) :
    ∀ f : SH M H,
      B.diffEquiv (CuspForm.heckeTLinH 2 hℓ hℓM f) =
        heckeCorrespondenceFirstKind M H ℓ (B.diffEquiv f) := by
  classical
  intro f
  apply B.diffQExp_injective
  ext n
  obtain ⟨h0, hαint, hβint, hP, hfin, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H ℓ
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  have hαcoe : ∀ x : XH M H,
      (ModularCurve.heckeAlphaHBar ℂ M H ℓ x : LaurentSeries ℂ) =
        (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x
  have hβcoe : ∀ x : XH M H,
      (ModularCurve.heckeBetaHBar ℂ M H ℓ x : LaurentSeries ℂ) =
        qExpand ℂ ℓ (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x
  have hcorr_coe :
      ((heckeCorrespondenceFirstKind M H ℓ (B.diffEquiv f) :
          FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
        Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
          ((B.diffEquiv f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) := rfl
  have hcorr :
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          ((heckeCorrespondenceFirstKind M H ℓ (B.diffEquiv f) :
              FirstKind (XH M H)) : Ω[XH M H⁄ℂ])).coeff n =
        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (B.diffEquiv f : Ω[XH M H⁄ℂ])).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if (ℓ : ℤ) ∣ n then
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.pullbackAlong (B.diamondAut d).toAlgHom
                  (B.diffEquiv f : Ω[XH M H⁄ℂ]))).coeff (n / ℓ)
            else 0) := by
    rw [hcorr_coe]
    exact diffQExp_correspondence_coeff M H hℓ hℓM B
      (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
      (ModularCurve.heckeBetaHBar ℂ M H ℓ) hαcoe hβcoe
      ((B.diffEquiv f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) n
  have hleft := coeff_diffQExp_diffEquiv M H B
    (CuspForm.heckeTLinH 2 hℓ hℓM f) n
  have hterm1 := coeff_diffQExp_diffEquiv M H B f (n * ℓ)
  have hterm2 := coeff_diffQExp_pullbackAlong_diamondAut M H B d f (n / ℓ)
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

/-- **Period-lattice stability of the diamond operator `B.diamondOp d`.** -/
theorem diamondOp_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H) :
    ∀ (d : (ZMod M)ˣ) (w : Module.Dual ℂ (SH M H)),
      w ∈ ΛH M H → (B.diamondOp d).dualMap w ∈ ΛH M H := by
  classical
  intro d w hw
  have hcomp :
      B.diamondOp d =
        B.diffEquiv.symm.toLinearMap.comp
          ((pullbackAlongFirstKind M H (B.diamondAut d)).comp
            B.diffEquiv.toLinearMap) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply B.diffEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [B.diffEquiv_diamond d f, coe_pullbackAlongFirstKind]
  have hw' : w ∈ Submodule.map
      (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [B.latticeEq]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (B.diamondOp d).dualMap w =
      B.diffEquiv.dualMap
        ((pullbackAlongFirstKind M H (B.diamondAut d)).dualMap u) := by
    rw [← huw, hcomp]
    exact dualMap_conj_apply B.diffEquiv
      (pullbackAlongFirstKind M H (B.diamondAut d)) u
  rw [hdual]
  have hstab := pullbackAlongFirstKind_periodLattice_stable M H (B.diamondAut d) u hu
  have hmem : B.diffEquiv.dualMap
      ((pullbackAlongFirstKind M H (B.diamondAut d)).dualMap u) ∈
      Submodule.map (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [B.latticeEq] at hmem

/-- **Period-lattice stability of the classical Hecke operator `CuspForm.heckeTLinH`.** -/
theorem hecke_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (B : ModularCurveBridgeData M H) :
    ∀ w ∈ ΛH M H,
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap w ∈ ΛH M H := by
  classical
  have hcomp :
      (CuspForm.heckeTLinH 2 hℓ hℓM) =
        B.diffEquiv.symm.toLinearMap.comp
          ((heckeCorrespondenceFirstKind M H ℓ).comp B.diffEquiv.toLinearMap) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← diffEquiv_hecke_comm M H hℓ hℓM B f]
    exact (B.diffEquiv.symm_apply_apply _).symm
  intro w hw
  have hw' : w ∈ Submodule.map
      (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [B.latticeEq]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap w =
      B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) := by
    rw [← huw, hcomp]
    exact dualMap_conj_apply B.diffEquiv (heckeCorrespondenceFirstKind M H ℓ) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H ℓ u hu
  have hmem : B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) ∈
      Submodule.map (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [B.latticeEq] at hmem

/-- **Matching the algebraic correspondence with the classical `U_q` operator** at
`q ∣ M`. -/
theorem diffEquiv_heckeU_comm
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M)
    (B : ModularCurveBridgeData M H) :
    ∀ f : SH M H,
      B.diffEquiv (CuspForm.heckeULinH 2 q f) =
        heckeCorrespondenceFirstKind M H q (B.diffEquiv f) := by
  classical
  intro f
  apply B.diffQExp_injective
  ext n
  obtain ⟨h0, hαint, hβint, hP, hfin, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H q
  have hαcoe : ∀ x : XH M H,
      (ModularCurve.heckeAlphaHBar ℂ M H q x : LaurentSeries ℂ) =
        (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H q x
  have hβcoe : ∀ x : XH M H,
      (ModularCurve.heckeBetaHBar ℂ M H q x : LaurentSeries ℂ) =
        qExpand ℂ q (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x
  have hcorr_coe :
      ((heckeCorrespondenceFirstKind M H q (B.diffEquiv f) :
          FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
        Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H q)
          (ModularCurve.heckeAlphaHBar ℂ M H q)
          ((B.diffEquiv f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) := rfl
  have hcorr :
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          ((heckeCorrespondenceFirstKind M H q (B.diffEquiv f) :
              FirstKind (XH M H)) : Ω[XH M H⁄ℂ])).coeff n =
        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (B.diffEquiv f : Ω[XH M H⁄ℂ])).coeff (n * q) := by
    rw [hcorr_coe]
    exact diffQExp_correspondenceDvd_coeff M H hq hqM B
      (ModularCurve.heckeAlphaHBar ℂ M H q)
      (ModularCurve.heckeBetaHBar ℂ M H q) hαcoe hβcoe
      ((B.diffEquiv f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) n
  have hleft := coeff_diffQExp_diffEquiv M H B (CuspForm.heckeULinH 2 q f) n
  have hterm := coeff_diffQExp_diffEquiv M H B f (n * q)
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
    (hq : q.Prime) (hqM : q ∣ M)
    (B : ModularCurveBridgeData M H) :
    ∀ w ∈ ΛH M H,
      (CuspForm.heckeULinH 2 q).dualMap w ∈ ΛH M H := by
  classical
  have hcomp :
      (CuspForm.heckeULinH 2 q) =
        B.diffEquiv.symm.toLinearMap.comp
          ((heckeCorrespondenceFirstKind M H q).comp B.diffEquiv.toLinearMap) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← diffEquiv_heckeU_comm M H hq hqM B f]
    exact (B.diffEquiv.symm_apply_apply _).symm
  intro w hw
  have hw' : w ∈ Submodule.map
      (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [B.latticeEq]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (CuspForm.heckeULinH 2 q).dualMap w =
      B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H q).dualMap u) := by
    rw [← huw, hcomp]
    exact dualMap_conj_apply B.diffEquiv (heckeCorrespondenceFirstKind M H q) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H q u hu
  have hmem : B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H q).dualMap u) ∈
      Submodule.map (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [B.latticeEq] at hmem

/-- Milestone M1: the transported Hecke operator on `SH M H` and its period-lattice
stability, from `B.latticeEq` and the algebraic correspondence theorem. -/
noncomputable def transportedHeckeOperator (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    (B : ModularCurveBridgeData M H) :
    SH M H →ₗ[ℂ] SH M H :=
  B.diffEquiv.symm.toLinearMap.comp
    ((heckeCorrespondenceFirstKind M H ℓ).comp B.diffEquiv.toLinearMap)

/-- **Period-lattice stability of the transported Hecke operator (M1).** -/
theorem transportedHeckeOperator_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    (B : ModularCurveBridgeData M H) :
    ∀ w ∈ ΛH M H,
      (transportedHeckeOperator M H ℓ B).dualMap w ∈ ΛH M H := by
  intro w hw
  have hw' : w ∈ Submodule.map
      (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [B.latticeEq]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (transportedHeckeOperator M H ℓ B).dualMap w =
      B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) := by
    rw [← huw]
    exact dualMap_conj_apply B.diffEquiv (heckeCorrespondenceFirstKind M H ℓ) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H ℓ u hu
  have hmem : B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) ∈
      Submodule.map (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [B.latticeEq] at hmem

end Hecke

end ModularCurve

end

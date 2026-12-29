/-
  Existence of a sign-twisted torsion basis on a curve whose `j`-invariant is
  transcendental over `K`: there are `M`-torsion points `P₁`, `P₂` generating
  the full `M`-torsion with `ℤ/M` independence, and an algebraic automorphism
  `σ` of `Ω/k` acting by `ε = ±1` through `σ P₁ = ε P₁`,
  `σ P₂ = ε (P₁ + P₂)`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean`
  and
  `P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean>

  spec-pin: Theorems/Thm_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean
-/
module

public import FLTForHuman.WeierstrassCurve.Monodromy.Prelude
public import FLTForHuman.ModularCurve.TateCurve.TateBaseQTwistPrimitiveRoot
public import FLTForHuman.ModularCurve.Defs.TateSlots
public import FLTForHuman.ModularCurve.Defs.Twist
public import FLTForHuman.ModularCurve.Defs.Laurent
public import FLTForHuman.ModularCurve.Defs.JqCoeff
public import FLTForHuman.ModularCurve.Degree.TateInvariants
public import FLTForHuman.ModularCurve.Degree.PhiDegree
public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine ModularCurve
open WeierstrassCurve.Monodromy ModularCurve.PrimitiveRoot

universe u v

theorem WeierstrassCurve.exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j
    (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] [IsAlgClosure k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j) (hgen : IntermediateField.adjoin K ({E.j} : Set k) = ⊤) :
    ∃ (P₁ P₂ : (E.baseChange Ω).toAffine.Point) (σ : Ω ≃ₐ[k] Ω) (ε : ℤ),
      M • P₁ = 0 ∧ M • P₂ = 0 ∧
      (∀ a b : ℤ, a • P₁ + b • P₂ = 0 → (M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) ∧
      (ε = 1 ∨ ε = -1) ∧
      WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P₁ = ε • P₁ ∧
      WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P₂ = ε • (P₁ + P₂) := by
  classical

  by_cases hM1 : M = 1
  · subst hM1
    refine ⟨0, 0, AlgEquiv.refl, 1, by simp, by simp, fun a b _ => ⟨one_dvd a, one_dvd b⟩,
      Or.inl rfl, by simp, by simp⟩
  have hM2 : 2 ≤ M := by
    have := NeZero.ne M
    omega

  have : NeZero (M : K) := ⟨hM⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.prim (M := K) (n := M)
  have hζ₀0 : ζ₀ ≠ 0 := hζ₀.ne_zero (NeZero.ne M)
  set ζ : Kˣ := Units.mk0 ζ₀ hζ₀0 with hζdef
  have hζ : IsPrimitiveRoot (ζ : K) M := hζ₀
  have hζM : ζ ^ M = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one]
  let F : Type u := LaurentSeries K
  let : DecidableEq F := Classical.decEq F
  obtain ⟨xA, yA, xB, yB, hA, hB, hB', hMA, hMB, hind, hτxA, hτyA, hAB⟩ :=
    ModularCurve.exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot K M hM2 ζ hζ

  have hTj : (tateBase K M).j = qExpand K M (jqModC K) := by
    have h := WeierstrassCurve.map_j (tateLaurent K) (qExpand K M)
    rw [j_tateLaurent] at h
    exact h
  have halgK : ∀ r : K, algebraMap K F r = HahnSeries.C r := fun r => by
    rw [HahnSeries.algebraMap_apply']; simp

  have hqExpand_C : ∀ r : K, qExpand K M (algebraMap K F r) = algebraMap K F r := fun r => by
    rw [halgK, qExpand_C]
  have hqTwist_C : ∀ (u : Kˣ) (r : K), qTwist u (algebraMap K F r) = algebraMap K F r := fun u r => by
    rw [halgK, HahnSeries.C_apply, qTwist_single, zpow_zero, Units.val_one, one_mul]
  let qE : F →ₐ[K] F := { qExpand K M with commutes' := hqExpand_C }
  have hqE : ∀ f, qE f = qExpand K M f := fun f => rfl
  have hTjtr : Transcendental K (tateBase K M).j := by
    rw [hTj, ← hqE]
    exact transcendental_of_algHom qE (qExpand K M).injective (transcendental_jqModC K)
  obtain ⟨φ, hφX⟩ := exists_algEquiv_ratFunc K (k := k) hE hgen
  obtain ⟨ψ, hψX⟩ := exists_algHom_ratFunc K (F := F) hTjtr
  let ι : k →ₐ[K] F := ψ.comp (φ.symm : k →ₐ[K] RatFunc K)
  have hιj : ι E.j = (tateBase K M).j := by
    show ψ (φ.symm E.j) = (tateBase K M).j
    rw [← hφX, AlgEquiv.symm_apply_apply, hψX]
  have hιinj : Function.Injective ι := ι.toRingHom.injective

  let instkF : Algebra k F := ι.toRingHom.toAlgebra
  have halg_kF : ∀ z : k, algebraMap k F z = ι z := fun z => rfl
  let Ω' : Type u := AlgebraicClosure F
  let : DecidableEq Ω' := Classical.decEq Ω'
  have : IsScalarTower k F Ω' := inferInstance
  have halg_kΩ' : ∀ z : k, algebraMap k Ω' z = algebraMap F Ω' (ι z) := fun z => by
    rw [IsScalarTower.algebraMap_apply k F Ω', halg_kF]

  have hfixι : ∀ z : k, qTwist ζ (ι z) = ι z := by
    intro z
    let g : k →ₐ[K] F :=
      { (qTwist ζ).comp ι.toRingHom with
        commutes' := fun r => by
          show qTwist ζ (ι (algebraMap K k r)) = algebraMap K F r
          rw [AlgHom.commutes, hqTwist_C] }
    have hg : g = ι := algHom_ext_of_adjoin_eq_top K (k := k) hgen g ι (by
      show qTwist ζ (ι E.j) = ι E.j
      rw [hιj, hTj, qTwist_qExpand, zpow_natCast, hζM, qTwist_one_apply])
    exact congrArg (fun h : k →ₐ[K] F => h z) hg
  have hqinv1 : ∀ f : F, qTwist ζ⁻¹ (qTwist ζ f) = f := fun f => by
    rw [qTwist_qTwist, inv_mul_cancel, qTwist_one_apply]
  have hqinv2 : ∀ f : F, qTwist ζ (qTwist ζ⁻¹ f) = f := fun f => by
    rw [qTwist_qTwist, mul_inv_cancel, qTwist_one_apply]
  let τ₀ : F ≃+* F :=
    { qTwist ζ with
      invFun := qTwist ζ⁻¹
      left_inv := hqinv1
      right_inv := hqinv2 }
  have hτ₀ : ∀ f, τ₀ f = qTwist ζ f := fun f => rfl
  let τr : Ω' ≃+* Ω' := IsAlgClosure.equivOfEquiv (R := F) (S := F) Ω' Ω' τ₀
  have hτr : ∀ f : F, τr (algebraMap F Ω' f) = algebraMap F Ω' (qTwist ζ f) := fun f =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω' Ω' τ₀ f
  let τ : Ω' ≃ₐ[k] Ω' :=
    { τr with
      commutes' := fun z => by
        show τr (algebraMap k Ω' z) = algebraMap k Ω' z
        rw [halg_kΩ', hτr, hfixι] }
  have hτ : ∀ f : F, τ (algebraMap F Ω' f) = algebraMap F Ω' (qTwist ζ f) := hτr

  let V : WeierstrassCurve Ω' := E.baseChange Ω'
  let W : WeierstrassCurve Ω' := (tateBase K M).map (algebraMap F Ω')
  have : V.IsElliptic := show (E.map _).IsElliptic from inferInstance
  have : W.IsElliptic := show ((tateBase K M).map _).IsElliptic from inferInstance
  have hVj : V.j = algebraMap F Ω' (tateBase K M).j := by
    show (E.map (algebraMap k Ω')).j = _
    rw [WeierstrassCurve.map_j, halg_kΩ', hιj]
  have hWj : W.j = algebraMap F Ω' (tateBase K M).j := by
    show ((tateBase K M).map (algebraMap F Ω')).j = _
    rw [WeierstrassCurve.map_j]
  have hjWV : W.j = V.j := by rw [hWj, hVj]
  have hWtr : Transcendental K W.j := by
    rw [hWj]
    exact (transcendental_algebraMap_iff (algebraMap F Ω').injective).2 hTjtr
  have hc₄ : W.c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j W hWtr
  have hc₆ : W.c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j W hWtr
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (E := W) (E' := V) hjWV
  obtain ⟨e, he⟩ := exists_pointEquiv_of_smul_eq C W V hC

  have hTτ₀ : (tateBase K M).map (qTwist ζ) = (tateBase K M) := by
    simp only [tateBase, tateLaurent, WeierstrassCurve.map, qTwist_qExpand, zpow_natCast, hζM,
      qTwist_one_apply]
  have hτcomp : (τ : Ω' →+* Ω').comp (algebraMap F Ω') = (algebraMap F Ω').comp (qTwist ζ) := by
    ext f
    exact hτ f
  have hWmap : W.map (τ : Ω' →+* Ω') = W := by
    show ((tateBase K M).map (algebraMap F Ω')).map (τ : Ω' →+* Ω') = (tateBase K M).map (algebraMap F Ω')
    rw [WeierstrassCurve.map_map, hτcomp, ← WeierstrassCurve.map_map, hTτ₀]
  have hVmap : V.map (τ : Ω' →ₐ[k] Ω') = V := WeierstrassCurve.map_baseChange E _
  have hVmap' : V.map (τ : Ω' →+* Ω') = V := hVmap

  have hfixC : τ ((C.u : Ω') ^ 2) = (C.u : Ω') ^ 2 ∧ τ C.r = C.r := by
    have h1 : (C.map (τ : Ω' →+* Ω')) • W = V := by
      have := congrArg (fun X : WeierstrassCurve Ω' => X.map (τ : Ω' →+* Ω')) hC
      beta_reduce at this
      rw [← WeierstrassCurve.map_variableChange, hWmap, hVmap'] at this
      exact this
    have h2 : (C⁻¹ * C.map (τ : Ω' →+* Ω')) • W = W := by
      rw [mul_smul, h1, ← hC, inv_smul_smul]
    obtain ⟨hu, hr⟩ := u_sq_eq_one_and_r_eq_zero_of_smul_eq _ W h2 hc₄ hc₆
    simp only [VariableChange.mul_def, VariableChange.inv_def, VariableChange.map, Units.val_mul,
      Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe] at hu hr
    have hu0 : (C.u : Ω') ≠ 0 := C.u.ne_zero
    have hui : ((C.u⁻¹ : Ω'ˣ) : Ω') = (C.u : Ω')⁻¹ := Units.val_inv_eq_inv_val C.u
    rw [hui] at hu hr
    rw [mul_pow, inv_pow, inv_mul_eq_one₀ (pow_ne_zero 2 hu0)] at hu
    have hτu : τ ((C.u : Ω') ^ 2) = (C.u : Ω') ^ 2 := by rw [map_pow]; exact hu.symm
    refine ⟨hτu, ?_⟩
    rw [← hu, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hu0), mul_one] at hr
    exact (neg_add_eq_zero.1 hr).symm

  let mV : V.toAffine.Point →+ V.toAffine.Point := Point.map (τ : Ω' →ₐ[k] Ω')
  let mW : W.toAffine.Point →+ W.toAffine.Point :=
    mapPt W W (τ : Ω' →+* Ω') (τ : Ω' ≃ₐ[k] Ω').injective hWmap
  have hmV_some : ∀ (a b : Ω') (hab : V.toAffine.Nonsingular a b),
      ∃ h', mV (.some a b hab) = .some (τ a) (τ b) h' := fun a b hab => ⟨_, rfl⟩
  have hmW_some : ∀ (a b : Ω') (hab : W.toAffine.Nonsingular a b),
      ∃ h', mW (.some a b hab) = .some (τ a) (τ b) h' := fun a b hab =>
    mapPt_some W W (τ : Ω' →+* Ω') (τ : Ω' ≃ₐ[k] Ω').injective hWmap a b hab
  have hsign_pt : ∀ R : V.toAffine.Point, e (mV R) = mW (e R) ∨ e (mV R) = -(mW (e R)) := by
    intro R
    rcases R with (_ | ⟨xR, yR, hR⟩)
    · left
      show e (mV 0) = mW (e 0)
      simp only [map_zero]
    · obtain ⟨hτu, hτr'⟩ := hfixC
      obtain ⟨hR', hmap⟩ := hmV_some xR yR hR
      obtain ⟨h₁, he₁⟩ := he (τ xR) (τ yR) hR'
      obtain ⟨h₂, he₂⟩ := he xR yR hR
      rw [hmap, he₁, he₂]
      obtain ⟨h₃, hmap'⟩ := hmW_some ((C.u : Ω') ^ 2 * xR + C.r)
          ((C.u : Ω') ^ 3 * yR + (C.u : Ω') ^ 2 * C.s * xR + C.t) h₂
      rw [hmap']
      apply Point.X_eq_iff.1
      rw [map_add, map_mul, hτu, hτr']
  have hsign : (∀ R, e (mV R) = mW (e R)) ∨ (∀ R, e (mV R) = -(mW (e R))) :=
    forall_eq_or_forall_eq_neg (e.toAddMonoidHom.comp mV) (mW.comp e.toAddMonoidHom) hsign_pt

  obtain ⟨ε, hε, hεsign⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ R, e (mV R) = ε • mW (e R) := by
    rcases hsign with h | h
    · exact ⟨1, Or.inl rfl, fun R => by rw [h, one_zsmul]⟩
    · exact ⟨-1, Or.inr rfl, fun R => by rw [h, neg_one_zsmul]⟩

  let pf : (tateBase K M).toAffine.Point →+ W.toAffine.Point :=
    mapPt (tateBase K M) W (algebraMap F Ω') (algebraMap F Ω').injective rfl
  have hpf_inj : Function.Injective pf := mapPt_injective (tateBase K M) W _ _ rfl
  have hpf_some : ∀ (a b : F) (hab : (tateBase K M).toAffine.Nonsingular a b),
      ∃ h', pf (.some a b hab) = .some (algebraMap F Ω' a) (algebraMap F Ω' b) h' := fun a b hab =>
    mapPt_some (tateBase K M) W _ _ rfl a b hab
  set A : (tateBase K M).toAffine.Point := .some xA yA hA with hAdef
  set B : (tateBase K M).toAffine.Point := .some xB yB hB with hBdef
  set A' : W.toAffine.Point := pf A with hA'def
  set B' : W.toAffine.Point := pf B with hB'def
  have hMA' : M • A' = 0 := by rw [hA'def, ← map_nsmul, hMA, map_zero]
  have hMB' : M • B' = 0 := by rw [hB'def, ← map_nsmul, hMB, map_zero]
  have hind' : ∀ a b : ℤ, a • A' + b • B' = 0 → (M : ℤ) ∣ a ∧ (M : ℤ) ∣ b := by
    intro a b hab
    apply hind a b
    apply hpf_inj
    rw [map_add, map_zsmul, map_zsmul, map_zero]
    exact hab

  have hmWA' : mW A' = A' := by
    obtain ⟨h₁, e₁⟩ := hpf_some xA yA hA
    rw [hA'def, hAdef, e₁]
    obtain ⟨h₂, e₂⟩ := hmW_some _ _ h₁
    rw [e₂]
    have hx : τ (algebraMap F Ω' xA) = algebraMap F Ω' xA := by rw [hτ, hτxA]
    have hy : τ (algebraMap F Ω' yA) = algebraMap F Ω' yA := by rw [hτ, hτyA]
    simp only [hx, hy]
  have hmWB' : mW B' = A' + B' := by
    obtain ⟨h₁, e₁⟩ := hpf_some xB yB hB
    obtain ⟨h₃, e₃⟩ := hpf_some (qTwist ζ xB) (qTwist ζ yB) hB'
    have lhs : mW B' =
        Point.some (algebraMap F Ω' (qTwist ζ xB)) (algebraMap F Ω' (qTwist ζ yB)) h₃ := by
      rw [hB'def, hBdef, e₁]
      obtain ⟨h₂, e₂⟩ := hmW_some _ _ h₁
      rw [e₂]
      have hx : τ (algebraMap F Ω' xB) = algebraMap F Ω' (qTwist ζ xB) := hτ xB
      have hy : τ (algebraMap F Ω' yB) = algebraMap F Ω' (qTwist ζ yB) := hτ yB
      simp only [hx, hy]
    rw [lhs, ← e₃, hAB, map_add]

  set P₁' : V.toAffine.Point := e.symm A' with hP₁'
  set P₂' : V.toAffine.Point := e.symm B' with hP₂'
  have hMP₁' : M • P₁' = 0 := by rw [hP₁', ← map_nsmul, hMA', map_zero]
  have hMP₂' : M • P₂' = 0 := by rw [hP₂', ← map_nsmul, hMB', map_zero]
  have hindV : ∀ a b : ℤ, a • P₁' + b • P₂' = 0 → (M : ℤ) ∣ a ∧ (M : ℤ) ∣ b := by
    intro a b hab
    apply hind' a b
    have := congrArg e hab
    rw [map_add, map_zsmul, map_zsmul, hP₁', hP₂', AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, map_zero] at this
    exact this
  have hmV₁ : mV P₁' = ε • P₁' := by
    apply e.injective
    rw [hεsign, hP₁', AddEquiv.apply_symm_apply, hmWA', map_zsmul, AddEquiv.apply_symm_apply]
  have hmV₂ : mV P₂' = ε • (P₁' + P₂') := by
    apply e.injective
    rw [hεsign, hP₂', AddEquiv.apply_symm_apply, hmWB', map_zsmul, map_add, hP₁',
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

  let Ω₀ : IntermediateField k Ω' := algebraicClosure k Ω'
  have : IsAlgClosure k Ω₀ := inferInstance
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed Ω' := inferInstance
  let θ : Ω ≃ₐ[k] Ω₀ := IsAlgClosure.equiv k Ω Ω₀
  let κ : Ω →ₐ[k] Ω' := (IntermediateField.val Ω₀).comp (θ : Ω →ₐ[k] Ω₀)
  have hκ : ∀ z : Ω, κ z = ((θ z : Ω₀) : Ω') := fun z => rfl
  let τ₀₀ : Ω₀ ≃ₐ[k] Ω₀ := algebraicClosure.algEquivOfAlgEquiv τ
  have hτ₀₀ : ∀ z : Ω₀, ((τ₀₀ z : Ω₀) : Ω') = τ z := fun z => rfl
  let σ : Ω ≃ₐ[k] Ω := θ.trans (τ₀₀.trans θ.symm)
  have hκσ : ∀ z : Ω, κ (σ z) = τ (κ z) := by
    intro z
    show ((θ (θ.symm (τ₀₀ (θ z))) : Ω₀) : Ω') = τ ((θ z : Ω₀) : Ω')
    rw [AlgEquiv.apply_symm_apply, hτ₀₀]
  have hcomp : κ.comp (σ : Ω →ₐ[k] Ω) = (τ : Ω' →ₐ[k] Ω').comp κ := by
    ext z
    exact hκσ z
  let κp : (E.baseChange Ω).toAffine.Point →+ V.toAffine.Point := Point.map κ
  have hκp_inj : Function.Injective κp := Point.map_injective κ
  have hκp_nat : ∀ P : (E.baseChange Ω).toAffine.Point,
      κp (Point.map (σ : Ω →ₐ[k] Ω) P) = mV (κp P) := by
    intro P
    show Point.map κ (Point.map _ P) = Point.map _ (Point.map κ P)
    rw [Point.map_map, Point.map_map, hcomp]

  have hMΩ : (M : Ω) ≠ 0 := fun h =>
    hM ((algebraMap K Ω).injective (by rw [map_natCast, map_zero]; exact h))
  have hMΩ' : (M : Ω') ≠ 0 := fun h =>
    hM ((algebraMap K Ω').injective (by rw [map_natCast, map_zero]; exact h))
  have htorΩ : Nat.card {Q : (E.baseChange Ω).toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := Ω) E M hMΩ
  have htorΩ' : Nat.card {Q : V.toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := Ω') E M hMΩ'
  obtain ⟨P₁, hMP₁, hP₁⟩ := exists_eq_of_nsmul_eq_zero κp hκp_inj M htorΩ htorΩ' P₁' hMP₁'
  obtain ⟨P₂, hMP₂, hP₂⟩ := exists_eq_of_nsmul_eq_zero κp hκp_inj M htorΩ htorΩ' P₂' hMP₂'
  refine ⟨P₁, P₂, σ, ε, hMP₁, hMP₂, ?_, hε, ?_, ?_⟩
  · intro a b hab
    apply hindV a b
    rw [← hP₁, ← hP₂, ← map_zsmul, ← map_zsmul, ← map_add, hab, map_zero]
  · apply hκp_inj
    rw [hκp_nat, hP₁, hmV₁, map_zsmul, hP₁]
  · apply hκp_inj
    rw [hκp_nat, hP₂, hmV₂, map_zsmul, map_add, hP₁, hP₂]

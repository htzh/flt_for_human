/-
# Full-level inclusion pullback from `X₁(M)` to `X(N)`

`FullLevel.lean` supplies the injective differential-to-cusp-form map
`xnDiffToCusp : FirstKind (XN N) →ₗ[ℂ] S₂(Γ(N))`.  The reverse direction, and hence the full
dictionary `S₂(Γ(N)) ≃ₗ[ℂ] FirstKind (XN N)`, still needs the missing dimension equality
`finrank ℂ (CuspForm (Gamma N) 2) = finrank ℂ (FirstKind (XN N))`; it is not proved here.

This module records the sound partial layer that is available without that equality: for
`M ∣ N`, the inclusion `Γ(N) ≤ Γ_H(M, ⊥)` induces a `ℂ`-algebra map
`fullLevelIncludeHom M N hMN : XH M ⊥ →ₐ[ℂ] XN N` with `q`-expansion formula
`qExpXN N (fullLevelIncludeHom M N hMN u) = qExpand ℂ N u`
(`LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand`).  It yields the pullback
`fullLevelPullback : FirstKind (XH M ⊥) →ₗ[ℂ] FirstKind (XN N)` along the cover
`X(N) → X₁(M) = X_H(M, ⊥)`, with its `q`-expansion compatibility.

We also record that `qExpansionDiffAlong (qExpXN N)` is injective.  This is the linear-algebra
ingredient needed to compare differential identities in `FirstKind (XN N)` through their
`q`-expansions once the twisted pullbacks (`tGL q u`, `heckeDiagMatrix q`) are available.

What is not here: the field maps `X₁(M) → X(N)` attached to `heckeDiagMatrix q` and
`tGL q u`, and the exact dimension equality / full dictionary.  See
`topics/hecke/TOPIC-rebuild-3-weight-two-switch.md` §6.7 for the audit.
-/
import FLTForHuman.Modular.Interface.FullLevel
import FLTForHuman.ModularCurve.LevelN.AlgHomQExpand
import FLTForHuman.ModularCurve.Period.QExpansionDiff
import FLTForHuman.AlgebraicCurve.Defs.KaehlerTranscendental
import FLTForHuman.AlgebraicCurve.IsCurveOver.FinitenessTransfer

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology MatrixGroups ComplexConjugate

namespace ModularCurve.FullLevel

/-- The inclusion `Γ(N) ≤ Γ_H(M, ⊥) = Γ₁(M)` when `M ∣ N`. -/
private theorem gamma_le_gammaH_bot (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    CongruenceSubgroup.Gamma N ≤ CohCarrier.GammaH M ⊥ := by
  intro A hA
  refine CohCarrier.Gamma_le_GammaH M ⊥ ?_
  rw [CongruenceSubgroup.Gamma_mem] at hA ⊢
  obtain ⟨h00, h01, h10, h11⟩ := hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (ZMod.castHom hMN (ZMod M)) h00
    rw [map_one] at h
    simpa using h
  · have h := congrArg (ZMod.castHom hMN (ZMod M)) h01
    simpa using h
  · have h := congrArg (ZMod.castHom hMN (ZMod M)) h10
    simpa using h
  · have h := congrArg (ZMod.castHom hMN (ZMod M)) h11
    rw [map_one] at h
    simpa using h

private theorem fullLevelIncludeHom_exists (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    ∃ Ψ : XH M ⊥ →ₐ[ℂ] XN N,
      ∀ u : XH M ⊥,
        qExpXN N (Ψ u) = ModularCurve.qExpand ℂ N (u : LaurentSeries ℂ) :=
  ModularCurve.LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand
    N (XN N)
    (deckHomXN N) (deckHomXN_ker N) (deckHomXN_fixedField N)
    (qExpXN N) (qExpXN_jGen N)
    (CohCarrier.GammaH M ⊥)
    (gamma_le_gammaH_bot M N hMN)
    (CohCarrier.translation_mem_GammaH M ⊥)

/-- The inclusion of function fields `X₁(M) = X_H(M, ⊥) ↪ X(N)` for `M ∣ N`, chosen with the
`q`-expansion formula `q ↦ q^N` from `LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand`. -/
noncomputable def fullLevelIncludeHom (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    XH M ⊥ →ₐ[ℂ] XN N :=
  Classical.choose (fullLevelIncludeHom_exists M N hMN)

/-- The defining `q`-expansion formula of `fullLevelIncludeHom`. -/
theorem qExpXN_fullLevelIncludeHom (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N)
    (u : XH M ⊥) :
    qExpXN N (fullLevelIncludeHom M N hMN u) =
      ModularCurve.qExpand ℂ N (u : LaurentSeries ℂ) :=
  Classical.choose_spec (fullLevelIncludeHom_exists M N hMN) u

private theorem transcendental_map {K F F' : Type} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') {x : F} (hx : Transcendental K x) :
    Transcendental K (φ x) := by
  rintro ⟨p, hp0, hp⟩
  refine hx ⟨p, hp0, ?_⟩
  rw [Polynomial.aeval_algHom_apply] at hp
  exact (map_eq_zero_iff φ (RingHom.injective (φ : F →+* F'))).mp hp

private theorem finiteAlong_of_finiteDimensional_adjoin {K F F' : Type} [Field K] [Field F]
    [Field F'] [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (x : F)
    [h : FiniteDimensional (IntermediateField.adjoin K ({φ x} : Set F')) F'] :
    AlgebraicCurve.FiniteAlong K φ := by
  let _ := AlgebraicCurve.algebraAlong φ
  show Module.Finite F F'
  set E := IntermediateField.adjoin K ({φ x} : Set F')
  have hE : E ≤ φ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := Module.finite_def.mp h
  refine Module.finite_def.mpr ⟨s, ?_⟩
  rw [eq_top_iff]
  rintro y -
  have hy : y ∈ Submodule.span E (s : Set F') := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha =>
      obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.mp (hE c.2)
      have : (c • a : F') = b • a := by
        show (c : F') * a = φ.toRingHom b * a
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hb]
      rw [this]
      exact Submodule.smul_mem _ b ha

private theorem finiteAlong_of_exists {K F F' : Type} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F']
    (hT : ∃ x : F', Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F')) F')
    (hB : ∃ x : F, Transcendental K x) (φ : F →ₐ[K] F') :
    AlgebraicCurve.FiniteAlong K φ := by
  obtain ⟨xT, hxT, hfdT⟩ := hT
  obtain ⟨xB, hxB⟩ := hB
  have := hfdT
  have := AlgebraicCurve.finiteDimensional_adjoin_of_transcendental (K := K) (F := F')
    xT (transcendental_map φ hxB)
  exact finiteAlong_of_finiteDimensional_adjoin φ xB

private theorem isIntegral_of_finiteAlong {K F F' : Type} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (h : AlgebraicCurve.FiniteAlong K φ) :
    φ.toRingHom.IsIntegral := by
  let _ := AlgebraicCurve.algebraAlong φ
  have : Module.Finite F F' := h
  have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
  exact fun x => Algebra.IsIntegral.isIntegral x

private theorem fullLevelIncludeHom_finite (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    AlgebraicCurve.FiniteAlong ℂ (fullLevelIncludeHom M N hMN) :=
  finiteAlong_of_exists
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XN N))
    ((IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)).imp
      fun _ hx => hx.1)
    (fullLevelIncludeHom M N hMN)

private theorem fullLevelIncludeHom_integral (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    (fullLevelIncludeHom M N hMN).toRingHom.IsIntegral :=
  isIntegral_of_finiteAlong (fullLevelIncludeHom M N hMN) (fullLevelIncludeHom_finite M N hMN)

/-- Pullback of first-kind differentials along the cover `X(N) → X₁(M)` induced by
`Γ(N) ≤ Γ_H(M, ⊥)` (for `M ∣ N`). -/
noncomputable def fullLevelPullback (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    FirstKind (XH M ⊥) →ₗ[ℂ] FirstKind (XN N) :=
  ((Differential.pullbackAlong (fullLevelIncludeHom M N hMN)).comp
      (regularDifferentials ℂ (XH M ⊥)).subtype).codRestrict
    (regularDifferentials ℂ (XN N))
    (fun η =>
      Differential.CorrespondenceRegular.pullbackAlong_mem
        (fullLevelIncludeHom M N hMN)
        (fullLevelIncludeHom_integral M N hMN)
        (fullLevelIncludeHom_finite M N hMN)
        (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)) η.2)

@[simp] theorem coe_fullLevelPullback (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N)
    (η : FirstKind (XH M ⊥)) :
    ((fullLevelPullback M N hMN η : FirstKind (XN N)) : Ω[XN N⁄ℂ]) =
      Differential.pullbackAlong (fullLevelIncludeHom M N hMN) (η : Ω[XH M ⊥⁄ℂ]) :=
  rfl

/-- The `q`-expansion differential along `qExpXN N` is injective. -/
theorem qExpansionDiffAlong_qExpXN_injective (N : ℕ) [NeZero N] :
    Function.Injective (ModularCurve.qExpansionDiffAlong (qExpXN N)) := by
  classical
  let x : XN N := algebraMap (LevelN.ring N) (XN N) (LevelN.jGen N)
  have hxq : qExpXN N x = ModularCurve.qExpand ℂ N (ModularCurve.jqModC ℂ) := qExpXN_jGen N
  have hinj : Function.Injective (qExpXN N) :=
    RingHom.injective (qExpXN N : XN N →+* LaurentSeries ℂ)
  have htr_img : Transcendental ℂ (qExpXN N x) := by
    rw [hxq]
    change Transcendental ℂ ((ModularCurve.qExpAlg ℂ N) (ModularCurve.jqModC ℂ))
    exact fun h => ModularCurve.transcendental_jqModC ℂ
      ((isAlgebraic_algHom_iff (ModularCurve.qExpAlg ℂ N)
        (ModularCurve.qExpand_injective (R := ℂ) (N := N))).mp h)
  have htr : Transcendental ℂ x := fun h =>
    htr_img ((isAlgebraic_algHom_iff (qExpXN N) hinj).mpr h)
  obtain ⟨y, -, hyfd⟩ := IsFunctionField.exists_transcendental (K := ℂ) (F := XN N)
  have := hyfd
  have hfd : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set (XN N))) (XN N) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental (K := ℂ) (F := XN N) y htr
  have := hfd
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({x} : Set (XN N))) (XN N) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({x} : Set (XN N))) (XN N) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hqE : ModularCurve.qEuler ℂ (ModularCurve.jqModC ℂ) ≠ 0 := by
    rw [ModularCurve.qEuler_eq_thetaL]
    exact ModularCurve.OmegaGammaHCharZeroProof.thetaL_jqModC_ne_zero
  have hqExp : ModularCurve.qExpand ℂ N (ModularCurve.qEuler ℂ (ModularCurve.jqModC ℂ)) ≠ 0 := by
    intro h
    exact hqE (ModularCurve.qExpand_injective (R := ℂ) (N := N) (by simpa using h))
  have htheta : ModularCurve.thetaL ℂ (qExpXN N x) ≠ 0 := by
    rw [hxq, ← ModularCurve.qEuler_eq_thetaL, ModularCurve.qEuler_qExpand]
    exact mul_ne_zero (HahnSeries.C_ne_zero (by exact_mod_cast NeZero.ne N)) hqExp
  have hprop := ModularCurve.isQExpansionDiffAlong_qExpansionDiffAlong (qExpXN N)
  have hsm : ∀ c : XN N,
      ModularCurve.qExpansionDiffAlong (qExpXN N)
          (c • KaehlerDifferential.D ℂ (XN N) x) =
        qExpXN N c * ModularCurve.thetaL ℂ (qExpXN N x) := by
    intro c
    rw [hprop.2 c (KaehlerDifferential.D ℂ (XN N) x), hprop.1 x]
  intro ω₁ ω₂ hω
  obtain ⟨c₁, hc₁, -⟩ :=
    KaehlerDifferential.exists_unique_smul_D_of_transcendental ℂ x htr ω₁
  obtain ⟨c₂, hc₂, -⟩ :=
    KaehlerDifferential.exists_unique_smul_D_of_transcendental ℂ x htr ω₂
  rw [hc₁, hc₂] at hω ⊢
  rw [hsm c₁, hsm c₂] at hω
  have hc : qExpXN N c₁ = qExpXN N c₂ := mul_right_cancel₀ htheta hω
  have hceq : c₁ = c₂ := hinj hc
  rw [hceq]

private theorem qExpansionDiffAlong_comp_pullback
    {F E : Type} [Field F] [Algebra ℂ F] [Field E] [Algebra ℂ E]
    (ψ : F →ₐ[ℂ] E) (σ : E →ₐ[ℂ] LaurentSeries ℂ) :
    (ModularCurve.qExpansionDiffAlong (σ.comp ψ) : Ω[F⁄ℂ] →ₗ[ℂ] LaurentSeries ℂ) =
      (ModularCurve.qExpansionDiffAlong σ).comp (Differential.pullbackAlong ψ) := by
  refine (ModularCurve.eq_qExpansionDiffAlong_of_isQExpansionDiffAlong (σ.comp ψ) ?_).symm
  constructor
  · intro x
    change ModularCurve.qExpansionDiffAlong σ
        (Differential.pullbackAlong ψ (KaehlerDifferential.D ℂ F x)) =
      ModularCurve.thetaL ℂ (σ (ψ x))
    rw [Differential.pullbackAlong_D]
    exact (ModularCurve.isQExpansionDiffAlong_qExpansionDiffAlong σ).1 (ψ x)
  · intro f η
    change ModularCurve.qExpansionDiffAlong σ
        (Differential.pullbackAlong ψ (f • η)) =
      σ (ψ f) * ModularCurve.qExpansionDiffAlong σ (Differential.pullbackAlong ψ η)
    rw [Differential.pullbackAlong_smul,
      (ModularCurve.isQExpansionDiffAlong_qExpansionDiffAlong σ).2 (ψ f)]

/-- The `q`-expansion of the inclusion pullback of a first-kind differential. -/
theorem qExpansionDiffAlong_fullLevelPullback (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N)
    (η : FirstKind (XH M ⊥)) :
    ModularCurve.qExpansionDiffAlong (qExpXN N)
        ((fullLevelPullback M N hMN η : FirstKind (XN N)) : Ω[XN N⁄ℂ]) =
      HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
        (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) (η : Ω[XH M ⊥⁄ℂ])) := by
  let ψ := fullLevelIncludeHom M N hMN
  let σ : XN N →ₐ[ℂ] LaurentSeries ℂ := qExpXN N
  let d : Ω[XH M ⊥⁄ℂ] →ₗ[ℂ] LaurentSeries ℂ :=
    (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥)).restrictScalars ℂ
  let φ : Ω[XH M ⊥⁄ℂ] →ₗ[ℂ] LaurentSeries ℂ :=
    { toFun := fun η => HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N (d η)
      map_add' := by
        intro a b
        simp only [map_add, mul_add]
      map_smul' := by
        intro c a
        rw [map_smul d c a]
        change HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N (c • d a) =
          c • (HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N (d a))
        have hq : ModularCurve.qExpand ℂ N (c • d a) =
            c • ModularCurve.qExpand ℂ N (d a) := by
          rw [← HahnSeries.C_mul_eq_smul (r := c) (x := d a)]
          rw [map_mul, ModularCurve.qExpand_C, HahnSeries.C_mul_eq_smul]
        rw [hq]
        rw [← HahnSeries.C_mul_eq_smul (r := c)
          (x := ModularCurve.qExpand ℂ N (d a))]
        rw [← HahnSeries.C_mul_eq_smul (r := c)
          (x := HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N (d a))]
        ring }
  have hφ : ModularCurve.IsQExpansionDiffAlong (σ.comp ψ) φ := by
    constructor
    · intro x
      change HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
          (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) (KaehlerDifferential.D ℂ (XH M ⊥) x)) =
        ModularCurve.thetaL ℂ (σ (ψ x))
      rw [ModularCurve.diffQExp_D]
      calc
        HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
            (ModularCurve.qEuler ℂ (x : LaurentSeries ℂ)) =
          ModularCurve.qEuler ℂ (ModularCurve.qExpand ℂ N (x : LaurentSeries ℂ)) := by
            rw [ModularCurve.qEuler_qExpand]
        _ = ModularCurve.thetaL ℂ (ModularCurve.qExpand ℂ N (x : LaurentSeries ℂ)) := by
            rw [ModularCurve.qEuler_eq_thetaL]
        _ = ModularCurve.thetaL ℂ (σ (ψ x)) := by
            rw [qExpXN_fullLevelIncludeHom]
    · intro f η
      change HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
          (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) (f • η)) =
        σ (ψ f) * (HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
          (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) η))
      rw [ModularCurve.diffQExp_smul]
      change HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
          ((f : LaurentSeries ℂ) * ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) η) =
        qExpXN N (fullLevelIncludeHom M N hMN f) *
          (HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
            (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) η))
      rw [qExpXN_fullLevelIncludeHom, map_mul]
      ring
  have hEq : φ = ModularCurve.qExpansionDiffAlong (σ.comp ψ) :=
    ModularCurve.eq_qExpansionDiffAlong_of_isQExpansionDiffAlong (σ.comp ψ) hφ
  calc
    ModularCurve.qExpansionDiffAlong (qExpXN N)
        ((fullLevelPullback M N hMN η : FirstKind (XN N)) : Ω[XN N⁄ℂ]) =
      (ModularCurve.qExpansionDiffAlong (qExpXN N)).comp
        (Differential.pullbackAlong ψ) η := by
        rw [coe_fullLevelPullback]
        rfl
    _ = ModularCurve.qExpansionDiffAlong (σ.comp ψ) η := by
        rw [← qExpansionDiffAlong_comp_pullback ψ σ]
    _ = φ η := by rw [hEq]
    _ = HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
        (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) (η : Ω[XH M ⊥⁄ℂ])) := rfl

/-- The `q`-expansion formula for the inclusion pullback of the `Γ_H(M, ⊥)`-dictionary
differential attached to `f ∈ S₂(Γ_H(M, ⊥))`. -/
theorem qExpansionDiffAlong_fullLevelPullback_cuspFormFirstKindEquiv
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N)
    (f : CuspForm (CohCarrier.GammaH M ⊥) 2) :
    ModularCurve.qExpansionDiffAlong (qExpXN N)
        ((fullLevelPullback M N hMN (CuspFormFirstKind.cuspFormFirstKindEquiv M ⊥ f) :
          FirstKind (XN N)) : Ω[XN N⁄ℂ]) =
      HahnSeries.C (N : ℂ) * ModularCurve.qExpand ℂ N
        (HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ))) := by
  rw [qExpansionDiffAlong_fullLevelPullback]
  rw [CuspFormFirstKind.cuspFormFirstKindEquiv_diffQExp]

/-- The finrank inequality supplied by the existing injection `xnDiffToCusp`. -/
theorem finrank_firstKind_le_finrank_cuspForm_Gamma (N : ℕ) [NeZero N] :
    Module.finrank ℂ (FirstKind (XN N)) ≤
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma N) 2) := by
  have : FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma N) 2) :=
    CuspForm.finiteDimensional_of_isArithmetic _ 2
  exact LinearMap.finrank_le_finrank_of_injective (xnDiffToCusp_injective N)

/-- The first-kind space of `X(N)` has dimension equal to the genus of `X(N)`. -/
theorem finrank_firstKind_eq_genus_XN (N : ℕ) [NeZero N] :
    Module.finrank ℂ (FirstKind (XN N)) = AlgebraicCurve.genus ℂ (XN N) :=
  (AlgebraicCurve.finite_and_finrank_regularDifferentials_eq_genus
    (K := ℂ) (F := XN N)).2

end ModularCurve.FullLevel

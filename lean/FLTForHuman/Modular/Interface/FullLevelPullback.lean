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

Section 2 adds the diagonal Hecke map `fullLevelDiagHom M q N hN : XH M ⊥ →ₐ[ℂ] XN N`
for `hN : N = M * q ^ 2`, its pullback `fullLevelDiagPullback`, and their `q`-expansion
formulas.  The field map for `tGL q u` is not built here: its root-of-unity twist does not
preserve the rational `q`-expansion model.  See
`topics/hecke/TOPIC-rebuild-3-weight-two-switch.md` §6.7–§6.8 for the audits.
-/
module

public import FLTForHuman.Modular.Interface.FullLevel
public import FLTForHuman.ModularCurve.LevelN.AlgHomQExpand
public import FLTForHuman.ModularCurve.Period.QExpansionDiff
public import FLTForHuman.AlgebraicCurve.Defs.KaehlerTranscendental
public import FLTForHuman.AlgebraicCurve.IsCurveOver.FinitenessTransfer
public import FLTForHuman.ModularCurve.Period.CuspFormFirstKind
import FLTForHuman.ModularCurve.X1.QExpandStretch

@[expose] public section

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

theorem fullLevelIncludeHom_exists (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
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

theorem fullLevelIncludeHom_finite (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
    AlgebraicCurve.FiniteAlong ℂ (fullLevelIncludeHom M N hMN) :=
  finiteAlong_of_exists
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XN N))
    ((IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)).imp
      fun _ hx => hx.1)
    (fullLevelIncludeHom M N hMN)

theorem fullLevelIncludeHom_integral (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) :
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

/-! ## The diagonal Hecke pullback `X₁(M) → X(M q²)`

The map `τ ↦ q τ` induces an isomorphism `X₁(M) ≃ X(Γ')` onto the curve of the
conjugated subgroup `Γ' = conjGL Γ₁(M) (heckeDiagMatrix q)`, and `Γ(M q²) ≤ Γ'`.  The
`q`-expansion substitution is the rational `q ↦ q ^ q` rescaling
`qExpand_image_intFormRatiosC_subset`, so the induced field map can be base-changed and
composed with `LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand` to land in `X(M q²)`.

The root-of-unity twist needed for `tGL q u` is *not* built here: it changes rational
`q`-expansions to cyclotomic ones, so it does not preserve `qExpFunctionFieldC ℚ Γ₁(M)`
as a rational `q`-expansion field.  See `topics/hecke/TOPIC-rebuild-3-weight-two-switch.md`
§6.8 for the obstruction and the degree audit.
-/

/-- The subgroup conjugated from `Γ₁(M)` by `heckeDiagMatrix q`. -/
noncomputable def fullLevelDiagSubgroup (M q : ℕ) : Subgroup SL(2, ℤ) :=
  CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 M)
    (ModularForm.heckeDiagMatrix q)

private theorem val_coe_SL_eq (g : SL(2, ℤ)) :
    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ) := rfl

private theorem T_mem_Gamma1_local (M : ℕ) :
    ModularGroup.T ∈ CongruenceSubgroup.Gamma1 M := by
  rw [CongruenceSubgroup.Gamma1_mem M]
  simp [ModularGroup.T]

/-- Membership in `conjGL Γ₁(M) (diag q)`, read entrywise. -/
private theorem mem_conjGL_diag_entry {M q : ℕ} [NeZero q] {γ : SL(2, ℤ)}
    (hγ : γ ∈ fullLevelDiagSubgroup M q) :
    ∃ γ₁ ∈ CongruenceSubgroup.Gamma1 M,
      γ₁ 0 0 = γ 0 0 ∧ γ₁ 0 1 = (q : ℤ) * γ 0 1 ∧
      (q : ℤ) * γ₁ 1 0 = γ 1 0 ∧ γ₁ 1 1 = γ 1 1 := by
  rw [fullLevelDiagSubgroup, CongruenceSubgroup.mem_conjGL] at hγ
  obtain ⟨γ₁, hγ₁, hEq⟩ := hγ
  have hmul : (γ₁ : GL (Fin 2) ℝ) * (ModularForm.heckeDiagMatrix q : GL (Fin 2) ℝ) =
      (ModularForm.heckeDiagMatrix q : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) := by
    have hEq' : (γ₁ : GL (Fin 2) ℝ) =
        (ModularForm.heckeDiagMatrix q : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) *
          (ModularForm.heckeDiagMatrix q : GL (Fin 2) ℝ)⁻¹ := hEq
    rw [hEq']
    group
  have hmat : ((γ₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((ModularForm.heckeDiagMatrix q : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((ModularForm.heckeDiagMatrix q : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := congrArg (fun z : GL (Fin 2) ℝ => ((z : Matrix (Fin 2) (Fin 2) ℝ))) hmul
    simpa using h
  rw [val_coe_SL_eq, val_coe_SL_eq, ModularForm.val_heckeDiagMatrix (NeZero.ne q)] at hmat
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  refine ⟨γ₁, hγ₁, ?_, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun hmat 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h
    have hr : (γ₁ 0 0 : ℝ) = (γ 0 0 : ℝ) := by
      apply mul_left_cancel₀ (a := (q : ℝ)) hqR
      simpa [mul_comm] using h
    exact_mod_cast hr
  · have h := congrFun (congrFun hmat 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h
    exact_mod_cast h
  · have h := congrFun (congrFun hmat 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h
    have hr : (q : ℝ) * (γ₁ 1 0 : ℝ) = (γ 1 0 : ℝ) := by
      simpa [mul_comm] using h
    exact_mod_cast hr
  · have h := congrFun (congrFun hmat 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h
    exact_mod_cast h

/-- The diagonal conjugate of `Γ₁(M)` contains `T`. -/
theorem T_mem_fullLevelDiagSubgroup (M q : ℕ) [NeZero q] :
    ModularGroup.T ∈ fullLevelDiagSubgroup M q := by
  rw [fullLevelDiagSubgroup, CongruenceSubgroup.mem_conjGL]
  refine ⟨ModularGroup.T ^ (q : ℤ), ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem M]
    simp only [ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, Int.cast_zero, and_self]
  · rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_coe_SL_eq, val_coe_SL_eq,
      ModularForm.val_heckeDiagMatrix (NeZero.ne q), ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]

/-- The diagonal conjugate of `Γ₁(M)` contains `Γ(M q²)`. -/
theorem gamma_le_fullLevelDiagSubgroup (M q : ℕ) [NeZero M] [NeZero q] :
    CongruenceSubgroup.Gamma (M * q ^ 2) ≤ fullLevelDiagSubgroup M q := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  obtain ⟨h00z, h01z, h10z, h11z⟩ := hγ
  rw [fullLevelDiagSubgroup, CongruenceSubgroup.mem_conjGL]
  have hdvd : ((M * q ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (M * q ^ 2)).mp ?_
    · exact h
    · simpa using h10z
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq : (q : ℤ) ∣ γ 1 0 := by
    have hqcast : (q : ℤ) ∣ ((M * q ^ 2 : ℕ) : ℤ) := by
      push_cast
      exact ⟨(M : ℤ) * q, by ring⟩
    exact hqcast.trans hdvd
  let c : ℤ := γ 1 0 / (q : ℤ)
  have hc : (q : ℤ) * c = γ 1 0 := Int.mul_ediv_cancel' hq
  have hdet : (γ 0 0 * γ 1 1 - (q : ℤ) * γ 0 1 * c) = 1 := by
    have hdetγ := Matrix.det_fin_two γ.1
    rw [γ.2] at hdetγ
    rw [← hc] at hdetγ
    linarith
  let γ₁ : SL(2, ℤ) := ⟨!![γ 0 0, (q : ℤ) * γ 0 1; c, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    exact hdet⟩
  have hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma1 M := by
    rw [CongruenceSubgroup.Gamma1_mem M]
    have h00m : ((γ 0 0 : ℤ) : ZMod M) = 1 := by
      have h := congrArg (ZMod.castHom (Nat.dvd_mul_right M (q ^ 2)) (ZMod M)) h00z
      rw [map_one] at h
      simpa using h
    have h11m : ((γ 1 1 : ℤ) : ZMod M) = 1 := by
      have h := congrArg (ZMod.castHom (Nat.dvd_mul_right M (q ^ 2)) (ZMod M)) h11z
      rw [map_one] at h
      simpa using h
    have hcm : (c : ZMod M) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨q * t, ?_⟩
      apply mul_left_cancel₀ hq0
      rw [hc, ht]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · change ((γ 0 0 : ℤ) : ZMod M) = 1
      exact h00m
    · change ((γ 1 1 : ℤ) : ZMod M) = 1
      exact h11m
    · change (c : ZMod M) = 0
      exact hcm
  refine ⟨γ₁, hγ₁, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_coe_SL_eq, val_coe_SL_eq,
    ModularForm.val_heckeDiagMatrix (NeZero.ne q)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [γ₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  all_goals try (rw [mul_comm]; exact_mod_cast hc)
  all_goals ring

/-- Entrywise description of the diagonal conjugate: it is the intersection
`Γ₁(M) ⊓ Γ₀(M q)`. -/
theorem fullLevelDiagSubgroup_eq_inf (M q : ℕ) [NeZero M] [NeZero q] :
    fullLevelDiagSubgroup M q =
      CongruenceSubgroup.Gamma1 M ⊓ CongruenceSubgroup.Gamma0 (M * q) := by
  ext γ
  constructor
  · intro hγ
    obtain ⟨γ₁, hγ₁, h00, h01, h10, h11⟩ := mem_conjGL_diag_entry hγ
    rw [Subgroup.mem_inf]
    constructor
    · rw [CongruenceSubgroup.Gamma1_mem]
      obtain ⟨h1, h2, h3⟩ := (CongruenceSubgroup.Gamma1_mem M γ₁).mp hγ₁
      refine ⟨?_, ?_, ?_⟩
      · rw [← h00]; exact h1
      · rw [← h11]; exact h2
      · have h := congrArg (fun z : ℤ => (z : ZMod M)) h10
        simp only [Int.cast_mul, Int.cast_natCast] at h
        rw [← h, h3, mul_zero]
    · rw [CongruenceSubgroup.Gamma0_mem]
      have hγ₁10 : ((γ₁ 1 0 : ℤ) : ZMod M) = 0 :=
        ((CongruenceSubgroup.Gamma1_mem M γ₁).mp hγ₁).2.2
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ₁ 1 0) M).mp hγ₁10
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨t, ?_⟩
      rw [← h10, ht]
      push_cast
      ring
  · intro hγ
    rw [Subgroup.mem_inf] at hγ
    obtain ⟨hγ1, hγ0⟩ := hγ
    rw [fullLevelDiagSubgroup, CongruenceSubgroup.mem_conjGL]
    have h1 := (CongruenceSubgroup.Gamma1_mem M γ).mp hγ1
    have h0 : ((γ 1 0 : ℤ) : ZMod (M * q)) = 0 :=
      (CongruenceSubgroup.Gamma0_mem (N := M * q)).mp hγ0
    have hdvd : ((M * q : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (M * q)).mp h0
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hdvdq : (q : ℤ) ∣ γ 1 0 := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨(M : ℤ) * t, ?_⟩
      rw [ht]
      push_cast
      ring
    let c : ℤ := γ 1 0 / (q : ℤ)
    have hc : (q : ℤ) * c = γ 1 0 := Int.mul_ediv_cancel' hdvdq
    have hcM : (M : ℤ) ∣ c := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hq0
      rw [hc, ht]
      push_cast
      ring
    let γ₁ : SL(2, ℤ) := ⟨!![γ 0 0, (q : ℤ) * γ 0 1; c, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdetγ := Matrix.det_fin_two γ.1
      rw [γ.2] at hdetγ
      rw [← hc] at hdetγ
      rw [show γ 0 0 * γ 1 1 - (q : ℤ) * γ 0 1 * c =
          γ 0 0 * γ 1 1 - γ 0 1 * ((q : ℤ) * c) by ring]
      exact hdetγ.symm⟩
    have hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma1 M := by
      rw [CongruenceSubgroup.Gamma1_mem]
      refine ⟨?_, ?_, ?_⟩
      · change ((γ 0 0 : ℤ) : ZMod M) = 1
        exact h1.1
      · change ((γ 1 1 : ℤ) : ZMod M) = 1
        exact h1.2.1
      · change (c : ZMod M) = 0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c M).mpr hcM
    refine ⟨γ₁, hγ₁, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_coe_SL_eq, val_coe_SL_eq,
      ModularForm.val_heckeDiagMatrix (NeZero.ne q)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    all_goals try (rw [mul_comm]; exact_mod_cast hc)
    all_goals ring

/-- `q ↦ q ^ q` maps the rational `q`-expansion function field of `Γ₁(M)` into that of
`conjGL Γ₁(M) (diag q)`. -/
theorem qExpand_mem_qExpFunctionFieldC_Gamma1 (M q : ℕ) [NeZero M] [NeZero q]
    {x : LaurentSeries ℚ}
    (hx : x ∈ ModularCurve.qExpFunctionFieldC ℚ (CongruenceSubgroup.Gamma1 M)) :
    ModularCurve.qExpand ℚ q x ∈ ModularCurve.qExpFunctionFieldC ℚ
      (fullLevelDiagSubgroup M q) := by
  have hsubset : ModularCurve.qExpand ℚ q ''
      ModularCurve.intFormRatiosC ℚ (CongruenceSubgroup.Gamma1 M) ⊆
      ModularCurve.intFormRatiosC ℚ (fullLevelDiagSubgroup M q) :=
    ModularCurve.qExpand_image_intFormRatiosC_subset ℚ (T_mem_Gamma1_local M) q
      (fun _ hγ => mem_conjGL_diag_entry hγ)
  have hle : (ModularCurve.qExpFunctionFieldC ℚ (CongruenceSubgroup.Gamma1 M)).map
      (ModularCurve.qExpandAlg ℚ q) ≤
      ModularCurve.qExpFunctionFieldC ℚ (fullLevelDiagSubgroup M q) := by
    rw [ModularCurve.qExpFunctionFieldC, IntermediateField.adjoin_map,
      IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact ModularCurve.intFormRatiosC_subset ℚ (fullLevelDiagSubgroup M q)
      (hsubset ⟨y, hy, rfl⟩)
  exact hle ⟨x, hx, rfl⟩

theorem qExpand_mem_xHFunctionField (M q : ℕ) [NeZero M] [NeZero q]
    {x : LaurentSeries ℚ} (hx : x ∈ xHFunctionField M ⊥) :
    ModularCurve.qExpand ℚ q x ∈ ModularCurve.qExpFunctionFieldC ℚ
      (fullLevelDiagSubgroup M q) := by
  have hx' : x ∈ ModularCurve.qExpFunctionFieldC ℚ (CongruenceSubgroup.Gamma1 M) := by
    change x ∈ ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M ⊥) at hx
    rwa [CohCarrier.GammaH_bot M] at hx
  exact qExpand_mem_qExpFunctionFieldC_Gamma1 M q hx'

/-- The base-changed `q ↦ q ^ q` map `X₁(M) → X(conjGL Γ₁(M) (diag q))`. -/
noncomputable def fullLevelDiagBase (M q : ℕ) [NeZero M] [NeZero q] :
    XH M ⊥ →ₐ[ℂ]
      ModularCurve.laurentBaseChange ℂ
        (ModularCurve.qExpFunctionFieldC ℚ (fullLevelDiagSubgroup M q)) where
  toFun x :=
    ⟨ModularCurve.qExpand ℂ q (x : LaurentSeries ℂ),
      ModularCurve.qExpand_mem_laurentBaseChange q
        (fun y hy => qExpand_mem_xHFunctionField M q hy) x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' a := Subtype.ext <| by
    show ModularCurve.qExpand ℂ q (algebraMap ℂ (LaurentSeries ℂ) a) =
      algebraMap ℂ (LaurentSeries ℂ) a
    rw [ModularCurve.algebraMap_laurentSeries_eq_single,
      ModularCurve.qExpand_single, mul_zero]

@[simp] theorem coe_fullLevelDiagBase (M q : ℕ) [NeZero M] [NeZero q]
    (x : XH M ⊥) :
    ((fullLevelDiagBase M q x :
        ModularCurve.laurentBaseChange ℂ
          (ModularCurve.qExpFunctionFieldC ℚ (fullLevelDiagSubgroup M q))) :
      LaurentSeries ℂ) =
      ModularCurve.qExpand ℂ q (x : LaurentSeries ℂ) :=
  rfl

theorem fullLevelDiagHom_exists_N (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) :
    ∃ Ψ : XH M ⊥ →ₐ[ℂ] XN N,
      ∀ u : XH M ⊥,
        qExpXN N (Ψ u) =
          ModularCurve.qExpand ℂ N
            (ModularCurve.qExpand ℂ q (u : LaurentSeries ℂ)) := by
  have hΓ : CongruenceSubgroup.Gamma N ≤ fullLevelDiagSubgroup M q := by
    rw [hN]
    exact gamma_le_fullLevelDiagSubgroup M q
  obtain ⟨Ψ, hΨ⟩ :=
    ModularCurve.LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand
      N (XN N) (deckHomXN N) (deckHomXN_ker N) (deckHomXN_fixedField N)
      (qExpXN N) (qExpXN_jGen N)
      (fullLevelDiagSubgroup M q) hΓ (T_mem_fullLevelDiagSubgroup M q)
  refine ⟨Ψ.comp (fullLevelDiagBase M q), fun u => ?_⟩
  rw [AlgHom.comp_apply, hΨ (fullLevelDiagBase M q u), coe_fullLevelDiagBase]

/-- The diagonal Hecke map `X₁(M) → X(N)` for `N = M q²`, with `q`-expansion `q ↦ q ^ N`
after the `q ↦ q ^ q` rescaling. -/
noncomputable def fullLevelDiagHom (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) : XH M ⊥ →ₐ[ℂ] XN N :=
  Classical.choose (fullLevelDiagHom_exists_N M q N hN)

/-- The defining `q`-expansion formula of `fullLevelDiagHom`. -/
theorem qExpXN_fullLevelDiagHom (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) (u : XH M ⊥) :
    qExpXN N (fullLevelDiagHom M q N hN u) =
      ModularCurve.qExpand ℂ N
        (ModularCurve.qExpand ℂ q (u : LaurentSeries ℂ)) :=
  Classical.choose_spec (fullLevelDiagHom_exists_N M q N hN) u

theorem fullLevelDiagHom_finite (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) :
    AlgebraicCurve.FiniteAlong ℂ (fullLevelDiagHom M q N hN) :=
  finiteAlong_of_exists
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XN N))
    ((IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)).imp
      fun _ hx => hx.1)
    (fullLevelDiagHom M q N hN)

theorem fullLevelDiagHom_integral (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) :
    (fullLevelDiagHom M q N hN).toRingHom.IsIntegral :=
  isIntegral_of_finiteAlong (fullLevelDiagHom M q N hN)
    (fullLevelDiagHom_finite M q N hN)

/-- Pullback of first-kind differentials along the diagonal Hecke map `X₁(M) → X(N)` for
`N = M q²`. -/
noncomputable def fullLevelDiagPullback (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) :
    FirstKind (XH M ⊥) →ₗ[ℂ] FirstKind (XN N) :=
  ((Differential.pullbackAlong (fullLevelDiagHom M q N hN)).comp
      (regularDifferentials ℂ (XH M ⊥)).subtype).codRestrict
    (regularDifferentials ℂ (XN N))
    (fun η =>
      Differential.CorrespondenceRegular.pullbackAlong_mem
        (fullLevelDiagHom M q N hN)
        (fullLevelDiagHom_integral M q N hN)
        (fullLevelDiagHom_finite M q N hN)
        (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)) η.2)

@[simp] theorem coe_fullLevelDiagPullback (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N]
    (hN : N = M * q ^ 2) (η : FirstKind (XH M ⊥)) :
    ((fullLevelDiagPullback M q N hN η : FirstKind (XN N)) : Ω[XN N⁄ℂ]) =
      Differential.pullbackAlong (fullLevelDiagHom M q N hN) (η : Ω[XH M ⊥⁄ℂ]) :=
  rfl

/-- The `q`-expansion of the diagonal Hecke pullback of a first-kind differential. -/
theorem qExpansionDiffAlong_fullLevelDiagPullback (M q N : ℕ)
    [NeZero M] [NeZero q] [NeZero N] (hN : N = M * q ^ 2)
    (η : FirstKind (XH M ⊥)) :
    ModularCurve.qExpansionDiffAlong (qExpXN N)
        ((fullLevelDiagPullback M q N hN η : FirstKind (XN N)) :
          Ω[XN N⁄ℂ]) =
      HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
        ModularCurve.qExpand ℂ N
          (ModularCurve.qExpand ℂ q
            (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥)
              (η : Ω[XH M ⊥⁄ℂ]))) := by
  let ψ := fullLevelDiagHom M q N hN
  let σ : XN N →ₐ[ℂ] LaurentSeries ℂ := qExpXN N
  let d : Ω[XH M ⊥⁄ℂ] →ₗ[ℂ] LaurentSeries ℂ :=
    (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥)).restrictScalars ℂ
  let φ : Ω[XH M ⊥⁄ℂ] →ₗ[ℂ] LaurentSeries ℂ :=
    { toFun := fun η =>
        HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
          ModularCurve.qExpand ℂ N
            (ModularCurve.qExpand ℂ q (d η))
      map_add' := by
        intro a b
        simp only [map_add, mul_add]
      map_smul' := by
        intro c a
        rw [map_smul d c a]
        change HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
            ModularCurve.qExpand ℂ N
              (ModularCurve.qExpand ℂ q (c • d a)) =
          c • (HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
            ModularCurve.qExpand ℂ N
              (ModularCurve.qExpand ℂ q (d a)))
        have hq : ModularCurve.qExpand ℂ q (c • d a) =
            c • ModularCurve.qExpand ℂ q (d a) := by
          rw [← HahnSeries.C_mul_eq_smul (r := c) (x := d a)]
          rw [map_mul, ModularCurve.qExpand_C, HahnSeries.C_mul_eq_smul]
        rw [hq, ← HahnSeries.C_mul_eq_smul (r := c)
          (x := ModularCurve.qExpand ℂ q (d a)), map_mul, ModularCurve.qExpand_C,
          ← HahnSeries.C_mul_eq_smul (r := c)
            (x := HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
              ModularCurve.qExpand ℂ N (ModularCurve.qExpand ℂ q (d a)))]
        ring }
  have hφ : ModularCurve.IsQExpansionDiffAlong (σ.comp ψ) φ := by
    constructor
    · intro x
      change HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
          ModularCurve.qExpand ℂ N
            (ModularCurve.qExpand ℂ q
              (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥)
                (KaehlerDifferential.D ℂ (XH M ⊥) x))) =
        ModularCurve.thetaL ℂ (σ (ψ x))
      rw [ModularCurve.diffQExp_D]
      calc
        HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
            ModularCurve.qExpand ℂ N
              (ModularCurve.qExpand ℂ q
                (ModularCurve.qEuler ℂ (x : LaurentSeries ℂ))) =
          HahnSeries.C (N : ℂ) *
            ModularCurve.qExpand ℂ N
              (HahnSeries.C (q : ℂ) *
                ModularCurve.qExpand ℂ q
                  (ModularCurve.qEuler ℂ (x : LaurentSeries ℂ))) := by
            rw [map_mul, ModularCurve.qExpand_C]
            ring
        _ = HahnSeries.C (N : ℂ) *
            ModularCurve.qExpand ℂ N
              (ModularCurve.qEuler ℂ
                (ModularCurve.qExpand ℂ q (x : LaurentSeries ℂ))) := by
            rw [← ModularCurve.qEuler_qExpand]
        _ = ModularCurve.qEuler ℂ
            (ModularCurve.qExpand ℂ N
              (ModularCurve.qExpand ℂ q (x : LaurentSeries ℂ))) := by
            rw [← ModularCurve.qEuler_qExpand]
        _ = ModularCurve.thetaL ℂ
            (ModularCurve.qExpand ℂ N
              (ModularCurve.qExpand ℂ q (x : LaurentSeries ℂ))) := by
            rw [ModularCurve.qEuler_eq_thetaL]
        _ = ModularCurve.thetaL ℂ (σ (ψ x)) := by
            rw [qExpXN_fullLevelDiagHom]
    · intro f η
      change HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
          ModularCurve.qExpand ℂ N
            (ModularCurve.qExpand ℂ q
              (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) (f • η))) =
        σ (ψ f) * (HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
          ModularCurve.qExpand ℂ N
            (ModularCurve.qExpand ℂ q
              (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) η)))
      rw [ModularCurve.diffQExp_smul]
      change HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
          ModularCurve.qExpand ℂ N
            (ModularCurve.qExpand ℂ q
              ((f : LaurentSeries ℂ) *
                ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) η)) =
        qExpXN N (fullLevelDiagHom M q N hN f) *
          (HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
            ModularCurve.qExpand ℂ N
              (ModularCurve.qExpand ℂ q
                (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) η)))
      rw [qExpXN_fullLevelDiagHom, map_mul, map_mul]
      ring
  have hEq : φ = ModularCurve.qExpansionDiffAlong (σ.comp ψ) :=
    ModularCurve.eq_qExpansionDiffAlong_of_isQExpansionDiffAlong (σ.comp ψ) hφ
  calc
    ModularCurve.qExpansionDiffAlong (qExpXN N)
        ((fullLevelDiagPullback M q N hN η : FirstKind (XN N)) :
          Ω[XN N⁄ℂ]) =
      (ModularCurve.qExpansionDiffAlong (qExpXN N)).comp
        (Differential.pullbackAlong ψ) η := by
        rw [coe_fullLevelDiagPullback]
        rfl
    _ = ModularCurve.qExpansionDiffAlong (σ.comp ψ) η := by
        rw [← qExpansionDiffAlong_comp_pullback ψ σ]
    _ = φ η := by rw [hEq]
    _ = HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
        ModularCurve.qExpand ℂ N
          (ModularCurve.qExpand ℂ q
            (ModularCurve.diffQExp (CuspFormFirstKind.FX M ⊥) (η : Ω[XH M ⊥⁄ℂ]))) := rfl

/-- The `q`-expansion formula for the diagonal Hecke pullback of the `Γ_H(M, ⊥)`-dictionary
differential attached to `f ∈ S₂(Γ_H(M, ⊥))`. -/
theorem qExpansionDiffAlong_fullLevelDiagPullback_cuspFormFirstKindEquiv
    (M q N : ℕ) [NeZero M] [NeZero q] [NeZero N] (hN : N = M * q ^ 2)
    (f : CuspForm (CohCarrier.GammaH M ⊥) 2) :
    ModularCurve.qExpansionDiffAlong (qExpXN N)
        ((fullLevelDiagPullback M q N hN
          (CuspFormFirstKind.cuspFormFirstKindEquiv M ⊥ f) :
            FirstKind (XN N)) : Ω[XN N⁄ℂ]) =
      HahnSeries.C (N : ℂ) * HahnSeries.C (q : ℂ) *
        ModularCurve.qExpand ℂ N
          (ModularCurve.qExpand ℂ q
            (HahnSeries.ofPowerSeries ℤ ℂ
              (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)))) := by
  rw [qExpansionDiffAlong_fullLevelDiagPullback]
  rw [CuspFormFirstKind.cuspFormFirstKindEquiv_diffQExp]

end ModularCurve.FullLevel

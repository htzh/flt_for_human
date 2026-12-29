/-
The `q`-expansion of a Kähler differential along a place extension.  This is the
`QExpansionDiff` half of the pin's `Definitions/Def_ModularCurve_QExpansionDiff.lean`
(pinned `aa2d8b3`); the file's `Theta` half (`thetaL`, `thetaL_apply`) is homed in
`ModularCurve/Period/QExpansionDerivative.lean`, and its `TraceDiff` half in
`AlgebraicCurve/Differential/TraceDiff.lean`.  Statements are transcribed verbatim.

References (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_QExpansionDiff.lean>

spec-pin: Definitions/Def_ModularCurve_QExpansionDiff.lean
spec-pin: Theorems/Thm_ModularCurve_eq_qExpansionDiffAlong_of_isQExpansionDiffAlong.lean
spec-pin: P2M/Sol/S_ModularCurve_eq_qExpansionDiffAlong_of_isQExpansionDiffAlong.lean   -- comparable copy
spec-pin: Theorems/Thm_ModularCurve_qExpansionDiffAlong_val_eq_diffQExp.lean
spec-pin: P2M/Sol/S_ModularCurve_qExpansionDiffAlong_val_eq_diffQExp.lean
-/
module

public import FLTForHuman.ModularCurve.Period.QExpansionDerivative
public import FLTForHuman.Modular.Series.QExpCalculus
public import FLTForHuman.ModularCurve.Period.ThetaMul
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ModularCurve

section QExpansionDiff

variable {K F L : Type*} [Field K] [Field F] [Algebra K F] [Field L] [Algebra K L]

def IsQExpansionDiffAlong (σ : F →ₐ[K] LaurentSeries L) (φ : Ω[F⁄K] →ₗ[K] LaurentSeries L) :
    Prop :=
  (∀ x : F, φ (KaehlerDifferential.D K F x) = thetaL L (σ x)) ∧
    ∀ (f : F) (ω : Ω[F⁄K]), φ (f • ω) = σ f * φ ω

open scoped Classical in

def qExpansionDiffAlong (σ : F →ₐ[K] LaurentSeries L) : Ω[F⁄K] →ₗ[K] LaurentSeries L :=
  if h : ∃ φ : Ω[F⁄K] →ₗ[K] LaurentSeries L, IsQExpansionDiffAlong σ φ then h.choose else 0

/-! ### The canonicity of the `q`-expansion differential

`qExpansionDiffAlong` is a `Classical.choose`, so the content of the leaf row is
that a `K`-linear map agreeing with `θ` on exact differentials and satisfying the
Leibniz rule is *uniquely* determined: the `S_` copy's
`isQExpansionDiffAlong_unique` over the existence construction
`exists_isQExpansionDiffAlong`. -/

/-- `θ = q d/dq` is a derivation on `LaurentSeries L`.  The `S_` copy's
`thetaL_mul`, read off the port's `ModularCurve.theta_mul`. -/
theorem thetaL_mul {L : Type*} [Field L] (f g : LaurentSeries L) :
    thetaL L (f * g) = thetaL L f * g + f * thetaL L g := by
  rw [thetaL_apply, thetaL_apply, thetaL_apply, theta_mul]
  ring

theorem algebraMap_laurentSeries_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (k : K) (x : LaurentSeries L) :
    algebraMap K (LaurentSeries L) k * x = k • x := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, algebraMap_smul]

theorem exists_isQExpansionDiffAlong {K F L : Type*} [Field K] [Field F] [Algebra K F]
    [Field L] [Algebra K L] (σ : F →ₐ[K] LaurentSeries L) :
    ∃ φ : Ω[F⁄K] →ₗ[K] LaurentSeries L, IsQExpansionDiffAlong σ φ := by
  let instF : Module F (LaurentSeries L) :=
    Module.compHom (LaurentSeries L) (σ : F →+* LaurentSeries L)
  have : IsScalarTower K F (LaurentSeries L) :=
    ⟨fun k f x => by
      change σ (k • f) * x = k • (σ f * x)
      rw [Algebra.smul_def k f, map_mul, σ.commutes, mul_assoc, algebraMap_laurentSeries_mul]⟩
  let d₀ : F →ₗ[K] LaurentSeries L :=
    { toFun := fun f => thetaL L (σ f)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun k f => by
        rw [RingHom.id_apply, Algebra.smul_def k f, map_mul, σ.commutes,
          algebraMap_laurentSeries_mul, ← algebraMap_smul (A := L) k (σ f),
          ← algebraMap_smul (A := L) k (thetaL L (σ f)), map_smul] }
  let d : Derivation K F (LaurentSeries L) :=
    Derivation.mk' d₀ fun a b => by
      change thetaL L (σ (a * b)) = σ a * thetaL L (σ b) + σ b * thetaL L (σ a)
      rw [map_mul, thetaL_mul, mul_comm (thetaL L (σ a)) (σ b), add_comm]
  refine ⟨{ toFun := d.liftKaehlerDifferential
            map_add' := fun ω₁ ω₂ => map_add _ ω₁ ω₂
            map_smul' := fun k ω => ?_ }, fun x => ?_, fun f ω => ?_⟩
  · rw [RingHom.id_apply, ← algebraMap_smul (A := F) k ω, map_smul]
    change σ (algebraMap K F k) * _ = _
    rw [σ.commutes, algebraMap_laurentSeries_mul]
  · exact d.liftKaehlerDifferential_comp_D x
  · change d.liftKaehlerDifferential (f • ω) = σ f * d.liftKaehlerDifferential ω
    rw [map_smul]
    rfl

theorem isQExpansionDiffAlong_qExpansionDiffAlong {K F L : Type*} [Field K] [Field F]
    [Algebra K F] [Field L] [Algebra K L] (σ : F →ₐ[K] LaurentSeries L) :
    IsQExpansionDiffAlong σ (qExpansionDiffAlong σ) := by
  unfold qExpansionDiffAlong
  rw [dite_eq_left (exists_isQExpansionDiffAlong σ)]
  exact (exists_isQExpansionDiffAlong σ).choose_spec

theorem isQExpansionDiffAlong_unique {K F L : Type*} [Field K] [Field F] [Algebra K F]
    [Field L] [Algebra K L] (σ : F →ₐ[K] LaurentSeries L)
    {φ ψ : Ω[F⁄K] →ₗ[K] LaurentSeries L} (hφ : IsQExpansionDiffAlong σ φ)
    (hψ : IsQExpansionDiffAlong σ ψ) : φ = ψ := by
  apply LinearMap.ext
  intro ω
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D K F)) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [hφ.1, hψ.1]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | smul f _ _ h => rw [hφ.2, hψ.2, h]

/-- **The `q`-expansion differential is canonical.** A `K`-linear map
`Ω[F⁄K] →ₗ[K] LaurentSeries L` that agrees with `θ` on exact differentials and
satisfies the Leibniz rule is `qExpansionDiffAlong σ`. -/
theorem eq_qExpansionDiffAlong_of_isQExpansionDiffAlong {K F L : Type*} [Field K] [Field F]
    [Algebra K F] [Field L] [Algebra K L] (σ : F →ₐ[K] LaurentSeries L)
    {φ : Ω[F⁄K] →ₗ[K] LaurentSeries L} (hφ : IsQExpansionDiffAlong σ φ) :
    φ = qExpansionDiffAlong σ :=
  isQExpansionDiffAlong_unique σ hφ (isQExpansionDiffAlong_qExpansionDiffAlong σ)

end QExpansionDiff

/-- **Base change of the `q`-expansion differential along a function-field base change.**
If `algebraMap F₁ F₂` is the coefficient map of `algebraMap K L` on Laurent series, then
`diffQExp` commutes with the Kähler base-change map. -/
theorem diffQExp_map_baseChange
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F₁ : IntermediateField K (LaurentSeries K))
    (F₂ : IntermediateField L (LaurentSeries L))
    [Algebra K F₂] [Algebra F₁ F₂]
    [IsScalarTower K F₁ F₂] [IsScalarTower K L F₂] [SMulCommClass L F₁ F₂]
    (hι : ∀ x : F₁, ((algebraMap F₁ F₂ x : F₂) : LaurentSeries L) =
      coeffMap (algebraMap K L) (x : LaurentSeries K))
    (ω : Ω[F₁⁄K]) :
    diffQExp F₂ (KaehlerDifferential.map K L F₁ F₂ ω) =
      coeffMap (algebraMap K L) (diffQExp F₁ ω) := by
  have hspan : ω ∈ Submodule.span F₁ (Set.range (KaehlerDifferential.D K F₁)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨y, rfl⟩
      rw [KaehlerDifferential.map_D, diffQExp_D, diffQExp_D, hι y]
      exact (coeffMap_qEuler (algebraMap K L) (y : LaurentSeries K)).symm
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul f a _ ha =>
      rw [LinearMap.map_smul]
      rw [← IsScalarTower.algebraMap_smul (R := F₁) (A := F₂) f]
      rw [diffQExp_smul F₂ (algebraMap F₁ F₂ f)
          (KaehlerDifferential.map K L F₁ F₂ a),
        diffQExp_smul F₁ f a, map_mul, ha, hι f]

/-! ### The `q`-expansion differential along a place extension

The pin's `S_` copy
(`https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_qExpansionDiffAlong_val_eq_diffQExp.lean`,
62 ln) is the *uniqueness* half of this file's leaf row: `diffQExp F`, read as an
`L`-linear map by restricting its scalars along `L → F`, satisfies
`IsQExpansionDiffAlong F.val`, so the pin's `eq_qExpansionDiffAlong_of_isQExpansionDiffAlong`
identifies it with the `Classical.choose` `qExpansionDiffAlong F.val`.

The `S_` file states the engine's two lemmas as `private`; they stay `private` here.  Its
two `…Bar` specialisations (`qExpansionDiffAlong_val_eq_diffQExpBar`,
`restrictScalars_diffQExpBar_eq_qExpansionDiffAlong`) are `private` and have no consumer
in the port — the bar-level `diffQExpBar` already carries the same content as an
`abbrev` — so they are not transcribed. -/

/-- `θ = q d/dq` as a derivation is the pin's `qEuler`. -/
theorem qEuler_eq_thetaL {L : Type*} [Field L] (f : LaurentSeries L) :
    qEuler L f = thetaL L f := by
  ext n
  rw [qEuler_coeff, thetaL_apply, theta_coeff, zsmul_eq_mul]

/-- `diffQExp F`, its scalars restricted along `L → F`, is the pin's comparison map. -/
theorem isQExpansionDiffAlong_restrictScalars {L : Type*} [Field L]
    (F : IntermediateField L (LaurentSeries L)) :
    IsQExpansionDiffAlong F.val ((diffQExp F).restrictScalars L) := by
  refine ⟨fun x => ?_, fun f ω => ?_⟩
  · show diffQExp F (KaehlerDifferential.D L F x) = thetaL L (F.val x)
    rw [diffQExp_D, qEuler_eq_thetaL]
    rfl
  · exact (diffQExp F).map_smul f ω

/-- **The `q`-expansion differential along `F.val` is `diffQExp`.** -/
theorem qExpansionDiffAlong_val_eq_diffQExp {L : Type*} [Field L]
    (F : IntermediateField L (LaurentSeries L)) (ω : Ω[F⁄L]) :
    qExpansionDiffAlong F.val ω = diffQExp F ω := by
  have h := eq_qExpansionDiffAlong_of_isQExpansionDiffAlong F.val
    (isQExpansionDiffAlong_restrictScalars F)
  exact (DFunLike.congr_fun h ω).symm

end ModularCurve

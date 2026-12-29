/-
The algebraic `X_H(M)` Abel–Jacobi quotient: `J_H(M)` embeds Hecke-equivariantly
into the dual of `S₂(Γ_H(M))` modulo the period lattice, with all torsion in the
range.

This is the pin's `P2M/Sol/S_ModularCurve_exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf.lean`
(302 lines, pinned `aa2d8b3`), assembled from the already-ported pieces:

* `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_pic0_complex`
  (`ModularCurve/XH/JHDescent.lean`): `J_H(M) ↪ Pic⁰(ℂ ⊗_{ℚ} F_0)` with torsion range;
* `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`
  (`ModularCurve/Period/ModularUniformization.lean`): the complex `Pic⁰` Abel–Jacobi
  presentation intertwining `T_ℓ`, `U_q`, diamonds and conjugation;
* `CuspForm.exists_apply_eq_conj_apply_J_smul_of_forall_jConjSL_mem` and
  `CohCarrier.EichlerShimuraGammaH.periodOf_jConj` (`ModularForms/ConjInvolution.lean`):
  the `J`-conjugate partner on the dual of cusp forms and the resulting stability of the
  period lattice under the partner involution (`partner_mem` below);
* `ModularCurve.heckeInputsHAlong` (`ModularCurve/XH/HeckeInputs.lean`) and the
  bundle `ModularCurve.HeckeDiamondInputsHAll` (`ModularCurve/XH/Operators.lean`).

The pin's `ConjSide` and `Generators` helper blocks are kept `private`; only the headline
is public.

spec-pin: Theorems/Thm_ModularCurve_exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf.lean
spec-pin: P2M/Sol/S_ModularCurve_exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf.lean
-/
module

public import FLTForHuman.ModularCurve.XH.JHDescent
public import FLTForHuman.ModularCurve.Period.ModularUniformization
public import FLTForHuman.ModularForms.ConjInvolution
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import FLTForHuman.ModularCurve.XH.Operators
public import FLTForHuman.ModularForms.Defs.GammaHHecke
public import FLTForHuman.ModularCurve.XH.HeckeInputs

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups ModularForm ComplexConjugate

namespace ModularCurve

open AlgebraicCurve

namespace JHPeriodLattice

open CohCarrier UpperHalfPlane Matrix.SpecialLinearGroup AlgebraicCurve

private abbrev Lat (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Submodule ℤ (Module.Dual ℂ (CuspForm (GammaH M H) 2)) :=
  periodLatticeOf (GammaH M H)

/-! ## The conjugate cusp form and the partner involution on the dual -/

private def conjF (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : CuspForm (GammaH M H) 2) : CuspForm (GammaH M H) 2 :=
  CuspForm.ConjInvolution.conjOf (GammaH M H)
    (fun _γ hγ => CohCarrier.jConjSL_mem_GammaH M H hγ) f

private theorem conjF_apply (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : CuspForm (GammaH M H) 2) (τ : ℍ) :
    conjF M H f τ = conj (f (UpperHalfPlane.J • τ)) :=
  CuspForm.ConjInvolution.conjOf_apply (GammaH M H)
    (fun _γ hγ => CohCarrier.jConjSL_mem_GammaH M H hγ) f τ

private theorem conjF_add (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f g : CuspForm (GammaH M H) 2) :
    conjF M H (f + g) = conjF M H f + conjF M H g :=
  CuspForm.ext fun τ => by
    simp only [conjF_apply, add_apply, map_add]

private theorem conjF_smul (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (a : ℂ) (f : CuspForm (GammaH M H) 2) :
    conjF M H (a • f) = conj a • conjF M H f :=
  CuspForm.ext fun τ => by
    rw [conjF_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, map_mul, conjF_apply]

private def Rdual (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (φ : Module.Dual ℂ (CuspForm (GammaH M H) 2)) :
    Module.Dual ℂ (CuspForm (GammaH M H) 2) where
  toFun f := -conj (φ (conjF M H f))
  map_add' f g := by rw [conjF_add, map_add, map_add, neg_add]
  map_smul' a f := by
    show -conj (φ (conjF M H (a • f))) = a • (-conj (φ (conjF M H f)))
    rw [conjF_smul, LinearMap.map_smul, smul_eq_mul, map_mul, Complex.conj_conj,
      smul_eq_mul, mul_neg]

private theorem Rdual_apply (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (φ : Module.Dual ℂ (CuspForm (GammaH M H) 2)) (f : CuspForm (GammaH M H) 2) :
    Rdual M H φ f = -conj (φ (conjF M H f)) := rfl

private def R (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Module.Dual ℂ (CuspForm (GammaH M H) 2) →+
      Module.Dual ℂ (CuspForm (GammaH M H) 2) where
  toFun := Rdual M H
  map_zero' := LinearMap.ext fun f => by
    rw [Rdual_apply, LinearMap.zero_apply, map_zero, neg_zero, LinearMap.zero_apply]
  map_add' φ ψ := LinearMap.ext fun f => by
    simp only [Rdual_apply, LinearMap.add_apply, map_add, neg_add]

private theorem R_apply_apply (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (φ : Module.Dual ℂ (CuspForm (GammaH M H) 2)) (f : CuspForm (GammaH M H) 2) :
    R M H φ f = -conj (φ (conjF M H f)) := rfl

private theorem eq_R_of_pairing (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (φ φ' : Module.Dual ℂ (CuspForm (GammaH M H) 2))
    (hpair : ∀ f g : CuspForm (GammaH M H) 2,
      (∀ τ : ℍ, g τ = conj (f (UpperHalfPlane.J • τ))) → φ' g = -conj (φ f)) :
    φ' = R M H φ :=
  LinearMap.ext fun g => by
    rw [R_apply_apply]
    refine hpair (conjF M H g) g fun τ => ?_
    rw [conjF_apply, Complex.conj_conj,
      ModularCurve.PlaceDictionaryAction.ConjPlaceTransport.J_smul_J_smul]

private theorem R_periodOf (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (δ : ↥(GammaH M H)) :
    R M H (periodOf (GammaH M H) δ) = periodOf (GammaH M H) (jConjGammaH M H δ) := by
  refine LinearMap.ext fun f => ?_
  rw [R_apply_apply]
  exact (CohCarrier.EichlerShimuraGammaH.periodOf_jConj M H f (conjF M H f)
    (conjF_apply M H f) δ).symm

private theorem map_mem_of_forall (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {T : Module.Dual ℂ (CuspForm (GammaH M H) 2) →+
      Module.Dual ℂ (CuspForm (GammaH M H) 2)}
    (hT : ∀ δ : ↥(GammaH M H), T (periodOf (GammaH M H) δ) ∈ Lat M H) :
    ∀ v ∈ Lat M H, T v ∈ Lat M H := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ, rfl⟩ := hx
    exact hT δ
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul n x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ n hx

private theorem R_mem (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∀ v ∈ Lat M H, R M H v ∈ Lat M H :=
  map_mem_of_forall M H fun δ => by
    rw [R_periodOf]
    exact periodOf_mem_periodLatticeOf _ _

private theorem partner_mem (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (φ φ' : Module.Dual ℂ (CuspForm (GammaH M H) 2))
    (hpair : ∀ f g : CuspForm (GammaH M H) 2,
      (∀ τ : ℍ, g τ = conj (f (UpperHalfPlane.J • τ))) → φ' g = -conj (φ f))
    (hφ : φ ∈ Lat M H) : φ' ∈ Lat M H := by
  rw [eq_R_of_pairing M H φ φ' hpair]
  exact R_mem M H φ hφ

/-! ## Coefficient maps and the complex embedding -/

local notation "Qb" => AlgebraicClosure ℚ

private theorem complexEmbedding_comp_algebraMap :
    (complexEmbedding : Qb →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap ℚ Qb) = algebraMap ℚ ℂ :=
  complexEmbedding.comp_algebraMap

private theorem coeffMap_complexEmbedding_coeffEmb (z : LaurentSeries ℚ) :
    coeffMap (complexEmbedding : Qb →ₐ[ℚ] ℂ).toRingHom (coeffEmb Qb z) = coeffEmb ℂ z := by
  rw [coeffEmb, coeffEmb, coeffMap_coeffMap]
  exact coeffMap_congr complexEmbedding_comp_algebraMap z

private theorem coeffEmb_complex_eq (y : LaurentSeries ℚ) :
    coeffEmb ℂ y = coeffMap (algebraMap ℚ ℂ) y := rfl

/-! ## The Hecke-input bridge and the main assembly -/

private theorem hinC (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.HeckeInputsHAlong ℂ M H ℓ :=
  fun ℓ hℓ =>
    @ModularCurve.heckeInputsHAlong ℂ _ _ M _ H ℓ ⟨hℓ.ne_zero⟩

end JHPeriodLattice

open JHPeriodLattice

/-- **The algebraic `X_H(M)` Abel–Jacobi quotient.** For a congruence level `Γ_H(M)`,
`J_H(M)` injects Hecke-equivariantly into the dual of `S₂(Γ_H(M))` modulo the period
lattice, with all torsion in the range; the operators `T_ℓ` (`ℓ ∤ M`), `U_q` (`q ∣ M`)
and the diamonds `<d>` correspond to the dual maps on cusp forms.

This is the pin's
`ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf`. -/
theorem exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (hin : ModularCurve.HeckeDiamondInputsHAll M H)
    (hstT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstU : ∀ (q : ℕ), q.Prime → q ∣ M → ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeULinH 2 q).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstD : ∀ (d : (ZMod M)ˣ), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.diamondLinH 2 d).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) :
    ∃ u : ModularCurve.JH M H →+
        (Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) ⧸ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)),
      Function.Injective u ∧
      (∀ y, IsOfFinAddOrder y → y ∈ u.range) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (x : ModularCurve.JH M H)
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        u x = Submodule.Quotient.mk φ →
        u ((haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
            ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M H ℓ) x) =
          Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)) ∧
      (∀ (q : ℕ) (hq : q.Prime), q ∣ M → ∀ (x : ModularCurve.JH M H)
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        u x = Submodule.Quotient.mk φ →
        u ((haveI : NeZero q := ⟨hq.ne_zero⟩;
            ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M H q) x) =
          Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap φ)) ∧
      ∀ (d : (ZMod M)ˣ) (x : ModularCurve.JH M H) (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        u x = Submodule.Quotient.mk φ →
        u (ModularCurve.diamondHBar M H d x) =
          Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap φ) := by
  obtain ⟨φb, ι, hφb, hιinj, hιtors, hιT, hιg, hιext⟩ :=
    ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_pic0_complex M H

  obtain ⟨v, hvbij, hvT, hvU, hvD, -⟩ :=
    ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf M H
      (hinC M H) hstT hstU hstD (fun φ φ' hpair hφ => partner_mem M H φ φ' hpair hφ)
  refine ⟨v.comp ι, hvbij.1.comp hιinj, ?_, ?_, ?_, ?_⟩
  ·
    intro y hy
    obtain ⟨z, rfl⟩ := hvbij.2 y
    have hz : IsOfFinAddOrder z := by
      obtain ⟨n, hn, hny⟩ := hy.exists_nsmul_eq_zero
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hvbij.1 ?_⟩
      rw [map_nsmul, map_zero]
      exact hny
    obtain ⟨x, rfl⟩ := hιtors z hz
    exact ⟨x, rfl⟩
  ·
    intro ℓ hℓ hℓM x φ hx
    have key := @hιT ℓ ⟨hℓ.ne_zero⟩ (hin.1 ℓ hℓ) (hinC M H ℓ hℓ) x
    rw [AddMonoidHom.comp_apply] at hx ⊢
    rw [key]
    exact hvT ℓ hℓ hℓM (ι x) φ hx
  ·
    intro q hq hqM x φ hx
    have key := @hιT q ⟨hq.ne_zero⟩ (hin.1 q hq) (hinC M H q hq) x
    rw [AddMonoidHom.comp_apply] at hx ⊢
    rw [key]
    exact hvU q hq hqM (ι x) φ hx
  ·
    intro d x φ hx
    have hσd : IsDiamondAutHBar M H d (diamondAutHBar M H d) := hin.isDiamondAutHBar d
    obtain ⟨σ', hσ'⟩ := hιext (diamondAutHBar M H d)
    have hcompat : ∀ y : ↥(xHFunctionFieldBar M H),
        SemilinearAut.ofAlgAut σ' • φb y = φb (SemilinearAut.ofAlgAut (diamondAutHBar M H d) • y) :=
      fun y => by rw [SemilinearAut.ofAlgAut_smul, SemilinearAut.ofAlgAut_smul, hσ']
    rw [AddMonoidHom.comp_apply] at hx ⊢
    rw [diamondHBar_apply,
      hιg (SemilinearAut.ofAlgAut (diamondAutHBar M H d)) (SemilinearAut.ofAlgAut σ') hcompat x]
    refine hvD d σ' ?_ (ι x) φ hx

    intro k f g pf pg hf hg hg0 γ hγ hd
    obtain ⟨y, -, hyσ, hyq⟩ := hσd k f g pf pg hf hg hg0 γ hγ hd

    have heC : (⟨coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg),
          coeffEmb_mem_laurentBaseChange ℂ (div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :
          ↥(laurentBaseChange ℂ (xHFunctionField M H))) =
        φb ⟨coeffEmb (AlgebraicClosure ℚ) (intSeriesC ℚ pf / intSeriesC ℚ pg),
          coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
            (div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :=
      Subtype.ext (by rw [hφb]; exact (coeffMap_complexEmbedding_coeffEmb _).symm)
    have step : ((σ' ⟨coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg),
          coeffEmb_mem_laurentBaseChange ℂ (div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :
          ↥(laurentBaseChange ℂ (xHFunctionField M H))) : LaurentSeries ℂ) =
        coeffMap (algebraMap ℚ ℂ) y := by
      rw [heC, hσ', hφb, hyσ, coeffMap_complexEmbedding_coeffEmb]
      rfl
    rw [step]
    exact hyq

end ModularCurve

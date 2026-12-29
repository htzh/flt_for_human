/-
The Hecke-equivariant identification of the parabolic homomorphisms with the dual of the
`p`-adic Tate module of `J_H(M)`.

This transcribes the pin's
`P2M/Sol/S_ModularCurve_exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH.lean`
(`ModularCurve.exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH`).  The
construction is the `p`-adic dual of the `ℤ`-period pairing: over `ℤ`, the parabolic
homomorphisms are the dual of the period lattice; base change to `ℤ_[p]` and transport
along the Tate-module/period-lattice comparison `e` gives the map `Φ`, which is
Hecke-equivariant, surjective onto the dual, and injective on the parabolic
homomorphisms.

All pin helper blocks (`Stable`, `OpStable`, `Engine`) are kept `private`; only the
headline is public.

spec-pin: Theorems/Thm_ModularCurve_exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH.lean
spec-pin: P2M/Sol/S_ModularCurve_exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH.lean
-/
module

public import FLTForHuman.ModularCurve.Period.TatePeriodLatticeEquiv
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.Period.ParabolicHomsBasis
public import FLTForHuman.ModularCurve.XH.Operators
public import FLTForHuman.ModularCurve.XH.HeckeInputs
public import FLTForHuman.ModularForms.CohCarrier.Inst
public import FLTForHuman.ModularForms.CohCarrier.GammaHAlgebra
public import FLTForHuman.ModularForms.Defs.CohCarrierLevel
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.GroupTheory.ModularGroup.Parabolic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups TensorProduct

namespace ModularCurve

namespace ParabolicHomsDual

section Stable

open CohCarrier

variable (M : ℕ) (Hs : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] {A : Type*} [AddCommGroup A]

private theorem heckeT_apply_eq_sum (φ : H1 M Hs A) (u : ↥(GammaH M Hs))
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u)
      (↥(GammaH M Hs) ⧸ GammaHUpper M Hs ℓ)))] :
    heckeT M Hs ℓ A φ (Additive.ofMul u) =
      ∑ O : Quotient (MulAction.orbitRel (Subgroup.zpowers u)
          (↥(GammaH M Hs) ⧸ GammaHUpper M Hs ℓ)),
        φ (Additive.ofMul (conjL M Hs ℓ
          ⟨O.out.out⁻¹ * u ^ Function.minimalPeriod (u • ·) O.out * O.out.out,
            QuotientGroup.out_conj_pow_minimalPeriod_mem _ u O.out⟩)) := by
  change Multiplicative.toAdd (MonoidHom.transfer
    ((AddMonoidHom.toMultiplicativeRight φ).comp (conjL M Hs ℓ)) u) = _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, toAdd_prod]
  rfl

omit [NeZero ℓ] in
private theorem trace_conjUpperMat (X : SL(2, ℤ)) (hX : (ℓ : ℤ) ∣ X 0 1) :
    ((conjUpperMat ℓ X hX : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((X : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [conjUpperMat]

private theorem trace_sq_conj_pow (γ r : SL(2, ℤ)) (m : ℕ)
    (hγ : (((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 = 4) :
    (((r⁻¹ * γ ^ m * r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 = 4 := by
  obtain ⟨ε, δ, h, hε, rfl⟩ :=
    ModularGroup.exists_eq_conj_T_zpow_of_trace_sq_eq_four γ hγ
  have hu : ∀ n : ℕ, ((r⁻¹ * (δ * ModularGroup.T ^ h * δ⁻¹) ^ n * r : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
    intro n
    rw [conj_pow, ← zpow_natCast, ← _root_.zpow_mul,
      show r⁻¹ * (δ * ModularGroup.T ^ (h * (n : ℤ)) * δ⁻¹) * r =
        (r⁻¹ * δ) * (ModularGroup.T ^ (h * (n : ℤ)) * (r⁻¹ * δ)⁻¹) by group,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul,
      show ModularGroup.T ^ (h * (n : ℤ)) * (r⁻¹ * δ)⁻¹ * (r⁻¹ * δ) =
        ModularGroup.T ^ (h * (n : ℤ)) by group,
      ModularGroup.coe_T_zpow, Matrix.trace_fin_two_of]
    ring
  rcases hε with rfl | rfl
  · rw [one_mul, hu]; norm_num
  · rw [neg_one_mul, neg_pow]
    rcases neg_one_pow_eq_or SL(2, ℤ) m with h1 | h1
    · rw [h1, one_mul, hu]; norm_num
    · rw [h1, neg_one_mul, mul_neg, neg_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.trace_neg, neg_sq, hu]
      norm_num

private theorem heckeT_isParabolicHom (φ : H1 M Hs A)
    (hφ : ModularCurve.Period.IsParabolicHom (GammaH M Hs) φ) :
    ModularCurve.Period.IsParabolicHom (GammaH M Hs) (heckeT M Hs ℓ A φ) := by
  classical
  intro γ hγ
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers γ)
      (↥(GammaH M Hs) ⧸ GammaHUpper M Hs ℓ))) := Fintype.ofFinite _
  rw [heckeT_apply_eq_sum]
  refine Finset.sum_eq_zero fun O _ => hφ _ ?_
  set x : ↥(GammaHUpper M Hs ℓ) :=
    ⟨O.out.out⁻¹ * γ ^ Function.minimalPeriod (γ • ·) O.out * O.out.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem _ γ O.out⟩ with hxdef
  have hx : ((conjL M Hs ℓ x : ↥(GammaH M Hs)) : SL(2, ℤ)) =
      conjUpperMat ℓ ((x : ↥(GammaH M Hs)) : SL(2, ℤ)) (dvd_of_mem_GammaHUpper M Hs ℓ x) := rfl
  rw [hx, trace_conjUpperMat, hxdef]
  show ((((O.out.out⁻¹ * γ ^ Function.minimalPeriod (γ • ·) O.out * O.out.out : ↥(GammaH M Hs)) :
    SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 = 4
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
  exact trace_sq_conj_pow _ _ _ hγ

private theorem diamondRaw_isParabolicHom (σ : Gamma0 M) (φ : H1 M Hs A)
    (hφ : ModularCurve.Period.IsParabolicHom (GammaH M Hs) φ) :
    ModularCurve.Period.IsParabolicHom (GammaH M Hs) (diamondRaw M Hs A σ φ) := by
  intro γ hγ
  show φ (Additive.ofMul (conjHom M Hs σ γ)) = 0
  refine hφ _ ?_
  show ((((σ : SL(2, ℤ)) * (γ : SL(2, ℤ)) * (σ : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
    Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 = 4
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul,
    show (σ : SL(2, ℤ))⁻¹ * ((σ : SL(2, ℤ)) * (γ : SL(2, ℤ))) = γ by group]
  exact hγ

end Stable

section OpStable

open CohCarrier

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ) (𝒪 : Type) [CommRing 𝒪]

private theorem opFamily_mem_parabolicHoms (g : CohCarrier.Gen M S) (v : H1 M H 𝒪)
    (hv : v ∈ ModularCurve.Period.parabolicHoms 𝒪 (GammaH M H) 𝒪) :
    opFamily M H S 𝒪 g v ∈ ModularCurve.Period.parabolicHoms 𝒪 (GammaH M H) 𝒪 := by
  rw [ModularCurve.Period.mem_parabolicHoms_iff] at hv ⊢
  cases g with
  | T ℓ hℓ hℓS hℓM =>
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    show ModularCurve.Period.IsParabolicHom _ (heckeTL M H 𝒪 ℓ v)
    rw [heckeTL_apply]
    exact heckeT_isParabolicHom M H ℓ v hv
  | U q hq hqM =>
    have : NeZero q := ⟨hq.ne_zero⟩
    show ModularCurve.Period.IsParabolicHom _ (heckeTL M H 𝒪 q v)
    rw [heckeTL_apply]
    exact heckeT_isParabolicHom M H q v hv
  | dia d =>
    show ModularCurve.Period.IsParabolicHom _ (diamondL M H 𝒪 d v)
    exact diamondRaw_isParabolicHom M H _ v hv

end OpStable

section Engine

variable (p : ℕ) [Fact p.Prime]
variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (per : Γ → Λ)
variable (EV : ModularCurve.Period.parabolicHoms ℤ Γ ℤ ≃ₗ[ℤ] Module.Dual ℤ Λ)

def EvalCompatible : Prop :=
  ∀ (ψ : ModularCurve.Period.parabolicHoms ℤ Γ ℤ) (δ : Γ),
    EV ψ (per δ) = (ψ : Additive Γ →+ ℤ) (Additive.ofMul δ)

abbrev integralParabolicHoms : Submodule ℤ (Additive Γ →+ ℤ) :=
  ModularCurve.Period.parabolicHoms ℤ Γ ℤ

abbrev padicParabolicHoms : Submodule ℤ_[p] (Additive Γ →+ ℤ_[p]) :=
  ModularCurve.Period.parabolicHoms ℤ_[p] Γ ℤ_[p]

structure ParabolicBasisDatum where
  n : ℕ
  b : Module.Basis (Fin n) ℤ (integralParabolicHoms Γ)
  bP : Module.Basis (Fin n) ℤ_[p] (padicParabolicHoms p Γ)
  hbP : ∀ i, (bP i : Additive Γ →+ ℤ_[p]) =
    (Int.castAddHom ℤ_[p]).comp (b i : Additive Γ →+ ℤ)

private theorem nonempty_basisDatum : Nonempty (ParabolicBasisDatum p Γ) := by
  obtain ⟨n, b, hb⟩ := ModularCurve.Period.exists_basis_parabolicHoms_of_isAddTorsionFree Γ
  obtain ⟨bP, hbP⟩ := hb ℤ_[p]
  exact ⟨⟨n, b, bP, hbP⟩⟩

variable (B : ParabolicBasisDatum p Γ)

private def iota : padicParabolicHoms p Γ ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] integralParabolicHoms Γ :=
  B.bP.repr.trans (Algebra.TensorProduct.basis ℤ_[p] B.b).repr.symm

omit [Γ.FiniteIndex] in
private theorem iota_bP (i : Fin B.n) : iota p Γ B (B.bP i) = 1 ⊗ₜ (B.b i) := by
  rw [iota, LinearEquiv.trans_apply, Module.Basis.repr_self]
  rw [LinearEquiv.symm_apply_eq, Algebra.TensorProduct.basis_repr_tmul, one_smul,
    Module.Basis.repr_self]
  ext j
  simp [Finsupp.mapRange_single]

private def toD : ℤ_[p] ⊗[ℤ] Module.Dual ℤ Λ ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] (ℤ_[p] ⊗[ℤ] Λ) :=
  (TensorProduct.isBaseChange ℤ Λ ℤ_[p]).toDualBaseChange

private theorem toD_tmul (a : ℤ_[p]) (f : Module.Dual ℤ Λ) (v : Λ) :
    toD p Λ (a ⊗ₜ f) (1 ⊗ₜ v) = a * (f v : ℤ_[p]) := by
  exact (TensorProduct.isBaseChange ℤ Λ ℤ_[p]).toDualBaseChange_tmul a f v

private def Theta : padicParabolicHoms p Γ ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] (ℤ_[p] ⊗[ℤ] Λ) :=
  (iota p Γ B).trans ((EV.baseChange ℤ ℤ_[p] _ _).trans (toD p Λ))

omit [Γ.FiniteIndex] in
private theorem Theta_apply_tmul_per (hEV : EvalCompatible Γ Λ per EV) (v : padicParabolicHoms p Γ) (δ : Γ) :
    Theta p Γ Λ EV B v (1 ⊗ₜ per δ) = (v : Additive Γ →+ ℤ_[p]) (Additive.ofMul δ) := by
  let L₁ : padicParabolicHoms p Γ →ₗ[ℤ_[p]] ℤ_[p] :=
    (LinearMap.applyₗ (1 ⊗ₜ[ℤ] per δ)) ∘ₗ (Theta p Γ Λ EV B).toLinearMap
  let L₂ : padicParabolicHoms p Γ →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := fun v => (v : Additive Γ →+ ℤ_[p]) (Additive.ofMul δ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices h : L₁ = L₂ from LinearMap.congr_fun h v
  refine B.bP.ext fun i => ?_
  show Theta p Γ Λ EV B (B.bP i) (1 ⊗ₜ per δ) =
    (B.bP i : Additive Γ →+ ℤ_[p]) (Additive.ofMul δ)
  rw [Theta, LinearEquiv.trans_apply, LinearEquiv.trans_apply, iota_bP,
    LinearEquiv.baseChange_tmul, toD_tmul, one_mul, hEV, B.hbP]
  rfl

private def chiOf (v : padicParabolicHoms p Γ) : Λ →ₗ[ℤ] ℤ_[p] :=
  (Theta p Γ Λ EV B v).restrictScalars ℤ ∘ₗ
    ((TensorProduct.mk ℤ ℤ_[p] Λ) 1).restrictScalars ℤ

omit [Γ.FiniteIndex] in
private theorem chiOf_apply (v : padicParabolicHoms p Γ) (x : Λ) :
    chiOf p Γ Λ EV B v x = Theta p Γ Λ EV B v (1 ⊗ₜ x) := rfl

omit [Γ.FiniteIndex] in
private theorem chiOf_per (hEV : EvalCompatible Γ Λ per EV) (v : padicParabolicHoms p Γ) (δ : Γ) :
    chiOf p Γ Λ EV B v (per δ) = (v : Additive Γ →+ ℤ_[p]) (Additive.ofMul δ) := by
  rw [chiOf_apply, Theta_apply_tmul_per p Γ Λ per EV B hEV]

omit [Γ.FiniteIndex] in
private theorem liftBaseChange_chiOf (v : padicParabolicHoms p Γ) :
    (chiOf p Γ Λ EV B v).liftBaseChange ℤ_[p] = Theta p Γ Λ EV B v := by
  refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
  rw [LinearMap.liftBaseChange_tmul, chiOf_apply, ← map_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

variable (T : Type) [AddCommGroup T] [Module ℤ_[p] T]
  (e : T ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] Λ)

private def PhiPar : padicParabolicHoms p Γ ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] T :=
  (Theta p Γ Λ EV B).trans e.dualMap

omit [Γ.FiniteIndex] in
private theorem PhiPar_apply (v : padicParabolicHoms p Γ) (x : T) :
    PhiPar p Γ Λ EV B T e v x = Theta p Γ Λ EV B v (e x) := rfl

variable [Module.Finite ℤ_[p] (Additive Γ →+ ℤ_[p])]

omit [Γ.FiniteIndex] [Module.Finite ℤ_[p] (Additive Γ →+ ℤ_[p])] in
private theorem isTorsionFree_quotient :
    Module.IsTorsionFree ℤ_[p] ((Additive Γ →+ ℤ_[p]) ⧸ (padicParabolicHoms p Γ)) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a x hax
  rcases eq_or_ne a 0 with ha | ha
  · exact Or.inl ha
  right
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax
  intro γ hγ
  have h := hax γ hγ
  change a • v (Additive.ofMul γ) = 0 at h
  rw [smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ha

omit [Γ.FiniteIndex] in
private theorem exists_retraction :
    ∃ π : (Additive Γ →+ ℤ_[p]) →ₗ[ℤ_[p]] padicParabolicHoms p Γ, ∀ v : padicParabolicHoms p Γ, π v = v := by
  have := isTorsionFree_quotient p Γ
  have : Module.Finite ℤ_[p] ((Additive Γ →+ ℤ_[p]) ⧸ (padicParabolicHoms p Γ)) := inferInstance
  have : Module.Free ℤ_[p] ((Additive Γ →+ ℤ_[p]) ⧸ (padicParabolicHoms p Γ)) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := (padicParabolicHoms p Γ).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have hsapp : ∀ y, (padicParabolicHoms p Γ).mkQ (s y) = y := fun y => LinearMap.congr_fun hs y
  refine ⟨LinearMap.codRestrict (padicParabolicHoms p Γ)
    (LinearMap.id - s ∘ₗ (padicParabolicHoms p Γ).mkQ) (fun x => ?_), fun v => ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply,
      map_sub, LinearMap.comp_apply, hsapp, LinearMap.id_apply, sub_self]
  · apply Subtype.ext
    simp only [LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).mpr v.2, map_zero, sub_zero]

omit [Γ.FiniteIndex] in
private theorem main (B : ParabolicBasisDatum p Γ) (hEV : EvalCompatible Γ Λ per EV)
    {G : Type} (op : G → Module.End ℤ_[p] (Additive Γ →+ ℤ_[p]))
    (hop : ∀ (g : G) (v : Additive Γ →+ ℤ_[p]), v ∈ padicParabolicHoms p Γ → op g v ∈ padicParabolicHoms p Γ)
    (Tg : G → Module.End ℤ_[p] T)
    (hcompat : ∀ (g : G) (ψ : Additive Γ →+ ℤ_[p]), ψ ∈ padicParabolicHoms p Γ →
      ∀ (χ χ' : Λ →ₗ[ℤ] ℤ_[p]),
        (∀ δ : Γ, χ (per δ) = ψ (Additive.ofMul δ)) →
        (∀ δ : Γ, χ' (per δ) = op g ψ (Additive.ofMul δ)) →
        ∀ x : T, χ'.liftBaseChange ℤ_[p] (e x) = χ.liftBaseChange ℤ_[p] (e (Tg g x))) :
    ∃ Φ : (Additive Γ →+ ℤ_[p]) →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T,
      (∀ (g : G) (v : Additive Γ →+ ℤ_[p]), v ∈ padicParabolicHoms p Γ →
        Φ (op g v) = (Φ v) ∘ₗ Tg g) ∧
      (padicParabolicHoms p Γ).map Φ = ⊤ ∧
      (∀ v ∈ padicParabolicHoms p Γ, Φ v = 0 → v = 0) := by
  obtain ⟨π, hπ⟩ := exists_retraction p Γ
  set E := PhiPar p Γ Λ EV B T e with hE
  have hΦpar : ∀ v : Additive Γ →+ ℤ_[p], ∀ hv : v ∈ padicParabolicHoms p Γ,
      (E.toLinearMap ∘ₗ π) v = E ⟨v, hv⟩ := fun v hv => by
    rw [LinearMap.comp_apply, hπ ⟨v, hv⟩]
    rfl
  refine ⟨E.toLinearMap ∘ₗ π, ?_, ?_, ?_⟩
  · intro g v hv
    rw [hΦpar v hv, hΦpar (op g v) (hop g v hv)]
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, hE, PhiPar_apply, PhiPar_apply]
    have h1 := hcompat g v hv (chiOf p Γ Λ EV B ⟨v, hv⟩)
      (chiOf p Γ Λ EV B ⟨op g v, hop g v hv⟩)
      (fun δ => chiOf_per p Γ Λ per EV B hEV ⟨v, hv⟩ δ)
      (fun δ => chiOf_per p Γ Λ per EV B hEV ⟨op g v, hop g v hv⟩ δ) x
    rwa [liftBaseChange_chiOf, liftBaseChange_chiOf] at h1
  · rw [eq_top_iff]
    intro μ _
    refine ⟨(E.symm μ : padicParabolicHoms p Γ), (E.symm μ).2, ?_⟩
    rw [hΦpar _ (E.symm μ).2]
    simp
  · intro v hv h0
    rw [hΦpar v hv] at h0
    have : (⟨v, hv⟩ : padicParabolicHoms p Γ) = 0 := E.injective (by rw [h0, LinearEquiv.map_zero])
    exact congrArg Subtype.val this

end Engine

end ParabolicHomsDual

private theorem assemble (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ)
    (S : Set ℕ)
    {m : ℕ} (c : Module.Basis (Fin m) ℤ (ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)))
    (EV : ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH M H) ℤ ≃ₗ[ℤ]
      Module.Dual ℤ (ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)))
    (hEV : ∀ (ψ : ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH M H) ℤ)
      (δ : CohCarrier.GammaH M H),
      EV ψ ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
        ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
        (ψ : Additive (CohCarrier.GammaH M H) →+ ℤ) (Additive.ofMul δ))
    (e : TateModule p (ModularCurve.JH M H) ≃ₗ[ℤ_[p]]
        ℤ_[p] ⊗[ℤ] ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (he : ∀ (g : CohCarrier.Gen M S) (ψ : CohCarrier.H1 M H ℤ_[p]),
        ψ ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p] →
        ∀ (χ χ' : ModularCurve.periodLatticeOf (CohCarrier.GammaH M H) →ₗ[ℤ] ℤ_[p]),
          (∀ δ : CohCarrier.GammaH M H,
            χ ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              ψ (Additive.ofMul δ)) →
          (∀ δ : CohCarrier.GammaH M H,
            χ' ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              CohCarrier.opFamily M H S ℤ_[p] g ψ (Additive.ofMul δ)) →
          ∀ x : TateModule p (ModularCurve.JH M H),
            χ'.liftBaseChange ℤ_[p] (e x) =
              χ.liftBaseChange ℤ_[p] (e (ModularCurve.tateGenOpH M H S p g x))) :
    ∃ Φ : CohCarrier.H1 M H ℤ_[p] →ₗ[ℤ_[p]]
        (TateModule p (ModularCurve.JH M H) →ₗ[ℤ_[p]] ℤ_[p]),
      (∀ (g : CohCarrier.Gen M S) (v : CohCarrier.H1 M H ℤ_[p]),
        v ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p] →
          Φ (CohCarrier.opFamily M H S ℤ_[p] g v) =
            (Φ v) ∘ₗ ModularCurve.tateGenOpH M H S p g) ∧
      (ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p]).map Φ = ⊤ ∧
      (∀ v ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p],
        Φ v = 0 → v = 0) := by
  have hcong : CongruenceSubgroup.IsCongruenceSubgroup (CohCarrier.GammaH M H) :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)
  have : (CohCarrier.GammaH M H).FiniteIndex := hcong.finiteIndex
  have := Module.Free.of_basis c
  have := Module.Finite.of_basis c
  have : Module.Finite ℤ_[p] (Additive (CohCarrier.GammaH M H) →+ ℤ_[p]) :=
    CohCarrier.H1_moduleFinite M H ℤ_[p] ℤ_[p]
  obtain ⟨B⟩ := ParabolicHomsDual.nonempty_basisDatum p (CohCarrier.GammaH M H)
  exact ParabolicHomsDual.main p (CohCarrier.GammaH M H)
    (ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (fun δ => ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
      ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩)
    EV (TateModule p (ModularCurve.JH M H)) e B hEV
    (CohCarrier.opFamily M H S ℤ_[p])
    (ParabolicHomsDual.opFamily_mem_parabolicHoms M H S ℤ_[p])
    (ModularCurve.tateGenOpH M H S p) he

/-- **The Hecke-equivariant identification of the parabolic homomorphisms with the dual
Tate module.** For a congruence level `Γ_H(M)`, a finite Hecke generator set `S` and a
prime `p`, there is a `ℤ_[p]`-linear map from `H¹(Γ_H(M), ℤ_[p])` to the dual of the
`p`-adic Tate module of `J_H(M)` which is Hecke-equivariant, whose restriction to the
parabolic homomorphisms is injective, and whose image of the parabolic homomorphisms is
the full dual.

This is the pin's
`ModularCurve.exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH`. -/
theorem exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH
    (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
    (hin : ModularCurve.HeckeDiamondInputsHAll M H) :
    ∃ Φ : CohCarrier.H1 M H ℤ_[p] →ₗ[ℤ_[p]]
        (TateModule p (ModularCurve.JH M H) →ₗ[ℤ_[p]] ℤ_[p]),
      (∀ (g : CohCarrier.Gen M S) (v : CohCarrier.H1 M H ℤ_[p]),
        v ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p] →
          Φ (CohCarrier.opFamily M H S ℤ_[p] g v) =
            (Φ v) ∘ₗ ModularCurve.tateGenOpH M H S p g) ∧
      (ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p]).map Φ = ⊤ ∧
      (∀ v ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p],
        Φ v = 0 → v = 0) := by
  have hcong : CongruenceSubgroup.IsCongruenceSubgroup (CohCarrier.GammaH M H) :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)
  refine (ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH M H) hcong).elim fun m hm => hm.elim fun c _ => ?_
  refine (ModularCurve.exists_linearEquiv_parabolicHoms_dual_periodLatticeOf_apply_periodOf_of_isCongruenceSubgroup
      (CohCarrier.GammaH M H) hcong).elim fun EV hEV => ?_
  refine (ModularCurve.exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf
      M p H S hin).elim fun e he => ?_
  exact assemble M p H S c EV hEV e he

end ModularCurve

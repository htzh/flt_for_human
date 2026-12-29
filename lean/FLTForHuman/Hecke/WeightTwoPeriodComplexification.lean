/-
The Hecke/diamond-equivariant complexification of the weight-two period lattice.

For `N` and `Γ = Γ_H(N, ⊥)`, this module constructs a `ℂ`-linear equivalence
`periodComplexEquiv N : ℂ ⊗[ℤ] Λ_per(N) ≃ₗ[ℂ] Dual ℂ (S2(Γ) × S2(Γ))`
between the complexified period lattice and the dual of two copies of the
weight-two cusp-form space `S2(Γ) = CuspForm (Γ_H(N, ⊥)) 2`.

The equivalence is assembled from:
* the perfect period–parabolic pairing
  `ModularCurve.exists_linearEquiv_parabolicHoms_dual_periodLatticeOf_apply_periodOf_of_isCongruenceSubgroup`;
* the basis compatibility
  `ModularCurve.Period.exists_basis_parabolicHoms_castAddHom_comp`
  (used to identify the base change of the dual with the dual of the base change);
* the Eichler–Shimura isomorphism and its Hecke equivariance
  `CohCarrier.exists_eichlerShimura_H1_gammaH`.

It intertwines the integral period-lattice Hecke operators `heckeTLambda`
and `diamondLambda` with the transpose of the diagonal action on the two
copies of `S2(Γ)`; these are the `periodComplexEquiv_heckeTLambda` and
`periodComplexEquiv_diamondLambda` headlines.  This is the WP2 packaged
complexification `ℂ ⊗[ℤ] Λ_per(N) ≅ S₂(Γ₁(N)) ⊕ S₂(Γ₁(N))` (the second
copy is the conjugate copy under the real structure of the period lattice).
No pin row has this exact statement; the module is a new construction over
the ported pairing and Eichler–Shimura assets.
-/
module

public import FLTForHuman.Hecke.WeightTwoEigenpacket
public import FLTForHuman.Hecke.WeightTwoCohomology
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.Period.ParabolicHoms
public import FLTForHuman.ModularCurve.Period.PeriodMapHecke
public import FLTForHuman.Hecke.WeightTwoSMO

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped TensorProduct MatrixGroups

namespace ModularCurve.Hecke

theorem gamma_bot_congruence (N : ℕ) [NeZero N] :
    CongruenceSubgroup.IsCongruenceSubgroup (CohCarrier.GammaH N ⊥) :=
  CongruenceSubgroup.isCongruenceSubgroup_trans _ _
    (CohCarrier.Gamma1_le_GammaH N ⊥) (CongruenceSubgroup.Gamma1_is_congruence N)

theorem gamma_bot_finiteIndex (N : ℕ) [NeZero N] :
    (CohCarrier.GammaH N ⊥).FiniteIndex :=
  (gamma_bot_congruence N).finiteIndex

abbrev integralParabolicHomsHecke (N : ℕ) : Type :=
  ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH N ⊥) ℤ

abbrev complexParabolicHomsHecke (N : ℕ) : Type :=
  ModularCurve.Period.parabolicHoms ℂ (CohCarrier.GammaH N ⊥) ℂ

def integralParabolicHomsDualEquiv (N : ℕ) [NeZero N] :
    integralParabolicHomsHecke N ≃ₗ[ℤ] Module.Dual ℤ (PeriodLatticeOfBot N) :=
  Classical.choose
    (ModularCurve.exists_linearEquiv_parabolicHoms_dual_periodLatticeOf_apply_periodOf_of_isCongruenceSubgroup
      (CohCarrier.GammaH N ⊥) (gamma_bot_congruence N))

private theorem EVZ_period (N : ℕ) [NeZero N] (ψ : integralParabolicHomsHecke N) (δ : ↥(CohCarrier.GammaH N ⊥)) :
    integralParabolicHomsDualEquiv N ψ ⟨ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ,
        ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH N ⊥) δ⟩ =
      (ψ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℤ) (Additive.ofMul δ) :=
  Classical.choose_spec
    (ModularCurve.exists_linearEquiv_parabolicHoms_dual_periodLatticeOf_apply_periodOf_of_isCongruenceSubgroup
      (CohCarrier.GammaH N ⊥) (gamma_bot_congruence N)) ψ δ

/-- The complexification map `parabolicHoms ℤ → parabolicHoms ℂ`. -/
def complexificationMap (N : ℕ) (ψ : integralParabolicHomsHecke N) : complexParabolicHomsHecke N :=
  ⟨(Int.castAddHom ℂ).comp (ψ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℤ), by
    intro γ hγ
    change (((ψ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℤ) (Additive.ofMul γ) : ℤ) : ℂ) = 0
    rw [ψ.2 γ hγ, Int.cast_zero]⟩

@[simp] private theorem castP_apply (N : ℕ) (ψ : integralParabolicHomsHecke N) (x : Additive ↥(CohCarrier.GammaH N ⊥)) :
    (complexificationMap N ψ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℂ) x =
      (((ψ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℤ) x : ℤ) : ℂ) := rfl

/-- The perfect Fourier pairing, converted into a map from the period lattice to the dual
of the parabolic homomorphisms. -/
instance periodLatticeOfBot_free (N : ℕ) [NeZero N] :
    Module.Free ℤ (PeriodLatticeOfBot N) := by
  classical
  obtain ⟨n, b, -, -⟩ :=
    ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH N ⊥) (gamma_bot_congruence N)
  exact Module.Free.of_basis b

instance periodLatticeOfBot_finite (N : ℕ) [NeZero N] :
    Module.Finite ℤ (PeriodLatticeOfBot N) := by
  classical
  obtain ⟨n, b, -, -⟩ :=
    ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH N ⊥) (gamma_bot_congruence N)
  exact Module.Finite.of_basis b

def periodLatticeDualEquiv (N : ℕ) [NeZero N] :
    PeriodLatticeOfBot N ≃ₗ[ℤ] Module.Dual ℤ (integralParabolicHomsHecke N) :=
  (Module.evalEquiv ℤ (PeriodLatticeOfBot N)).trans (integralParabolicHomsDualEquiv N).dualMap

private theorem EVdualZ_apply_period (N : ℕ) [NeZero N] (ψ : integralParabolicHomsHecke N)
    (δ : ↥(CohCarrier.GammaH N ⊥)) :
    periodLatticeDualEquiv N ⟨ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ,
        ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH N ⊥) δ⟩ ψ =
      (ψ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℤ) (Additive.ofMul δ) := by
  simp only [periodLatticeDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    Module.evalEquiv_apply, Module.Dual.eval_apply, EVZ_period]


instance parabolicHomsZ_free_inst (N : ℕ) [NeZero N] : Module.Free ℤ (integralParabolicHomsHecke N) :=
  Module.Free.of_equiv (integralParabolicHomsDualEquiv N).symm

instance parabolicHomsZ_finite_inst (N : ℕ) [NeZero N] : Module.Finite ℤ (integralParabolicHomsHecke N) :=
  Module.Finite.equiv (integralParabolicHomsDualEquiv N).symm

def complexificationLinearMap (N : ℕ) : integralParabolicHomsHecke N →ₗ[ℤ] complexParabolicHomsHecke N where
  toFun := complexificationMap N
  map_add' ψ ψ' := by
    apply Subtype.ext
    ext x
    simp [complexificationMap]
  map_smul' r ψ := by
    apply Subtype.ext
    ext x
    simp [complexificationMap]

theorem complexificationIsBaseChange (N : ℕ) [NeZero N] :
    IsBaseChange ℂ (complexificationLinearMap N) := by
  classical
  have : (CohCarrier.GammaH N ⊥).FiniteIndex := gamma_bot_finiteIndex N
  obtain ⟨n, bZ, h⟩ :=
    ModularCurve.Period.exists_basis_parabolicHoms_castAddHom_comp.{0}
      (CohCarrier.GammaH N ⊥)
  obtain ⟨bC, hbC⟩ := h ℂ
  let e : ℂ ⊗[ℤ] integralParabolicHomsHecke N ≃ₗ[ℂ] complexParabolicHomsHecke N := (bZ.baseChange ℂ).equiv bC (Equiv.refl (Fin n))
  refine IsBaseChange.of_equiv e ?_
  intro x
  have hx : x = ∑ i, bZ.repr x i • bZ i := (bZ.sum_repr x).symm
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbase : (bZ.baseChange ℂ) i = 1 ⊗ₜ[ℤ] bZ i := by
    simp [Module.Basis.baseChange_apply]
  have he : e (1 ⊗ₜ[ℤ] bZ i) = bC i := by
    rw [← hbase]
    exact Module.Basis.equiv_apply (bZ.baseChange ℂ) i bC (Equiv.refl _)
  have hcast : complexificationLinearMap N (bZ i) = bC i := by
    apply Subtype.ext
    change (Int.castAddHom ℂ).comp (bZ i : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℤ) =
      (bC i : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℂ)
    exact (hbC i).symm
  have htmp : (1 : ℂ) ⊗ₜ[ℤ] ((bZ.repr x i) • bZ i) =
      (bZ.repr x i : ℂ) • (1 ⊗ₜ[ℤ] bZ i) := by
    rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℂ]
  rw [htmp, map_smul e, he]
  have hsmul : complexificationLinearMap N ((bZ.repr x i) • bZ i) =
      (bZ.repr x i : ℂ) • bC i := by
    apply Subtype.ext
    ext t
    simp [complexificationLinearMap, complexificationMap, hbC i, Int.cast_smul_eq_zsmul]
  rw [hsmul]

noncomputable def complexDualBaseChange (N : ℕ) [NeZero N] :
    ℂ ⊗[ℤ] Module.Dual ℤ (integralParabolicHomsHecke N) ≃ₗ[ℂ] Module.Dual ℂ (complexParabolicHomsHecke N) :=
  (complexificationIsBaseChange N).dual.equiv

noncomputable def periodLatticeComplexEquiv (N : ℕ) [NeZero N] :
    ℂ ⊗[ℤ] PeriodLatticeOfBot N ≃ₗ[ℂ] Module.Dual ℂ (complexParabolicHomsHecke N) :=
  (LinearEquiv.baseChange ℤ ℂ (PeriodLatticeOfBot N) (Module.Dual ℤ (integralParabolicHomsHecke N)) (periodLatticeDualEquiv N)).trans (complexDualBaseChange N)

private theorem EVℂ_cast (N : ℕ) [NeZero N] (c : ℂ) (lam : PeriodLatticeOfBot N) (ψ : integralParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] lam) (complexificationMap N ψ) = c * (periodLatticeDualEquiv N lam ψ : ℂ) := by
  have hbase : (LinearEquiv.baseChange ℤ ℂ (PeriodLatticeOfBot N)
      (Module.Dual ℤ (integralParabolicHomsHecke N)) (periodLatticeDualEquiv N)) (c ⊗ₜ[ℤ] lam) =
      c ⊗ₜ[ℤ] (periodLatticeDualEquiv N lam) :=
    LinearEquiv.baseChange_tmul (R := ℤ) (A := ℂ) (M := PeriodLatticeOfBot N)
      (N := Module.Dual ℤ (integralParabolicHomsHecke N)) (e := periodLatticeDualEquiv N) c lam
  change complexDualBaseChange N ((LinearEquiv.baseChange ℤ ℂ (PeriodLatticeOfBot N)
      (Module.Dual ℤ (integralParabolicHomsHecke N)) (periodLatticeDualEquiv N)) (c ⊗ₜ[ℤ] lam)) (complexificationMap N ψ) = c * (periodLatticeDualEquiv N lam ψ : ℂ)
  rw [hbase]
  change (complexificationIsBaseChange N).dual.equiv (c ⊗ₜ[ℤ] (periodLatticeDualEquiv N lam)) (complexificationLinearMap N ψ) = _
  rw [IsBaseChange.equiv_tmul]
  change (c • ((complexificationIsBaseChange N).toDual (periodLatticeDualEquiv N lam))) (complexificationLinearMap N ψ) = _
  rw [LinearMap.smul_apply, smul_eq_mul, IsBaseChange.toDual_comp_apply]
  simp

private theorem EVℂ_period (N : ℕ) [NeZero N] (δ : ↥(CohCarrier.GammaH N ⊥)) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (⟨ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ,
        ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH N ⊥) δ⟩ : PeriodLatticeOfBot N)) φ =
      (φ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℂ) (Additive.ofMul δ) := by
  classical
  let lam : PeriodLatticeOfBot N := ⟨ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ,
    ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH N ⊥) δ⟩
  let L : complexParabolicHomsHecke N →ₗ[ℂ] ℂ := periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] lam)
  let R : complexParabolicHomsHecke N →ₗ[ℂ] ℂ :=
    { toFun := fun φ => (φ : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℂ) (Additive.ofMul δ)
      map_add' := by intro φ ψ; rfl
      map_smul' := by intro c φ; rfl }
  have hLR : L = R := by
    -- use the ℂ-basis produced by `exists_basis_parabolicHoms_castAddHom_comp`
    have : (CohCarrier.GammaH N ⊥).FiniteIndex := gamma_bot_finiteIndex N
    obtain ⟨n, bZ, h⟩ :=
      ModularCurve.Period.exists_basis_parabolicHoms_castAddHom_comp.{0}
        (CohCarrier.GammaH N ⊥)
    obtain ⟨bC, hbC⟩ := h ℂ
    apply Module.Basis.ext bC
    intro i
    change periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] lam) (bC i) = _
    have hbCi : bC i = complexificationMap N (bZ i) := by
      apply Subtype.ext
      ext x
      exact congrFun (congrArg (fun f : Additive ↥(CohCarrier.GammaH N ⊥) →+ ℂ =>
        (f : Additive ↥(CohCarrier.GammaH N ⊥) → ℂ)) (hbC i)) x
    rw [hbCi, EVℂ_cast]
    simp only [lam, EVdualZ_apply_period, one_mul]
    rfl
  exact congrArg (fun f => f φ) hLR

abbrev S2 (N : ℕ) [NeZero N] :=
  CuspForm (CohCarrier.GammaH N ⊥) 2

abbrev periodLatticeElement (N : ℕ) [NeZero N] (δ : ↥(CohCarrier.GammaH N ⊥)) :
    PeriodLatticeOfBot N :=
  ⟨ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ,
    ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH N ⊥) δ⟩

theorem periodOf_mul (N : ℕ) [NeZero N] (γ δ : ↥(CohCarrier.GammaH N ⊥)) :
    ModularCurve.periodOf (CohCarrier.GammaH N ⊥) (γ * δ) =
      ModularCurve.periodOf (CohCarrier.GammaH N ⊥) γ +
        ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ := by
  classical
  have : (CohCarrier.GammaH N ⊥).FiniteIndex := gamma_bot_finiteIndex N
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, ← ModularCurve.periodMapOf_apply_eq_periodOf,
    ← ModularCurve.periodMapOf_apply_eq_periodOf,
    ← ModularCurve.periodMapOf_apply_eq_periodOf]
  show (ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥) f)
      (Additive.ofMul (γ * δ)) = _
  rw [show Additive.ofMul (γ * δ) = Additive.ofMul γ + Additive.ofMul δ from rfl]
  exact map_add (ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥) f) _ _

theorem periodOf_one (N : ℕ) [NeZero N] :
    ModularCurve.periodOf (CohCarrier.GammaH N ⊥) 1 = 0 := by
  have h := periodOf_mul N 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

def periodHomomorphism (N : ℕ) [NeZero N] :
    CohCarrier.H1 N ⊥ (PeriodLatticeOfBot N) where
  toFun := fun a => periodLatticeElement N (Additive.toMul a)
  map_zero' := Subtype.ext (periodOf_one N)
  map_add' := fun a b => Subtype.ext (periodOf_mul N (Additive.toMul a) (Additive.toMul b))

private theorem perHom_apply (N : ℕ) [NeZero N] (δ : ↥(CohCarrier.GammaH N ⊥)) :
    periodHomomorphism N (Additive.ofMul δ) = periodLatticeElement N δ := rfl

private def evalL (N : ℕ) [NeZero N] (f : S2 N) : PeriodLatticeOfBot N →+ ℂ where
  toFun := fun v => (v : Module.Dual ℂ (S2 N)) f
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private theorem evalL_comp_perHom (N : ℕ) [NeZero N] (f : S2 N) :
    (evalL N f).comp (periodHomomorphism N) = ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥) f := by
  classical
  have : (CohCarrier.GammaH N ⊥).FiniteIndex := gamma_bot_finiteIndex N
  ext a
  show (ModularCurve.periodOf (CohCarrier.GammaH N ⊥) (Additive.toMul a)) f =
    (ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥) f) a
  rw [← ModularCurve.periodMapOf_apply_eq_periodOf (CohCarrier.GammaH N ⊥) f
    (Additive.toMul a)]
  rfl

private theorem heckeT_apply_eq_sum' (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    {A : Type*} [AddCommGroup A] (φ : CohCarrier.H1 N ⊥ A)
    (u : ↥(CohCarrier.GammaH N ⊥))
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u)
      (↥(CohCarrier.GammaH N ⊥) ⧸ CohCarrier.GammaHUpper N ⊥ ℓ)))] :
    CohCarrier.heckeT N ⊥ ℓ A φ (Additive.ofMul u) =
      ∑ O : Quotient (MulAction.orbitRel (Subgroup.zpowers u)
          (↥(CohCarrier.GammaH N ⊥) ⧸ CohCarrier.GammaHUpper N ⊥ ℓ)),
        φ (Additive.ofMul (CohCarrier.conjL N ⊥ ℓ
          ⟨O.out.out⁻¹ * u ^ Function.minimalPeriod (u • ·) O.out * O.out.out,
            QuotientGroup.out_conj_pow_minimalPeriod_mem _ u O.out⟩)) := by
  change Multiplicative.toAdd (MonoidHom.transfer
    ((AddMonoidHom.toMultiplicativeRight φ).comp (CohCarrier.conjL N ⊥ ℓ)) u) = _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, toAdd_prod]
  rfl

private theorem heckeT_comp' (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : A →+ B)
    (φ : CohCarrier.H1 N ⊥ A) :
    CohCarrier.heckeT N ⊥ ℓ B (h.comp φ) =
      h.comp (CohCarrier.heckeT N ⊥ ℓ A φ) := by
  classical
  refine AddMonoidHom.ext fun a => ?_
  set u := Additive.toMul a with hu
  have ha : a = Additive.ofMul u := rfl
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u)
      (↥(CohCarrier.GammaH N ⊥) ⧸ CohCarrier.GammaHUpper N ⊥ ℓ))) :=
    Fintype.ofFinite _
  rw [ha, AddMonoidHom.comp_apply, heckeT_apply_eq_sum' N (h.comp φ) u,
    heckeT_apply_eq_sum' N φ u, map_sum]
  rfl

private theorem diamondRaw_comp' (N : ℕ) [NeZero N] (σ : ↥(CongruenceSubgroup.Gamma0 N))
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : A →+ B)
    (φ : CohCarrier.H1 N ⊥ A) :
    CohCarrier.diamondRaw N ⊥ B σ (h.comp φ) =
      h.comp (CohCarrier.diamondRaw N ⊥ A σ φ) :=
  AddMonoidHom.ext fun _ => rfl

private theorem periodMapOf_heckeTLinH (N : ℕ) [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ N) (f : S2 N) :
    ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥)
        (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM f) =
      (have : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        CohCarrier.heckeT N ⊥ ℓ ℂ
          (ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥) f)) :=
  ModularCurve.periodMapOf_gammaH_eq_heckeT_of_coe_eq_heckeU_add_slash N ⊥ hℓ hℓM
    (CohCarrier.gammaLift N (CohCarrier.unitOfPrimeNotDvd hℓ hℓM))
    (CohCarrier.gammaLift_apply_11 hℓ hℓM) f _
    (CuspForm.coe_heckeTLinH_apply 2 hℓ hℓM (CuspForm.stableT N ⊥ 2 hℓ hℓM) f)

private theorem periodMapOf_diamondLinH (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) (f : S2 N) :
    ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥)
        (CuspForm.diamondLinH (H := ⊥) 2 d f) =
      CohCarrier.diamondRaw N ⊥ ℂ (CohCarrier.gammaLift N d)
        (ModularCurve.periodMapOf (CohCarrier.GammaH N ⊥) f) :=
  ModularCurve.periodMapOf_gammaH_eq_diamondRaw_of_coe_eq_slash N ⊥
    (CohCarrier.gammaLift N d) f _
    (CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD N ⊥ 2) d f)

private theorem dualMap_heckeTLinH_periodOf (N : ℕ) [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ N) (δ : ↥(CohCarrier.GammaH N ⊥)) :
    (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM).dualMap
        (ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ) =
      (((have : NeZero ℓ := ⟨hℓ.ne_zero⟩;
          CohCarrier.heckeT N ⊥ ℓ (PeriodLatticeOfBot N) (periodHomomorphism N))
        (Additive.ofMul δ) : PeriodLatticeOfBot N) : Module.Dual ℂ (S2 N)) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.dualMap_apply,
    ← ModularCurve.periodMapOf_apply_eq_periodOf (CohCarrier.GammaH N ⊥)
      ((CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) f) δ,
    periodMapOf_heckeTLinH N hℓ hℓM f]
  have hcomp := heckeT_comp' N (ℓ := ℓ) (evalL N f) (periodHomomorphism N)
  -- hcomp : heckeT ℂ (evalL.comp periodHomomorphism) = evalL.comp (heckeT Λ periodHomomorphism)
  rw [evalL_comp_perHom N f] at hcomp
  have hval := congrArg (fun g : CohCarrier.H1 N ⊥ ℂ => g (Additive.ofMul δ)) hcomp
  simpa [evalL, AddMonoidHom.comp_apply] using hval

private theorem dualMap_diamondLinH_periodOf (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (δ : ↥(CohCarrier.GammaH N ⊥)) :
    (CuspForm.diamondLinH (H := ⊥) 2 d).dualMap
        (ModularCurve.periodOf (CohCarrier.GammaH N ⊥) δ) =
      (((CohCarrier.diamondRaw N ⊥ (PeriodLatticeOfBot N) (CohCarrier.gammaLift N d) (periodHomomorphism N)
        (Additive.ofMul δ) : PeriodLatticeOfBot N) : Module.Dual ℂ (S2 N))) := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.dualMap_apply,
    ← ModularCurve.periodMapOf_apply_eq_periodOf (CohCarrier.GammaH N ⊥)
      ((CuspForm.diamondLinH (H := ⊥) 2 d) f) δ,
    periodMapOf_diamondLinH N d f]
  have hcomp := diamondRaw_comp' N (CohCarrier.gammaLift N d) (evalL N f) (periodHomomorphism N)
  rw [evalL_comp_perHom N f] at hcomp
  have hval := congrArg (fun g : CohCarrier.H1 N ⊥ ℂ => g (Additive.ofMul δ)) hcomp
  simpa [evalL, AddMonoidHom.comp_apply] using hval

noncomputable def heckeTLambda (N : ℕ) [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ N) : Module.End ℤ (PeriodLatticeOfBot N) :=
  ((CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM).dualMap.restrictScalars ℤ).restrict
    ((ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable N ⊥).1 ℓ hℓ hℓM)

noncomputable def diamondLambda (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    Module.End ℤ (PeriodLatticeOfBot N) :=
  ((CuspForm.diamondLinH (H := ⊥) 2 u).dualMap.restrictScalars ℤ).restrict
    ((ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable N ⊥).2.2 u)

theorem heckeTLambda_period (N : ℕ) [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ N) (δ : ↥(CohCarrier.GammaH N ⊥)) :
    heckeTLambda N hℓ hℓM (periodLatticeElement N δ) =
      ((have : NeZero ℓ := ⟨hℓ.ne_zero⟩;
          CohCarrier.heckeT N ⊥ ℓ (PeriodLatticeOfBot N) (periodHomomorphism N))
        (Additive.ofMul δ) : PeriodLatticeOfBot N) := by
  apply Subtype.ext
  exact dualMap_heckeTLinH_periodOf N hℓ hℓM δ

theorem diamondLambda_period (N : ℕ) [NeZero N] (u : (ZMod N)ˣ)
    (δ : ↥(CohCarrier.GammaH N ⊥)) :
    diamondLambda N u (periodLatticeElement N δ) =
      (CohCarrier.diamondRaw N ⊥ (PeriodLatticeOfBot N) (CohCarrier.gammaLift N u) (periodHomomorphism N)
        (Additive.ofMul δ) : PeriodLatticeOfBot N) := by
  apply Subtype.ext
  exact dualMap_diamondLinH_periodOf N u δ

structure EichlerShimuraData (N : ℕ) [NeZero N] where
  E : (S2 N × S2 N) ≃ₗ[ℂ] complexParabolicHomsHecke N
  hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (f g : S2 N),
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ((E (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM f,
        CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM g) : complexParabolicHomsHecke N) : CohCarrier.H1 N ⊥ ℂ) =
      CohCarrier.heckeT N ⊥ ℓ ℂ ((E (f, g) : complexParabolicHomsHecke N) : CohCarrier.H1 N ⊥ ℂ)
  hD : ∀ (d : (ZMod N)ˣ) (f g : S2 N),
    ((E (CuspForm.diamondLinH (H := ⊥) 2 d f,
        CuspForm.diamondLinH (H := ⊥) 2 d g) : complexParabolicHomsHecke N) : CohCarrier.H1 N ⊥ ℂ) =
      CohCarrier.diamondL N ⊥ ℂ d ((E (f, g) : complexParabolicHomsHecke N) : CohCarrier.H1 N ⊥ ℂ)

theorem eichlerShimuraData_nonempty (N : ℕ) [NeZero N] : Nonempty (EichlerShimuraData N) := by
  classical
  obtain ⟨J, ES, -, -, hinj, hrange, hT', -, hD'⟩ :=
    CohCarrier.exists_eichlerShimura_H1_gammaH N ⊥
  let ES' : (S2 N × S2 N) →ₗ[ℂ] complexParabolicHomsHecke N :=
    ES.codRestrict (ModularCurve.Period.parabolicHoms ℂ (CohCarrier.GammaH N ⊥) ℂ)
      (fun z => hrange ▸ LinearMap.mem_range_self ES z)
  have hbij : Function.Bijective ES' := by
    constructor
    · intro x y h
      apply hinj
      exact congrArg Subtype.val h
    · rintro ⟨v, hv⟩
      rw [← hrange] at hv
      obtain ⟨z, hz⟩ := hv
      refine ⟨z, Subtype.ext ?_⟩
      exact hz
  let E : (S2 N × S2 N) ≃ₗ[ℂ] complexParabolicHomsHecke N := LinearEquiv.ofBijective ES' hbij
  refine ⟨{ E := E, hT := ?_, hD := ?_ }⟩
  · intro ℓ hℓ hℓM f g
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    change ES ((CuspForm.heckeTLinH 2 hℓ hℓM f), (CuspForm.heckeTLinH 2 hℓ hℓM g)) =
      CohCarrier.heckeT N ⊥ ℓ ℂ (ES (f, g))
    exact hT' ℓ hℓ hℓM f g
  · intro d f g
    change ES ((CuspForm.diamondLinH 2 d f), (CuspForm.diamondLinH 2 d g)) =
      CohCarrier.diamondL N ⊥ ℂ d (ES (f, g))
    exact hD' d f g

noncomputable def eichlerShimuraData (N : ℕ) [NeZero N] : EichlerShimuraData N :=
  Classical.choice (eichlerShimuraData_nonempty N)

noncomputable def eichlerShimuraEquiv (N : ℕ) [NeZero N] :
    (S2 N × S2 N) ≃ₗ[ℂ] complexParabolicHomsHecke N := (eichlerShimuraData N).E

private def diagEnd (N : ℕ) [NeZero N] (T : Module.End ℂ (S2 N)) : Module.End ℂ (complexParabolicHomsHecke N) :=
  (eichlerShimuraEquiv N).toLinearMap ∘ₗ LinearMap.prodMap T T ∘ₗ (eichlerShimuraEquiv N).symm.toLinearMap

private theorem diagEnd_apply_E (N : ℕ) [NeZero N] (T : Module.End ℂ (S2 N)) (f g : S2 N) :
    diagEnd N T (eichlerShimuraEquiv N (f, g)) = eichlerShimuraEquiv N (T f, T g) := by
  simp [diagEnd, eichlerShimuraEquiv]

private theorem diagEnd_apply (N : ℕ) [NeZero N] (T : Module.End ℂ (S2 N))
    (z : S2 N × S2 N) :
    diagEnd N T (eichlerShimuraEquiv N z) = eichlerShimuraEquiv N (LinearMap.prodMap T T z) := by
  obtain ⟨f, g⟩ := z
  exact diagEnd_apply_E N T f g

private theorem diagEnd_heckeT_coe (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ N) (φ : complexParabolicHomsHecke N) :
    (diagEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) φ : CohCarrier.H1 N ⊥ ℂ) =
      CohCarrier.heckeT N ⊥ ℓ ℂ (φ : CohCarrier.H1 N ⊥ ℂ) := by
  classical
  obtain ⟨⟨f, g⟩, rfl⟩ := (eichlerShimuraEquiv N).surjective φ
  rw [diagEnd_apply_E]
  exact (eichlerShimuraData N).hT ℓ hℓ hℓM f g

private theorem diagEnd_diamond_coe (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) (φ : complexParabolicHomsHecke N) :
    (diagEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) φ : CohCarrier.H1 N ⊥ ℂ) =
      CohCarrier.diamondL N ⊥ ℂ d (φ : CohCarrier.H1 N ⊥ ℂ) := by
  classical
  obtain ⟨⟨f, g⟩, rfl⟩ := (eichlerShimuraEquiv N).surjective φ
  rw [diagEnd_apply_E]
  exact (eichlerShimuraData N).hD d f g

private theorem span_perL_eq_top (N : ℕ) [NeZero N] :
    Submodule.span ℤ (Set.range (periodLatticeElement N)) = ⊤ := by
  apply Submodule.map_injective_of_injective (PeriodLatticeOfBot N).injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

private theorem EVℂ_apply_heckeT_perHom (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (δ : ↥(CohCarrier.GammaH N ⊥)) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] ((CohCarrier.heckeT N ⊥ ℓ (PeriodLatticeOfBot N) (periodHomomorphism N))
        (Additive.ofMul δ) : PeriodLatticeOfBot N)) φ =
      (CohCarrier.heckeT N ⊥ ℓ ℂ (φ : CohCarrier.H1 N ⊥ ℂ)) (Additive.ofMul δ) := by
  classical
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers δ)
      (↥(CohCarrier.GammaH N ⊥) ⧸ CohCarrier.GammaHUpper N ⊥ ℓ))) := Fintype.ofFinite _
  rw [heckeT_apply_eq_sum' N (periodHomomorphism N) δ]
  simp only [perHom_apply]
  rw [TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
  simp only [EVℂ_period]
  symm
  exact heckeT_apply_eq_sum' N (φ : CohCarrier.H1 N ⊥ ℂ) δ

private theorem EVℂ_apply_diamondRaw_perHom (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (δ : ↥(CohCarrier.GammaH N ⊥)) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] ((CohCarrier.diamondRaw N ⊥ (PeriodLatticeOfBot N)
        (CohCarrier.gammaLift N d) (periodHomomorphism N)) (Additive.ofMul δ) : PeriodLatticeOfBot N)) φ =
      (CohCarrier.diamondRaw N ⊥ ℂ (CohCarrier.gammaLift N d)
        (φ : CohCarrier.H1 N ⊥ ℂ)) (Additive.ofMul δ) := by
  change periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (periodLatticeElement N (CohCarrier.conjHom N ⊥ (CohCarrier.gammaLift N d) δ))) φ = _
  rw [EVℂ_period]
  rfl

private theorem EVℂ_heckeTLambda_period (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (δ : ↥(CohCarrier.GammaH N ⊥)) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM (periodLatticeElement N δ))) φ =
      periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (periodLatticeElement N δ))
        (diagEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) φ) := by
  rw [heckeTLambda_period, EVℂ_apply_heckeT_perHom]
  rw [EVℂ_period, diagEnd_heckeT_coe]

private theorem EVℂ_diamondLambda_period (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (δ : ↥(CohCarrier.GammaH N ⊥)) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (diamondLambda N d (periodLatticeElement N δ))) φ =
      periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (periodLatticeElement N δ))
        (diagEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) φ) := by
  rw [diamondLambda_period, EVℂ_apply_diamondRaw_perHom]
  rw [EVℂ_period, diagEnd_diamond_coe]
  rw [← CohCarrier.diamondL_eq_diamondRaw (M := N) (H := ⊥) (𝒪 := ℂ) d
    (CohCarrier.gammaLift N d) (CohCarrier.gamma0Units_gammaLift d)]

private theorem EVℂ_heckeTLambda_apply (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (lam : PeriodLatticeOfBot N) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM lam)) φ =
      periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] lam)
        (diagEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) φ) := by
  classical
  have hmem : lam ∈ Submodule.span ℤ (Set.range (periodLatticeElement N)) := by
    rw [span_perL_eq_top]
    exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨δ, rfl⟩ := hx
      exact EVℂ_heckeTLambda_period N hℓ hℓM δ φ
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [map_add (heckeTLambda N hℓ hℓM) x y,
        TensorProduct.tmul_add, TensorProduct.tmul_add,
        map_add (periodLatticeComplexEquiv N) _ _, map_add (periodLatticeComplexEquiv N) _ _,
        LinearMap.add_apply, LinearMap.add_apply, ihx, ihy]
  | smul n x hx ih =>
      rw [map_zsmul (heckeTLambda N hℓ hℓM) n x]
      rw [TensorProduct.tmul_smul (r := n), TensorProduct.tmul_smul (r := n)]
      rw [map_zsmul (periodLatticeComplexEquiv N) n, map_zsmul (periodLatticeComplexEquiv N) n]
      change n • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM x)) φ) =
        n • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] x)
          (diagEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) φ))
      exact congrArg (n • ·) ih

private theorem EVℂ_diamondLambda_apply (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (lam : PeriodLatticeOfBot N) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (diamondLambda N d lam)) φ =
      periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] lam)
        (diagEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) φ) := by
  classical
  have hmem : lam ∈ Submodule.span ℤ (Set.range (periodLatticeElement N)) := by
    rw [span_perL_eq_top]
    exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨δ, rfl⟩ := hx
      exact EVℂ_diamondLambda_period N d δ φ
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [map_add (diamondLambda N d) x y,
        TensorProduct.tmul_add, TensorProduct.tmul_add,
        map_add (periodLatticeComplexEquiv N) _ _, map_add (periodLatticeComplexEquiv N) _ _,
        LinearMap.add_apply, LinearMap.add_apply, ihx, ihy]
  | smul n x hx ih =>
      rw [map_zsmul (diamondLambda N d) n x]
      rw [TensorProduct.tmul_smul (r := n), TensorProduct.tmul_smul (r := n)]
      rw [map_zsmul (periodLatticeComplexEquiv N) n, map_zsmul (periodLatticeComplexEquiv N) n]
      change n • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (diamondLambda N d x)) φ) =
        n • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] x)
          (diagEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) φ))
      exact congrArg (n • ·) ih

private theorem EVℂ_heckeTLambda_cast (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (c : ℂ) (lam : PeriodLatticeOfBot N) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM lam)) φ =
      periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] lam)
        (diagEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) φ) := by
  have h1 : c ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM lam) =
      c • (1 ⊗ₜ[ℤ] heckeTLambda N hℓ hℓM lam) := by
    rw [TensorProduct.smul_tmul']; simp
  have h2 : c ⊗ₜ[ℤ] lam = c • (1 ⊗ₜ[ℤ] lam) := by
    rw [TensorProduct.smul_tmul']; simp
  rw [h1, h2, map_smul (periodLatticeComplexEquiv N), map_smul (periodLatticeComplexEquiv N),
    LinearMap.smul_apply, LinearMap.smul_apply]
  change c • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM lam)) φ) =
    c • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] lam)
      (diagEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) φ))
  rw [EVℂ_heckeTLambda_apply]

private theorem EVℂ_diamondLambda_cast (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (c : ℂ) (lam : PeriodLatticeOfBot N) (φ : complexParabolicHomsHecke N) :
    periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] (diamondLambda N d lam)) φ =
      periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] lam)
        (diagEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) φ) := by
  have h1 : c ⊗ₜ[ℤ] (diamondLambda N d lam) =
      c • (1 ⊗ₜ[ℤ] diamondLambda N d lam) := by
    rw [TensorProduct.smul_tmul']; simp
  have h2 : c ⊗ₜ[ℤ] lam = c • (1 ⊗ₜ[ℤ] lam) := by
    rw [TensorProduct.smul_tmul']; simp
  rw [h1, h2, map_smul (periodLatticeComplexEquiv N), map_smul (periodLatticeComplexEquiv N),
    LinearMap.smul_apply, LinearMap.smul_apply]
  change c • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] (diamondLambda N d lam)) φ) =
    c • (periodLatticeComplexEquiv N (1 ⊗ₜ[ℤ] lam)
      (diagEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) φ))
  rw [EVℂ_diamondLambda_apply]

def diagDualEnd (N : ℕ) [NeZero N] (T : Module.End ℂ (S2 N)) :
    Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)) :=
  (LinearMap.prodMap T T).dualMap

noncomputable def periodComplexEquiv (N : ℕ) [NeZero N] :
    ℂ ⊗[ℤ] PeriodLatticeOfBot N ≃ₗ[ℂ] Module.Dual ℂ (S2 N × S2 N) :=
  (periodLatticeComplexEquiv N).trans (eichlerShimuraEquiv N).dualMap

theorem periodComplexEquiv_heckeTLambda (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (c : ℂ) (lam : PeriodLatticeOfBot N) :
    periodComplexEquiv N (c ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM lam)) =
      diagDualEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM)
        (periodComplexEquiv N (c ⊗ₜ[ℤ] lam)) := by
  apply LinearMap.ext
  intro z
  change periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] (heckeTLambda N hℓ hℓM lam)) (eichlerShimuraEquiv N z) =
    periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] lam) (eichlerShimuraEquiv N (LinearMap.prodMap
      (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM)
      (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) z))
  rw [← diagEnd_apply N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM)]
  exact EVℂ_heckeTLambda_cast N hℓ hℓM c lam _

theorem periodComplexEquiv_diamondLambda (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (c : ℂ) (lam : PeriodLatticeOfBot N) :
    periodComplexEquiv N (c ⊗ₜ[ℤ] (diamondLambda N d lam)) =
      diagDualEnd N (CuspForm.diamondLinH (H := ⊥) 2 d)
        (periodComplexEquiv N (c ⊗ₜ[ℤ] lam)) := by
  apply LinearMap.ext
  intro z
  change periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] (diamondLambda N d lam)) (eichlerShimuraEquiv N z) =
    periodLatticeComplexEquiv N (c ⊗ₜ[ℤ] lam) (eichlerShimuraEquiv N (LinearMap.prodMap
      (CuspForm.diamondLinH (H := ⊥) 2 d)
      (CuspForm.diamondLinH (H := ⊥) 2 d) z))
  rw [← diagEnd_apply N (CuspForm.diamondLinH (H := ⊥) 2 d)]
  exact EVℂ_diamondLambda_cast N d c lam _

end ModularCurve.Hecke

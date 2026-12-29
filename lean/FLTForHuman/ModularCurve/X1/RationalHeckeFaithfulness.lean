/-
Faithfulness of the rational Hecke representation on `J₁(M)` up to annihilators:
if a family `t : ι → HeckeAlgOne` is `ℤ`-linearly independent modulo
`Module.annihilator HeckeAlgOne (JOne M)`, then the rational Hecke operators
`rationalHeckeRepOne p (JOne M) (t i)` are `ℚ_[p]`-linearly independent.

This is the pin's
`P2M/Sol/S_ModularCurve_linearIndependent_rationalHeckeRepOne_of_linearIndependent.lean`
(875 lines, pinned `aa2d8b3`), assembled on the landed algebraic Abel–Jacobi
quotient (`ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf`)
and the period-lattice basis, through the torsion `divisionLevelMap`/`ψ`/`φ₂` model of the
`p`-adic Tate module and the `J₁(M) ≃⁺ J_H(M, ⊥)` operator dictionary.

The pin's `set_option maxHeartbeats`/`synthInstance.maxHeartbeats` caps and its
`attribute [-instance]`/`attribute [-simp]` preludes are not transcribed; the
`IsMulCommutative` instance for the generated Hecke algebra is supplied locally.
All pin helper blocks are kept `private`; only the headline is public.

spec-pin: Theorems/Thm_ModularCurve_linearIndependent_rationalHeckeRepOne_of_linearIndependent.lean
spec-pin: P2M/Sol/S_ModularCurve_linearIndependent_rationalHeckeRepOne_of_linearIndependent.lean
-/
module

public import FLTForHuman.ModularCurve.Period.JHPeriodLatticeQuotient
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.X1.HeckeModule
public import FLTForHuman.ModularCurve.X1.Pic0Correspondence
public import FLTForHuman.ModularCurve.X1.JHOperatorMatching
public import FLTForHuman.ModularCurve.X1.Inputs
public import FLTForHuman.ModularCurve.X1.DiamondLift
public import FLTForHuman.Hecke.PeriodLatticeStability
public import FLTForHuman.Hecke.WeightTwoPrimitiveBasis
public import FLTForHuman.ModularCurve.X1.BaseChangeCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace ModularCurve

namespace RationalHeckeFaithful

open ModularCurve

section Functorial

variable {p : ℕ} [Fact p.Prime] {M M' M'' : Type} [AddCommGroup M] [AddCommGroup M']
  [AddCommGroup M'']

def padicTateModuleMap (p : ℕ) [Fact p.Prime] (f : M →+ M') : TateModule p M →ₗ[ℤ_[p]] TateModule p M' where
  toFun x := ⟨fun n => f ((x : ℕ → M) n), fun n =>
    ⟨by rw [← map_zsmul, TateModule.torsion, map_zero],
     by rw [← map_zsmul, TateModule.compat]⟩⟩
  map_add' x y := Subtype.ext (funext fun n => by
    show f (((x + y : TateModule p M) : ℕ → M) n) = f ((x : ℕ → M) n) + f ((y : ℕ → M) n)
    rw [TateModule.coe_add, Pi.add_apply, map_add])
  map_smul' a x := Subtype.ext (funext fun n => by
    show f (((a • x : TateModule p M) : ℕ → M) n) =
      (((a • (⟨fun n => f ((x : ℕ → M) n), _⟩ : TateModule p M')) : TateModule p M') : ℕ → M') n
    rw [TateModule.smul_apply, TateModule.smul_apply, map_zsmul])

private theorem coe_tateMap_apply (f : M →+ M') (x : TateModule p M) (n : ℕ) :
    ((padicTateModuleMap p f x : TateModule p M') : ℕ → M') n = f ((x : ℕ → M) n) := rfl

theorem tateMap_comp_apply (f : M →+ M') (g : M' →+ M'') (x : TateModule p M) :
    padicTateModuleMap p (g.comp f) x = padicTateModuleMap p g (padicTateModuleMap p f x) :=
  Subtype.ext (funext fun _ => rfl)

private theorem tateMap_injective (f : M →+ M') (hf : Function.Injective f) :
    Function.Injective (padicTateModuleMap p f) := by
  intro x y h
  refine Subtype.ext (funext fun n => hf ?_)
  exact congrArg (fun z : TateModule p M' => (z : ℕ → M') n) h

private theorem tateMap_surjective (f : M →+ M') (hf : Function.Injective f)
    (hsurj : ∀ y : M', IsOfFinAddOrder y → y ∈ f.range) :
    Function.Surjective (padicTateModuleMap p f) := by
  intro y
  have hfin : ∀ n, IsOfFinAddOrder ((y : ℕ → M') n) := fun n => by
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).mpr ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact TateModule.torsion y n
  choose x hx using fun n => (AddMonoidHom.mem_range).1 (hsurj _ (hfin n))
  refine ⟨⟨x, fun n => ⟨hf ?_, hf ?_⟩⟩, Subtype.ext (funext fun n => hx n)⟩
  · rw [map_zsmul, hx, map_zero, TateModule.torsion]
  · rw [map_zsmul, hx, hx, TateModule.compat]

private def tateEquivOfInjective (f : M →+ M') (hf : Function.Injective f)
    (hsurj : ∀ y : M', IsOfFinAddOrder y → y ∈ f.range) :
    TateModule p M ≃ₗ[ℤ_[p]] TateModule p M' :=
  LinearEquiv.ofBijective (padicTateModuleMap p f) ⟨tateMap_injective f hf, tateMap_surjective f hf hsurj⟩

private theorem tateEquivOfInjective_apply (f : M →+ M') (hf : Function.Injective f)
    (hsurj : ∀ y : M', IsOfFinAddOrder y → y ∈ f.range) (x : TateModule p M) :
    tateEquivOfInjective f hf hsurj x = padicTateModuleMap p f x := rfl

private theorem tateMap_naturality (u : M →+ M') (S : M →+ M) (T : M' →+ M')
    (h : ∀ m, u (S m) = T (u m)) (x : TateModule p M) :
    padicTateModuleMap p u (padicTateModuleMap p S x) = padicTateModuleMap p T (padicTateModuleMap p u x) :=
  Subtype.ext (funext fun _ => h _)

end Functorial

section Torus

open Module

variable {K : Type} [Field K] [CharZero K] {V : Type} [AddCommGroup V] [Module K V]
variable (K) (p : ℕ) [Fact p.Prime] (Λ : Submodule ℤ V)

private theorem natCast_ne_zero_K : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

def divisionLevelMap (n : ℕ) : V →+ V ⧸ Λ where
  toFun v := Submodule.Quotient.mk ((((p : K) ^ n)⁻¹) • v)
  map_zero' := by rw [smul_zero, Submodule.Quotient.mk_zero]
  map_add' v w := by rw [smul_add, Submodule.Quotient.mk_add]

omit [CharZero K] [Fact p.Prime] in
private theorem divLevel_apply (n : ℕ) (v : V) :
    divisionLevelMap K p Λ n v = Submodule.Quotient.mk ((((p : K) ^ n)⁻¹) • v) := rfl

omit [CharZero K] [Fact p.Prime] in
private theorem natCast_pow_zsmul_eq (n : ℕ) (v : V) : (((p ^ n : ℕ) : ℤ) • v) = ((p : K) ^ n) • v := by
  rw [Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]

omit [CharZero K] [Fact p.Prime] in
private theorem natCast_zsmul_eq (v : V) : (((p : ℕ) : ℤ) • v) = (p : K) • v := by
  rw [Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul K]

private theorem divLevel_natCast_pow_smul (n : ℕ) (v : V) :
    divisionLevelMap K p Λ n (((p ^ n : ℕ) : ℤ) • v) = Submodule.Quotient.mk v := by
  rw [divLevel_apply, natCast_pow_zsmul_eq K p, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n (natCast_ne_zero_K K p)), one_smul]

private theorem divLevel_succ_natCast_smul (n : ℕ) (v : V) :
    divisionLevelMap K p Λ (n + 1) (((p : ℕ) : ℤ) • v) = divisionLevelMap K p Λ n v := by
  rw [divLevel_apply, divLevel_apply, natCast_zsmul_eq K p, smul_smul, pow_succ, mul_inv,
    inv_mul_cancel_right₀ (natCast_ne_zero_K K p)]

omit [CharZero K] [Fact p.Prime] in
theorem divLevel_zero (v : V) : divisionLevelMap K p Λ 0 v = Submodule.Quotient.mk v := by
  rw [divLevel_apply, pow_zero, inv_one, one_smul]

private theorem divLevel_coe_eq_of_eq_add (n : ℕ) (l₁ l₂ μ : Λ) (h : l₁ = l₂ + ((p ^ n : ℕ) : ℤ) • μ) :
    divisionLevelMap K p Λ n (l₁ : V) = divisionLevelMap K p Λ n (l₂ : V) := by
  rw [h, Submodule.coe_add, Submodule.coe_smul, map_add, divLevel_natCast_pow_smul,
    (Submodule.Quotient.mk_eq_zero Λ).2 μ.2, add_zero]

private def iota : Λ →ₗ[ℤ] TateModule p (V ⧸ Λ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun l => ⟨fun n => divisionLevelMap K p Λ n (l : V), fun n =>
        ⟨by rw [← map_zsmul, divLevel_natCast_pow_smul, (Submodule.Quotient.mk_eq_zero Λ).2 l.2],
         by rw [← map_zsmul, divLevel_succ_natCast_smul]⟩⟩
      map_zero' := Subtype.ext (funext fun n => by
        show divisionLevelMap K p Λ n ((0 : Λ) : V) = ((0 : TateModule p (V ⧸ Λ)) : ℕ → V ⧸ Λ) n
        rw [Submodule.coe_zero, map_zero, TateModule.coe_zero, Pi.zero_apply])
      map_add' := fun l m => Subtype.ext (funext fun n => by
        show divisionLevelMap K p Λ n ((l + m : Λ) : V) = divisionLevelMap K p Λ n (l : V) + divisionLevelMap K p Λ n (m : V)
        rw [Submodule.coe_add, map_add]) }

private theorem coe_iota_apply (l : Λ) (n : ℕ) :
    ((iota K p Λ l : TateModule p (V ⧸ Λ)) : ℕ → V ⧸ Λ) n = divisionLevelMap K p Λ n (l : V) := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ Λ)

private def psi : (ι → ℤ_[p]) →ₗ[ℤ_[p]] TateModule p (V ⧸ Λ) :=
  ∑ i, (LinearMap.proj i : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]).smulRight (iota K p Λ (b i))

omit [DecidableEq ι] in
private theorem psi_apply (c : ι → ℤ_[p]) : psi K p Λ b c = ∑ i, c i • iota K p Λ (b i) := by
  simp only [psi, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

private def lam (c : ι → ℤ_[p]) (n : ℕ) : Λ := ∑ i, (((c i).appr n : ℕ) : ℤ) • b i

omit [DecidableEq ι] in
private theorem coe_psi_apply (c : ι → ℤ_[p]) (n : ℕ) :
    ((psi K p Λ b c : TateModule p (V ⧸ Λ)) : ℕ → V ⧸ Λ) n = divisionLevelMap K p Λ n (lam p Λ b c n : V) := by
  rw [psi_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, lam, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TateModule.smul_apply, coe_iota_apply, ← map_zsmul, Submodule.coe_smul]

omit [DecidableEq ι] in
private theorem equivFun_lam (c : ι → ℤ_[p]) (n : ℕ) (i : ι) :
    b.equivFun (lam p Λ b c n) i = (((c i).appr n : ℕ) : ℤ) := by
  have : lam p Λ b c n = b.equivFun.symm fun i => (((c i).appr n : ℕ) : ℤ) := by
    rw [Basis.equivFun_symm_apply]; rfl
  rw [this, LinearEquiv.apply_symm_apply]

private theorem exists_eq_smul_of_divLevel_eq_zero (n : ℕ) (l : Λ)
    (h : divisionLevelMap K p Λ n (l : V) = 0) : ∃ μ : Λ, l = ((p ^ n : ℕ) : ℤ) • μ := by
  rw [divLevel_apply, Submodule.Quotient.mk_eq_zero] at h
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, natCast_pow_zsmul_eq K p, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero n (natCast_ne_zero_K K p)), one_smul]

omit [DecidableEq ι] in
private theorem psi_injective : Function.Injective (psi K p Λ b) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  funext i
  refine (PadicInt.ext_of_toZModPow).1 fun n => ?_
  rw [Pi.zero_apply, map_zero, TateModule.toZModPow_eq_appr]
  have hn : ((psi K p Λ b c : TateModule p (V ⧸ Λ)) : ℕ → V ⧸ Λ) n = 0 := by
    rw [hc, TateModule.coe_zero, Pi.zero_apply]
  rw [coe_psi_apply] at hn
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_divLevel_eq_zero K p Λ n _ hn
  have hi := equivFun_lam p Λ b c n i
  rw [hμ, map_zsmul, Pi.smul_apply, smul_eq_mul] at hi
  have : (((((c i).appr n : ℕ) : ℤ)) : ZMod (p ^ n)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨_, hi.symm⟩
  rwa [Int.cast_natCast] at this

omit [DecidableEq ι] in
private theorem psi_surjective : Function.Surjective (psi K p Λ b) := by
  intro x
  have hp : p.Prime := Fact.out

  choose v hv using fun n => Submodule.Quotient.mk_surjective Λ ((x : ℕ → V ⧸ Λ) n)

  have hΛ : ∀ n, (((p ^ n : ℕ) : ℤ) • v n) ∈ Λ := fun n => by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Submodule.mkQ Λ (((p ^ n : ℕ) : ℤ) • v n) = 0
    rw [map_zsmul, Submodule.mkQ_apply, hv]
    exact TateModule.torsion x n

  have hδ : ∀ n, (((p : ℕ) : ℤ) • v (n + 1) - v n) ∈ Λ := fun n => by
    rw [← Submodule.Quotient.eq]
    change Submodule.mkQ Λ (((p : ℕ) : ℤ) • v (n + 1)) = Submodule.Quotient.mk (v n)
    rw [map_zsmul, Submodule.mkQ_apply, hv, hv]
    exact TateModule.compat x n
  set L : ℕ → Λ := fun n => ⟨_, hΛ n⟩ with hL
  set δ : ℕ → Λ := fun n => ⟨_, hδ n⟩ with hδdef
  have hLsucc : ∀ n, L (n + 1) = L n + ((p ^ n : ℕ) : ℤ) • δ n := fun n => by
    refine Subtype.ext ?_
    simp only [hL, hδdef, Submodule.coe_add, Submodule.coe_smul, smul_sub, smul_smul]
    push_cast
    rw [pow_succ, add_sub_cancel]
  set a : ℕ → ι → ℤ := fun n => b.equivFun (L n) with ha
  have hdvd : ∀ i n, (p : ℤ) ^ n ∣ a (n + 1) i - a n i := fun i n => by
    refine ⟨b.equivFun (δ n) i, ?_⟩
    rw [ha]
    dsimp only
    rw [hLsucc, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      Nat.cast_pow]
  let c : ι → ℤ_[p] := fun i =>
    PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => a n i) p (hdvd i))
  have hc : ∀ i n, PadicInt.toZModPow n (c i) = (a n i : ZMod (p ^ n)) := fun i n =>
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => a n i) p (hdvd i) n
  refine ⟨c, Subtype.ext (funext fun n => ?_)⟩
  rw [coe_psi_apply, ← hv, ← divLevel_natCast_pow_smul K p Λ n (v n)]
  change divisionLevelMap K p Λ n (lam p Λ b c n : V) = divisionLevelMap K p Λ n (L n : V)

  have hcoef : ∀ i, ∃ e : ℤ, (((c i).appr n : ℕ) : ℤ) - a n i = ((p ^ n : ℕ) : ℤ) * e := fun i => by
    have h1 : ((a n i : ℤ) : ZMod (p ^ n)) = ((((c i).appr n : ℕ) : ℤ) : ZMod (p ^ n)) := by
      rw [Int.cast_natCast, ← TateModule.toZModPow_eq_appr, hc]
    obtain ⟨e, he⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    exact ⟨e, he⟩
  choose e he using hcoef
  refine divLevel_coe_eq_of_eq_add K p Λ n _ _ (∑ i, e i • b i) ?_
  apply b.equivFun.injective
  funext i
  rw [equivFun_lam, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← sub_eq_iff_eq_add', he]
  congr 1
  have : (∑ j, e j • b j) = b.equivFun.symm e := (Basis.equivFun_symm_apply b e).symm
  rw [this, LinearEquiv.apply_symm_apply]

private def psiEquiv : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] TateModule p (V ⧸ Λ) :=
  LinearEquiv.ofBijective (psi K p Λ b) ⟨psi_injective K p Λ b, psi_surjective K p Λ b⟩

private def phi2 : ℤ_[p] ⊗[ℤ] Λ ≃ₗ[ℤ_[p]] TateModule p (V ⧸ Λ) :=
  (Algebra.TensorProduct.basis ℤ_[p] b).equivFun.trans (psiEquiv K p Λ b)

private theorem phi2_toLinearMap_eq :
    (phi2 K p Λ b).toLinearMap = (iota K p Λ).liftBaseChange ℤ_[p] := by
  refine (Algebra.TensorProduct.basis ℤ_[p] b).ext fun i => ?_
  rw [LinearEquiv.coe_coe, Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul,
    one_smul, ← Algebra.TensorProduct.basis_apply, phi2, LinearEquiv.trans_apply, psiEquiv]
  change psi K p Λ b ((Algebra.TensorProduct.basis ℤ_[p] b).equivFun
    ((Algebra.TensorProduct.basis ℤ_[p] b) i)) = iota K p Λ (b i)
  rw [psi_apply]
  rw [Finset.sum_eq_single i]
  · rw [Basis.equivFun_self, ite_eq_left rfl, one_smul]
  · intro j _ hji
    rw [Basis.equivFun_self, ite_eq_right (Ne.symm hji), zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem phi2_tmul (a : ℤ_[p]) (l : Λ) : phi2 K p Λ b (a ⊗ₜ l) = a • iota K p Λ l := by
  rw [← LinearEquiv.coe_coe, phi2_toLinearMap_eq, LinearMap.liftBaseChange_tmul]

variable (T : V →ₗ[K] V) (hT : ∀ v ∈ Λ, T v ∈ Λ)

private def quotEnd : V ⧸ Λ →+ V ⧸ Λ :=
  (Λ.mapQ Λ T.toAddMonoidHom.toIntLinearMap fun v hv => hT v hv).toAddMonoidHom

omit [CharZero K] in
private theorem quotEnd_mk (v : V) :
    quotEnd K Λ T hT (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v) := rfl

omit [CharZero K] [Fact p.Prime] in
private theorem quotEnd_divLevel (n : ℕ) (v : V) :
    quotEnd K Λ T hT (divisionLevelMap K p Λ n v) = divisionLevelMap K p Λ n (T v) := by
  rw [divLevel_apply, divLevel_apply, quotEnd_mk, LinearMap.map_smul]

variable (TΛ : Λ →ₗ[ℤ] Λ)

private theorem iota_restrict (hTΛ : ∀ l : Λ, ((TΛ l : Λ) : V) = T l) (l : Λ) :
    iota K p Λ (TΛ l) = padicTateModuleMap p (quotEnd K Λ T hT) (iota K p Λ l) :=
  Subtype.ext (funext fun n => by
    rw [coe_iota_apply, coe_tateMap_apply, coe_iota_apply, hTΛ, quotEnd_divLevel])

private theorem phi2_baseChange (hTΛ : ∀ l : Λ, ((TΛ l : Λ) : V) = T l) (z : ℤ_[p] ⊗[ℤ] Λ) :
    phi2 K p Λ b (TΛ.baseChange ℤ_[p] z) = padicTateModuleMap p (quotEnd K Λ T hT) (phi2 K p Λ b z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a l =>
      rw [LinearMap.baseChange_tmul, phi2_tmul, phi2_tmul, iota_restrict K p Λ T hT TΛ hTΛ, map_smul]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem assemble (hTΛ : ∀ l : Λ, ((TΛ l : Λ) : V) = T l)
    {M : Type} [AddCommGroup M] (u : M →+ V ⧸ Λ) (hu : Function.Injective u)
    (htors : ∀ y, IsOfFinAddOrder y → y ∈ u.range) (S : M →+ M)
    (hS : ∀ m, u (S m) = quotEnd K Λ T hT (u m)) (x y : TateModule p M)
    (hy : ∀ n, (y : ℕ → M) n = S ((x : ℕ → M) n)) :
    ((tateEquivOfInjective u hu htors).trans (phi2 K p Λ b).symm) y =
      TΛ.baseChange ℤ_[p] (((tateEquivOfInjective u hu htors).trans (phi2 K p Λ b).symm) x) := by
  have hy' : y = padicTateModuleMap p S x := Subtype.ext (funext hy)
  subst hy'
  apply (phi2 K p Λ b).injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    phi2_baseChange K p Λ b T hT TΛ hTΛ, LinearEquiv.apply_symm_apply,
    tateEquivOfInjective_apply, tateEquivOfInjective_apply]
  exact tateMap_naturality u S _ hS x

end Torus

section LinAlg

private theorem linearIndependent_of_ker_le {R M M₁ M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (f : M →ₗ[R] M₁) (g : M →ₗ[R] M₂) (hker : ∀ m, f m = 0 → g m = 0)
    {ι : Type*} (v : ι → M) (h : LinearIndependent R (fun i => g (v i))) :
    LinearIndependent R (fun i => f (v i)) := by
  rw [linearIndependent_iff] at h ⊢
  intro l hl
  apply h l
  have h1 : Finsupp.linearCombination R (fun i => f (v i)) l = f (Finsupp.linearCombination R v l) :=
    (Finsupp.apply_linearCombination R f v l).symm
  have h2 : Finsupp.linearCombination R (fun i => g (v i)) l = g (Finsupp.linearCombination R v l) :=
    (Finsupp.apply_linearCombination R g v l).symm
  rw [h2]
  exact hker _ (h1 ▸ hl)

variable {n : ℕ}

private def flat (K : Type) [CommRing K] : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n × Fin n → K) where
  toFun A := fun ij => A ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ker_flat (K : Type) [CommRing K] : LinearMap.ker (flat (n := n) K) = ⊥ := by
  refine LinearMap.ker_eq_bot.mpr ?_
  intro A B h
  ext i j
  exact congrFun h (i, j)

private theorem linearIndependent_padic_of_int (p : ℕ) [Fact p.Prime] {ι : Type*}
    (v : ι → Matrix (Fin n) (Fin n) ℤ) (hv : LinearIndependent ℤ v) :
    LinearIndependent ℚ_[p] (fun i => (v i).map (Int.cast : ℤ → ℚ_[p])) := by
  have h1 : LinearIndependent ℤ (fun i => flat ℤ (v i)) := hv.map' (flat ℤ) (ker_flat ℤ)
  have h2 : LinearIndependent ℚ_[p] (fun i => (algebraMap ℤ ℚ_[p]) ∘ (flat ℤ (v i))) :=
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ_[p])).mpr h1
  have h3 : (fun i => (algebraMap ℤ ℚ_[p]) ∘ (flat ℤ (v i))) =
      fun i => flat ℚ_[p] ((v i).map (Int.cast : ℤ → ℚ_[p])) := by
    funext i; funext ij
    rfl
  rw [h3] at h2
  exact LinearIndependent.of_comp (flat ℚ_[p]) h2

end LinAlg

section Tate

variable (p : ℕ) [Fact p.Prime] (J : Type) [AddCommGroup J] [Module HeckeAlgOne J]
variable {Λ : Type} [AddCommGroup Λ] (ρΛ : HeckeAlgOne →+* Module.End ℤ Λ)
variable {n : ℕ} (bΛ : Module.Basis (Fin n) ℤ Λ)

def heckeMatrixInt : HeckeAlgOne →+* Matrix (Fin n) (Fin n) ℤ :=
  (LinearMap.toMatrixAlgEquiv bΛ).toRingEquiv.toRingHom.comp ρΛ

theorem M_apply (t : HeckeAlgOne) : heckeMatrixInt ρΛ bΛ t = LinearMap.toMatrix bΛ bΛ (ρΛ t) := rfl

def heckeMatrixPadic : HeckeAlgOne →+* Matrix (Fin n) (Fin n) ℚ_[p] :=
  ((Int.castRingHom ℚ_[p]).mapMatrix).comp (heckeMatrixInt ρΛ bΛ)

theorem Mp_apply (t : HeckeAlgOne) : heckeMatrixPadic p ρΛ bΛ t = (heckeMatrixInt ρΛ bΛ t).map (Int.cast : ℤ → ℚ_[p]) := rfl

variable (e₁ : TateModule p J ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] Λ)

private def E1 : RationalTateModule p J ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] Λ) :=
  e₁.baseChange ℤ_[p] ℚ_[p] _ _

private def E2 : ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] Λ) ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℤ] Λ :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] Λ

private def E3 : ℚ_[p] ⊗[ℤ] Λ ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]) :=
  (Algebra.TensorProduct.basis ℚ_[p] bΛ).equivFun

private def E : RationalTateModule p J ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]) :=
  (E1 p J e₁).trans ((E2 p).trans (E3 p bΛ))

private theorem E1_equivariant (t : HeckeAlgOne)
    (he : ∀ t x, e₁ (tateHeckeRepOne p J t x) = (ρΛ t).baseChange ℤ_[p] (e₁ x))
    (v : RationalTateModule p J) :
    E1 p J e₁ (rationalHeckeRepOne p J t v) =
      ((ρΛ t).baseChange ℤ_[p]).baseChange ℚ_[p] (E1 p J e₁ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    simp [E1, rationalHeckeRepOne_tmul, LinearEquiv.baseChange, he]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem E2_equivariant (t : HeckeAlgOne) (v : ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] Λ)) :
    E2 p (((ρΛ t).baseChange ℤ_[p]).baseChange ℚ_[p] v) = (ρΛ t).baseChange ℚ_[p] (E2 p v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    induction x using TensorProduct.inductionOn with
    | tmul b y => simp [E2]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy, map_add]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem E3_equivariant (t : HeckeAlgOne) (v : ℚ_[p] ⊗[ℤ] Λ) :
    E3 p bΛ ((ρΛ t).baseChange ℚ_[p] v) = (heckeMatrixPadic p ρΛ bΛ t).mulVec (E3 p bΛ v) := by
  have h := LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis ℚ_[p] bΛ)
    (Algebra.TensorProduct.basis ℚ_[p] bΛ) ((ρΛ t).baseChange ℚ_[p]) v
  rw [LinearMap.toMatrix_baseChange] at h
  simp only [E3, Module.Basis.equivFun_apply]
  rw [← h]
  congr 1

private theorem E_equivariant
    (he : ∀ t x, e₁ (tateHeckeRepOne p J t x) = (ρΛ t).baseChange ℤ_[p] (e₁ x))
    (t : HeckeAlgOne) (v : RationalTateModule p J) :
    E p J bΛ e₁ (rationalHeckeRepOne p J t v) = (heckeMatrixPadic p ρΛ bΛ t).mulVec (E p J bΛ e₁ v) := by
  simp only [E, LinearEquiv.trans_apply]
  rw [E1_equivariant p J ρΛ e₁ t he, E2_equivariant, E3_equivariant]

private def Δ : Module.End ℚ_[p] (RationalTateModule p J) →ₗ[ℚ_[p]] Matrix (Fin n) (Fin n) ℚ_[p] :=
  (LinearMap.toMatrix' : ((Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])) ≃ₗ[ℚ_[p]] _).toLinearMap ∘ₗ
    ((E p J bΛ e₁).conj : Module.End ℚ_[p] (RationalTateModule p J) ≃ₗ[ℚ_[p]] _).toLinearMap

omit [Module HeckeAlgOne J] in
private theorem Δ_apply (f : Module.End ℚ_[p] (RationalTateModule p J)) :
    Δ p J bΛ e₁ f =
      LinearMap.toMatrix' (((E p J bΛ e₁).toLinearMap ∘ₗ f) ∘ₗ (E p J bΛ e₁).symm.toLinearMap) := by
  simp only [Δ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.conj_apply]

private theorem Δ_rationalHeckeRepOne
    (he : ∀ t x, e₁ (tateHeckeRepOne p J t x) = (ρΛ t).baseChange ℤ_[p] (e₁ x)) (t : HeckeAlgOne) :
    Δ p J bΛ e₁ (rationalHeckeRepOne p J t) = heckeMatrixPadic p ρΛ bΛ t := by
  have hconj : ((E p J bΛ e₁).toLinearMap ∘ₗ rationalHeckeRepOne p J t) ∘ₗ (E p J bΛ e₁).symm.toLinearMap
      = Matrix.toLin' (heckeMatrixPadic p ρΛ bΛ t) := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Matrix.toLin'_apply]
    rw [E_equivariant p J ρΛ bΛ e₁ he, LinearEquiv.apply_symm_apply]
  rw [Δ_apply, hconj, LinearMap.toMatrix'_toLin']

private theorem linearIndependent_rationalHeckeRepOne_of_matrix
    (he : ∀ t x, e₁ (tateHeckeRepOne p J t x) = (ρΛ t).baseChange ℤ_[p] (e₁ x))
    {ι : Type*} (t : ι → HeckeAlgOne)
    (h : LinearIndependent ℚ_[p] (fun i => heckeMatrixPadic p ρΛ bΛ (t i))) :
    LinearIndependent ℚ_[p] (fun i => rationalHeckeRepOne p J (t i)) := by
  have h' : LinearIndependent ℚ_[p] (fun i => Δ p J bΛ e₁ (rationalHeckeRepOne p J (t i))) := by
    have hfun : (fun i => Δ p J bΛ e₁ (rationalHeckeRepOne p J (t i))) = fun i => heckeMatrixPadic p ρΛ bΛ (t i) := by
      funext i; exact Δ_rationalHeckeRepOne p J ρΛ bΛ e₁ he (t i)
    rw [hfun]; exact h
  exact LinearIndependent.of_comp (Δ p J bΛ e₁) h'

end Tate

section Restrict

variable {K : Type} [Field K] {D : Type} [AddCommGroup D] [Module K D]
variable (Λ : Submodule ℤ D) (ρD : HeckeAlgOne →+* Module.End K D)
  (hst : ∀ (t : HeckeAlgOne), ∀ v ∈ Λ, ρD t v ∈ Λ)

private def resΛ (t : HeckeAlgOne) : Λ →ₗ[ℤ] Λ :=
  ((ρD t).restrictScalars ℤ).restrict (p := Λ) (q := Λ) (fun v hv => hst t v hv)

private theorem coe_resΛ_apply (t : HeckeAlgOne) (l : Λ) : ((resΛ Λ ρD hst t l : Λ) : D) = ρD t l := rfl

private def rhoΛ : HeckeAlgOne →+* Module.End ℤ Λ where
  toFun := resΛ Λ ρD hst
  map_one' := by
    refine LinearMap.ext fun l => Subtype.ext ?_
    rw [coe_resΛ_apply, map_one]; rfl
  map_mul' s t := by
    refine LinearMap.ext fun l => Subtype.ext ?_
    rw [coe_resΛ_apply, map_mul]; rfl
  map_zero' := by
    refine LinearMap.ext fun l => Subtype.ext ?_
    rw [coe_resΛ_apply, map_zero]; rfl
  map_add' s t := by
    refine LinearMap.ext fun l => Subtype.ext ?_
    rw [coe_resΛ_apply, map_add]; rfl

private theorem coe_rhoΛ_apply (t : HeckeAlgOne) (l : Λ) : ((rhoΛ Λ ρD hst t l : Λ) : D) = ρD t l := rfl

end Restrict

section Annih

variable {K : Type} [Field K] [CharZero K] {D : Type} [AddCommGroup D] [Module K D]
variable (J : Type) [AddCommGroup J] [Module HeckeAlgOne J]
variable (Λ : Submodule ℤ D) {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
  (ρD : HeckeAlgOne →+* Module.End K D)
  (hst : ∀ (t : HeckeAlgOne), ∀ v ∈ Λ, ρD t v ∈ Λ)
  (hspan : ∀ (t : HeckeAlgOne), (∀ i, ρD t ((b i : Λ) : D) = 0) → ρD t = 0)
  (u : J →+ D ⧸ Λ) (hinj : Function.Injective u)
  (hu : ∀ (t : HeckeAlgOne) (x : J) (φ : D), u x = Submodule.Quotient.mk φ → u (t • x) = Submodule.Quotient.mk (ρD t φ))

omit [CharZero K]
include hspan hinj hu in

private theorem smul_eq_zero_of_rhoΛ_eq_zero (s : HeckeAlgOne) (hs : rhoΛ Λ ρD hst s = 0) (x : J) : s • x = 0 := by
  have hD : ρD s = 0 := by
    refine hspan s fun i => ?_
    rw [← coe_rhoΛ_apply Λ ρD hst s (b i), hs, LinearMap.zero_apply, Submodule.coe_zero]
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective Λ (u x)
  have h1 : u (s • x) = 0 := by
    rw [hu s x φ hφ.symm, hD, LinearMap.zero_apply, Submodule.Quotient.mk_zero]
  exact hinj (h1.trans u.map_zero.symm)

include hspan hinj hu in

private theorem linearIndependent_M_of {ι : Type} (t : ι → HeckeAlgOne)
    (hli : LinearIndependent ℤ (fun i => Ideal.Quotient.mk (Module.annihilator HeckeAlgOne J) (t i))) :
    LinearIndependent ℤ (fun i => heckeMatrixInt (rhoΛ Λ ρD hst) b (t i)) := by
  let f : HeckeAlgOne →ₗ[ℤ] Matrix (Fin n) (Fin n) ℤ := (heckeMatrixInt (rhoΛ Λ ρD hst) b).toAddMonoidHom.toIntLinearMap
  let g : HeckeAlgOne →ₗ[ℤ] (HeckeAlgOne ⧸ Module.annihilator HeckeAlgOne J) :=
    (Ideal.Quotient.mk (Module.annihilator HeckeAlgOne J)).toAddMonoidHom.toIntLinearMap
  have hker : ∀ s, f s = 0 → g s = 0 := by
    intro s hs
    have hs' : rhoΛ Λ ρD hst s = 0 := (LinearMap.toMatrix b b).map_eq_zero_iff.mp hs
    show Ideal.Quotient.mk (Module.annihilator HeckeAlgOne J) s = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    intro x
    exact smul_eq_zero_of_rhoΛ_eq_zero J Λ b ρD hst hspan u hinj hu s hs' x
  have hli' : LinearIndependent ℤ (fun i => g (t i)) := hli
  exact linearIndependent_of_ker_le f g hker t hli'

end Annih

section BettiTate

variable (K : Type) [Field K] [CharZero K] {D : Type} [AddCommGroup D] [Module K D]
variable (p : ℕ) [Fact p.Prime] (J : Type) [AddCommGroup J] [Module HeckeAlgOne J]
variable (Λ : Submodule ℤ D) {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
  (ρD : HeckeAlgOne →+* Module.End K D)
  (hst : ∀ (t : HeckeAlgOne), ∀ v ∈ Λ, ρD t v ∈ Λ)
  (u : J →+ D ⧸ Λ) (hinj : Function.Injective u)
  (htors : ∀ y : D ⧸ Λ, IsOfFinAddOrder y → y ∈ u.range)
  (hu : ∀ (t : HeckeAlgOne) (x : J) (φ : D), u x = Submodule.Quotient.mk φ → u (t • x) = Submodule.Quotient.mk (ρD t φ))

private def e₁ : TateModule p J ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] Λ := by
  classical
  exact (tateEquivOfInjective u hinj htors).trans (phi2 K p Λ b).symm

include hu in
private theorem e₁_equivariant (t : HeckeAlgOne) (x : TateModule p J) :
    e₁ K p J Λ b u hinj htors (tateHeckeRepOne p J t x) = (rhoΛ Λ ρD hst t).baseChange ℤ_[p] (e₁ K p J Λ b u hinj htors x) := by
  classical
  have hS : ∀ m : J, u ((DistribSMul.toAddMonoidHom J t) m) = quotEnd K Λ (ρD t) (hst t) (u m) := fun m => by
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective Λ (u m)
    rw [DistribSMul.toAddMonoidHom_apply, hu t m φ hφ.symm, ← quotEnd_mk K Λ (ρD t) (hst t) φ, hφ]
  exact assemble K p Λ b (ρD t) (hst t) (rhoΛ Λ ρD hst t) (fun l => rfl) u hinj htors
    (DistribSMul.toAddMonoidHom J t) hS x (tateHeckeRepOne p J t x) (fun n => rfl)

end BettiTate

private theorem linearIndependent_rationalHeckeRepOne_of_uniformization
    (p : ℕ) [Fact p.Prime] (J : Type) [AddCommGroup J] [Module HeckeAlgOne J]
    {K : Type} [Field K] [CharZero K] {D : Type} [AddCommGroup D] [Module K D]
    (Λ : Submodule ℤ D) {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (ρD : HeckeAlgOne →+* Module.End K D)
    (hst : ∀ (t : HeckeAlgOne), ∀ v ∈ Λ, ρD t v ∈ Λ)
    (hspan : ∀ (t : HeckeAlgOne), (∀ i, ρD t ((b i : Λ) : D) = 0) → ρD t = 0)
    (u : J →+ D ⧸ Λ) (hinj : Function.Injective u)
    (htors : ∀ y : D ⧸ Λ, IsOfFinAddOrder y → y ∈ u.range)
    (hu : ∀ (t : HeckeAlgOne) (x : J) (φ : D),
      u x = Submodule.Quotient.mk φ → u (t • x) = Submodule.Quotient.mk (ρD t φ))
    {ι : Type} (t : ι → HeckeAlgOne)
    (hli : LinearIndependent ℤ (fun i =>
      Ideal.Quotient.mk (Module.annihilator HeckeAlgOne J) (t i))) :
    LinearIndependent ℚ_[p] (fun i => rationalHeckeRepOne p J (t i)) := by

  have hM : LinearIndependent ℤ (fun i => heckeMatrixInt (rhoΛ Λ ρD hst) b (t i)) :=
    linearIndependent_M_of J Λ b ρD hst hspan u hinj hu t hli

  have hMp : LinearIndependent ℚ_[p] (fun i => heckeMatrixPadic p (rhoΛ Λ ρD hst) b (t i)) :=
    linearIndependent_padic_of_int p _ hM

  exact linearIndependent_rationalHeckeRepOne_of_matrix p J (rhoΛ Λ ρD hst) b (e₁ K p J Λ b u hinj htors)
    (e₁_equivariant K p J Λ b ρD hst u hinj htors hu) t hMp

end RationalHeckeFaithful

namespace RationalHeckeInst

open ModularCurve
open scoped MatrixGroups

variable (M : ℕ) [NeZero M]

private abbrev Γ : Subgroup SL(2, ℤ) := CohCarrier.GammaH M ⊥
private abbrev D : Type := Module.Dual ℂ (CuspForm (Γ M) 2)
private abbrev Λ : Submodule ℤ (D M) := periodLatticeOf (Γ M)

private noncomputable def opF : Nat.Primes ⊕ ℕ → Module.End ℂ (CuspForm (Γ M) 2)
  | Sum.inl ℓ =>
      haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
      if h : (ℓ : ℕ) ∣ M then CuspForm.heckeULinH (M := M) (H := ⊥) 2 (ℓ : ℕ)
      else CuspForm.heckeTLinH (M := M) (H := ⊥) 2 ℓ.2 h
  | Sum.inr d => if h : Nat.Coprime d M then CuspForm.diamondLinH (M := M) (H := ⊥) 2 (ZMod.unitOfCoprime d h) else 1

private theorem opF_inl_of_dvd (ℓ : Nat.Primes) (h : (ℓ : ℕ) ∣ M) :
    opF M (Sum.inl ℓ) = (haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩; CuspForm.heckeULinH (M := M) (H := ⊥) 2 (ℓ : ℕ)) := by
  simp only [opF, dite_eq_left h]

private theorem opF_inl_of_not_dvd (ℓ : Nat.Primes) (h : ¬ (ℓ : ℕ) ∣ M) :
    opF M (Sum.inl ℓ) = (haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩; CuspForm.heckeTLinH (M := M) (H := ⊥) 2 ℓ.2 h) := by
  simp only [opF, dite_eq_right h]

private theorem opF_inr_of_isUnit (d : ℕ) (h : Nat.Coprime d M) :
    opF M (Sum.inr d) = CuspForm.diamondLinH (M := M) (H := ⊥) 2 (ZMod.unitOfCoprime d h) := by
  simp only [opF, dite_eq_left h]

private theorem opF_inr_of_not_isUnit (d : ℕ) (h : ¬ Nat.Coprime d M) : opF M (Sum.inr d) = 1 := by
  simp only [opF, dite_eq_right h]

private theorem opF_comm (i j : Nat.Primes ⊕ ℕ) : opF M i * opF M j = opF M j * opF M i := by
  obtain ⟨hTT, hTU, hTD, hUD, hDD⟩ := CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M ⊥
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rcases i with ℓ | d <;> rcases j with ℓ' | d'
  · have : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩; have : NeZero (ℓ' : ℕ) := ⟨ℓ'.2.ne_zero⟩
    by_cases h : (ℓ : ℕ) ∣ M <;> by_cases h' : (ℓ' : ℕ) ∣ M
    · rw [opF_inl_of_dvd M ℓ h, opF_inl_of_dvd M ℓ' h']; exact CuspForm.heckeULinH_comm M ⊥ 2 ℓ.2 h ℓ'.2 h' f
    · rw [opF_inl_of_dvd M ℓ h, opF_inl_of_not_dvd M ℓ' h']; exact (hTU _ ℓ'.2 h' _ ℓ.2 h f).symm
    · rw [opF_inl_of_not_dvd M ℓ h, opF_inl_of_dvd M ℓ' h']; exact hTU _ ℓ.2 h _ ℓ'.2 h' f
    · rw [opF_inl_of_not_dvd M ℓ h, opF_inl_of_not_dvd M ℓ' h']; exact hTT _ _ ℓ.2 h ℓ'.2 h' f
  · have : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
    by_cases h' : Nat.Coprime d' M
    · rw [opF_inr_of_isUnit M d' h']
      by_cases h : (ℓ : ℕ) ∣ M
      · rw [opF_inl_of_dvd M ℓ h]; exact hUD _ ℓ.2 h _ f
      · rw [opF_inl_of_not_dvd M ℓ h]; exact hTD _ ℓ.2 h _ f
    · rw [opF_inr_of_not_isUnit M d' h']; rfl
  · have : NeZero (ℓ' : ℕ) := ⟨ℓ'.2.ne_zero⟩
    by_cases h : Nat.Coprime d M
    · rw [opF_inr_of_isUnit M d h]
      by_cases h' : (ℓ' : ℕ) ∣ M
      · rw [opF_inl_of_dvd M ℓ' h']; exact (hUD _ ℓ'.2 h' _ f).symm
      · rw [opF_inl_of_not_dvd M ℓ' h']; exact (hTD _ ℓ'.2 h' _ f).symm
    · rw [opF_inr_of_not_isUnit M d h]; rfl
  · by_cases h : Nat.Coprime d M <;> by_cases h' : Nat.Coprime d' M
    · rw [opF_inr_of_isUnit M d h, opF_inr_of_isUnit M d' h']; exact hDD _ _ f
    · rw [opF_inr_of_not_isUnit M d' h']; rfl
    · rw [opF_inr_of_not_isUnit M d h]; rfl
    · rw [opF_inr_of_not_isUnit M d h]; rfl

private noncomputable def genD (i : Nat.Primes ⊕ ℕ) : Module.End ℂ (D M) := (opF M i).dualMap

private theorem genD_apply (i : Nat.Primes ⊕ ℕ) (φ : D M) : genD M i φ = (opF M i).dualMap φ := rfl

private theorem genD_comm (i j : Nat.Primes ⊕ ℕ) : genD M i * genD M j = genD M j * genD M i := by
  show (opF M i).dualMap ∘ₗ (opF M j).dualMap = (opF M j).dualMap ∘ₗ (opF M i).dualMap
  rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
  exact congrArg LinearMap.dualMap (opF_comm M j i)

private theorem isMulCommutative_adjoin_genD : IsMulCommutative (Algebra.adjoin ℤ (Set.range (genD M))) :=
  Algebra.isMulCommutative_adjoin ℤ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact genD_comm M i j)

open scoped IsMulCommutative in
private noncomputable def ρDAux : HeckeAlgOne →ₐ[ℤ] (Algebra.adjoin ℤ (Set.range (genD M)) : Subalgebra ℤ (Module.End ℂ (D M))) :=
  haveI := isMulCommutative_adjoin_genD M
  MvPolynomial.aeval fun i => (⟨genD M i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : Algebra.adjoin ℤ (Set.range (genD M)))

open scoped IsMulCommutative in
private noncomputable def ρD : HeckeAlgOne →+* Module.End ℂ (D M) :=
  ((Algebra.adjoin ℤ (Set.range (genD M))).val.comp (ρDAux M)).toRingHom

private theorem ρD_apply (t : HeckeAlgOne) : ρD M t = (ρDAux M t : Module.End ℂ (D M)) := rfl

open scoped IsMulCommutative in
private theorem ρDAux_X (i : Nat.Primes ⊕ ℕ) :
    ρDAux M (MvPolynomial.X i) = ⟨genD M i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ :=
  haveI := isMulCommutative_adjoin_genD M
  MvPolynomial.aeval_X _ i

private theorem ρD_X (i : Nat.Primes ⊕ ℕ) : ρD M (MvPolynomial.X i) = genD M i := by
  rw [ρD_apply, ρDAux_X]

private theorem ρD_C (a : ℤ) : ρD M (MvPolynomial.C a) = (a : Module.End ℂ (D M)) := by
  rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast]

private theorem hst_gen (i : Nat.Primes ⊕ ℕ) : ∀ v ∈ Λ M, genD M i v ∈ Λ M := by
  obtain ⟨hT, hU, hD⟩ := ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable M ⊥
  intro v hv
  rw [genD_apply]
  rcases i with ℓ | d
  · have : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
    by_cases h : (ℓ : ℕ) ∣ M
    · rw [opF_inl_of_dvd M ℓ h]; exact hU ℓ ℓ.2 h v hv
    · rw [opF_inl_of_not_dvd M ℓ h]; exact hT ℓ ℓ.2 h v hv
  · by_cases h : Nat.Coprime d M
    · rw [opF_inr_of_isUnit M d h]; exact hD _ v hv
    · rw [opF_inr_of_not_isUnit M d h, show (1 : Module.End ℂ (CuspForm (Γ M) 2)).dualMap = 1 from LinearMap.dualMap_id]; exact hv

private theorem hst : ∀ (t : HeckeAlgOne), ∀ v ∈ Λ M, ρD M t v ∈ Λ M := by
  intro t
  induction t using MvPolynomial.induction_on with
  | C a => intro v hv; rw [ρD_C, Module.End.intCast_apply]; exact (Λ M).smul_mem a hv
  | add p q hp hq => intro v hv; rw [map_add, LinearMap.add_apply]; exact (Λ M).add_mem (hp v hv) (hq v hv)
  | mul_X p i hp => intro v hv; rw [map_mul, Module.End.mul_apply, ρD_X]; exact hp _ (hst_gen M i v hv)

private theorem hspan {n : ℕ} (b : Module.Basis (Fin n) ℤ (Λ M))
    (hsp : Submodule.span ℝ (Set.range fun i => ((b i : Λ M) : D M)) = ⊤) (t : HeckeAlgOne)
    (h : ∀ i, ρD M t ((b i : Λ M) : D M) = 0) : ρD M t = 0 := by
  have key : (ρD M t).restrictScalars ℝ = 0 := by
    refine LinearMap.ext_on_range hsp fun i => ?_
    rw [LinearMap.restrictScalars_apply, h i, LinearMap.zero_apply]
  apply LinearMap.ext; intro v
  have := congrArg (fun F : D M →ₗ[ℝ] D M => F v) key
  simpa using this


omit [NeZero M] in
theorem isDiamondAut_congr {d d' : ℕ} (h : (d : ZMod M) = (d' : ZMod M)) :
    IsDiamondAut M d = IsDiamondAut M d' := by
  have hc : Nat.Coprime d M ↔ Nat.Coprime d' M := by
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, h]
  funext σ
  apply propext
  simp only [IsDiamondAut, hc, h]

section DiamondCongrInstance

attribute [local instance 20000] DivisionRing.toRatAlgebra

omit [NeZero M] in
theorem diamondAut_congr {d d' : ℕ} (h : (d : ZMod M) = (d' : ZMod M)) :
    diamondAut M d = diamondAut M d' := by
  have key : ∀ P Q : (x1FunctionField M ≃ₐ[ℚ] x1FunctionField M) → Prop, P = Q →
      (haveI := Classical.dec (∃ σ, P σ); if h : ∃ σ, P σ then h.choose else AlgEquiv.refl) =
        (haveI := Classical.dec (∃ σ, Q σ); if h : ∃ σ, Q σ then h.choose else AlgEquiv.refl) := by
    intro P Q hPQ; subst hPQ; rfl
  exact key _ _ (isDiamondAut_congr M h)

end DiamondCongrInstance

omit [NeZero M] in
theorem diamondOneBar_congr {d d' : ℕ} (h : (d : ZMod M) = (d' : ZMod M)) :
    diamondOneBar M d = diamondOneBar M d' := by
  simp only [diamondOneBar, diamondAutBar, diamondAut_congr M h]

omit [NeZero M] in
private theorem diamondAutBar_eq_refl_of_not_coprime {d : ℕ} (h : ¬ Nat.Coprime d M) :
    diamondAutBar M d = AlgEquiv.refl := by
  have hσ := ModularCurve.DiamondLift.X1.isBaseChangeAutOf_diamondAutBar M d
  rw [diamondAut_of_not_coprime h] at hσ
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.algHom_ext_of_eq_adjoin (F := AlgebraicClosure ℚ)
    (s := ⇑(coeffEmb (AlgebraicClosure ℚ)) '' ((x1FunctionField M) : Set (LaurentSeries ℚ))) rfl ?_
  rintro _ ⟨y, hy, rfl⟩
  apply Subtype.ext
  exact hσ ⟨y, hy⟩

omit [NeZero M] in
private theorem diamondOneBar_eq_one_of_not_coprime (d : ℕ) (h : ¬ Nat.Coprime d M) : diamondOneBar M d = 1 := by
  refine LinearMap.ext fun x => ?_
  rw [diamondOneBar_apply, diamondAutBar_eq_refl_of_not_coprime M h,
    show (AlgEquiv.refl : x1FunctionFieldBar M ≃ₐ[AlgebraicClosure ℚ] x1FunctionFieldBar M) = 1 from rfl,
    map_one, one_smul]
  rfl

private theorem main (p : ℕ) [Fact p.Prime]
    (_hin : ModularCurve.HeckeDiamondInputsAll M) (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ι : Type} (t : ι → ModularCurve.HeckeAlgOne)
    (hli : letI := ModularCurve.heckeModuleOneBar M
      LinearIndependent ℤ (fun i =>
        Ideal.Quotient.mk (Module.annihilator ModularCurve.HeckeAlgOne (ModularCurve.JOne M)) (t i))) :
    letI := ModularCurve.heckeModuleOneBar M
    LinearIndependent ℚ_[p]
      (fun i => ModularCurve.rationalHeckeRepOne p (ModularCurve.JOne M) (t i)) := by
  let := ModularCurve.heckeModuleOneBar M
  have hinH : ModularCurve.HeckeDiamondInputsHAll M ⊥ := ModularCurve.heckeDiamondInputsHAll M ⊥

  obtain ⟨hT, hU, hD⟩ := ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable M ⊥
  have hΓ : CongruenceSubgroup.IsCongruenceSubgroup (Γ M) :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M ⊥)
      (CongruenceSubgroup.Gamma1_is_congruence M)
  obtain ⟨n, b, -, hsp⟩ :=
    ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup (Γ M) hΓ
  obtain ⟨u, hinj, htors, huT, huU, huD⟩ :=
    ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf M ⊥ hinH hT hU hD
  have hbot : ModularCurve.x1FunctionFieldBar M = ModularCurve.xHFunctionFieldBar M ⊥ := by
    show laurentBaseChange (AlgebraicClosure ℚ) (ModularCurve.x1FunctionFieldC ℚ M) =
      laurentBaseChange (AlgebraicClosure ℚ) (ModularCurve.xHFunctionFieldC ℚ M ⊥)
    rw [ModularCurve.xHFunctionFieldC_bot ℚ M]
  have heT : ∀ (ℓ : Nat.Primes) (x : ModularCurve.JOne M),
      pic0CongrJOneJH M (heckeOperatorOneBar M ℓ x) =
        (haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩;
          heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ (ℓ : ℕ)) (pic0CongrJOneJH M x) :=
    fun ℓ x => pic0CongrJOneJH_heckeOperatorOneAlong M ℓ.1 ℓ.2 x
  have heD : ∀ (d : ℕ) (hd : d.Coprime M) (x : ModularCurve.JOne M),
      pic0CongrJOneJH M (diamondOneBar M d x) =
        diamondHBar M ⊥ (ZMod.unitOfCoprime d hd) (pic0CongrJOneJH M x) :=
    fun d hd x => pic0CongrJOneJH_diamondOneBar M d hd x

  let u' : ModularCurve.JOne M →+ D M ⧸ Λ M := u.comp (pic0CongrJOneJH M).toAddMonoidHom
  have hu'_apply : ∀ x, u' x = u (pic0CongrJOneJH M x) := fun x => rfl
  have hinj' : Function.Injective u' := hinj.comp (pic0CongrJOneJH M).injective
  have htors' : ∀ y : D M ⧸ Λ M, IsOfFinAddOrder y → y ∈ u'.range := by
    intro y hy
    obtain ⟨z, hz⟩ := htors y hy
    exact ⟨(pic0CongrJOneJH M).symm z, by rw [hu'_apply, AddEquiv.apply_symm_apply, hz]⟩

  have hgen : ∀ (i : Nat.Primes ⊕ ℕ) (x : ModularCurve.JOne M) (φ : D M),
      u' x = Submodule.Quotient.mk φ → u' ((MvPolynomial.X i : ModularCurve.HeckeAlgOne) • x) = Submodule.Quotient.mk (genD M i φ) := by
    intro i x φ hx
    rw [hu'_apply] at hx ⊢
    rw [genD_apply]
    rcases i with ℓ | d
    · rw [show (MvPolynomial.X (Sum.inl ℓ) : ModularCurve.HeckeAlgOne) = ModularCurve.heckeGenOne ℓ from rfl,
        ModularCurve.heckeModuleOneBar_heckeGenOne_smul hcomm, heT ℓ x]
      have : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
      by_cases h : (ℓ : ℕ) ∣ M
      · rw [opF_inl_of_dvd M ℓ h]; exact huU ℓ.1 ℓ.2 h (pic0CongrJOneJH M x) φ hx
      · rw [opF_inl_of_not_dvd M ℓ h]; exact huT ℓ.1 ℓ.2 h (pic0CongrJOneJH M x) φ hx
    · rw [show (MvPolynomial.X (Sum.inr d) : ModularCurve.HeckeAlgOne) = ModularCurve.diamondGen d from rfl,
        ModularCurve.heckeModuleOneBar_diamondGen_smul hcomm]
      by_cases h : Nat.Coprime d M
      · rw [opF_inr_of_isUnit M d h, heD d h x]
        exact huD _ (pic0CongrJOneJH M x) φ hx
      · rw [opF_inr_of_not_isUnit M d h, show (1 : Module.End ℂ (CuspForm (Γ M) 2)).dualMap = 1 from LinearMap.dualMap_id,
          diamondOneBar_eq_one_of_not_coprime M d h]
        exact hx

  have hu' : ∀ (s : ModularCurve.HeckeAlgOne) (x : ModularCurve.JOne M) (φ : D M),
      u' x = Submodule.Quotient.mk φ → u' (s • x) = Submodule.Quotient.mk (ρD M s φ) := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C a =>
      intro x φ hx
      rw [ModularCurve.heckeModuleOneBar_C_smul, map_zsmul, hx, ρD_C, Module.End.intCast_apply]
      show a • (Λ M).mkQ φ = (Λ M).mkQ (a • φ)
      rw [map_zsmul]
    | add p q hp hq =>
      intro x φ hx
      rw [add_smul, map_add, hp x φ hx, hq x φ hx, map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
    | mul_X p i hp =>
      intro x φ hx
      rw [mul_smul, map_mul, Module.End.mul_apply, ρD_X]
      exact hp _ _ (hgen i x φ hx)
  exact RationalHeckeFaithful.linearIndependent_rationalHeckeRepOne_of_uniformization p (ModularCurve.JOne M) (Λ M) b (ρD M)
    (hst M) (hspan M b hsp) u' hinj' htors' hu' t hli

end RationalHeckeInst

/-- The pin's `ModularCurve.linearIndependent_rationalHeckeRepOne_of_linearIndependent`. -/
theorem linearIndependent_rationalHeckeRepOne_of_linearIndependent (M p : ℕ) [NeZero M]
    [Fact p.Prime]
    (hin : ModularCurve.HeckeDiamondInputsAll M) (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ι : Type} (t : ι → ModularCurve.HeckeAlgOne)
    (hli : letI := ModularCurve.heckeModuleOneBar M
      LinearIndependent ℤ (fun i =>
        Ideal.Quotient.mk (Module.annihilator ModularCurve.HeckeAlgOne (ModularCurve.JOne M)) (t i))) :
    letI := ModularCurve.heckeModuleOneBar M
    LinearIndependent ℚ_[p]
      (fun i => ModularCurve.rationalHeckeRepOne p (ModularCurve.JOne M) (t i)) :=
  RationalHeckeInst.main M p hin hcomm t hli

end ModularCurve

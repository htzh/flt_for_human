/-
  The `ord`-positive places of the `q`-expansion function field inject into
  double cosets, and the diamond action trivializes the stabilizer:
  `ModularCurve.exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos.lean>

  The shared integrality and variable-change point prelude is
  `QExpNaturality/FibrePrelude.lean`; the torsion-orbit and `ZMod M`-nsmul
  vocabulary is imported from `ModularForms/CohCarrier/TorsionOrbit.lean`; the
  concrete Galois descent lemmas for a diamond-pullback system are the shared
  block in `ModularCurve/XH/OrdNegInjection.lean`.

  spec-pin: Theorems/Thm_ModularCurve_exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.FibrePrelude
public import FLTForHuman.ModularCurve.QExpNaturality.GammaHDiamond
public import FLTForHuman.ModularCurve.XH.CyclicTorsionDictionary
public import FLTForHuman.ModularCurve.XH.OrdNegInjection
public import FLTForHuman.ModularCurve.Reduction.EquivariantTorsion
public import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality
public import FLTForHuman.WeierstrassCurve.Automorphism.TorsionBasis
public import FLTForHuman.ModularCurve.Defs.XHDiamondModL
public import FLTForHuman.ModularCurve.FullLevelFunctionField
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine ModularCurve AlgebraicCurve CongruenceSubgroup
open scoped IntermediateField MatrixGroups ModularForm
open CohCarrier.TorsionOrbitCount
open XHCuspLoc

namespace DoubleCosetOrdPos

section Rows

variable (M : ℕ)

def red (a : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod M) := (a : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod M))

def row (a : SL(2, ℤ)) : Fin 2 → ZMod M := fun i => (((a : Matrix (Fin 2) (Fin 2) ℤ) 1 i : ℤ) : ZMod M)

theorem red_mul (a b : SL(2, ℤ)) : red M (a * b) = red M a * red M b := by
  rw [red, red, red, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]

theorem red_one : red M 1 = 1 := by
  rw [red, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem red_pow (a : SL(2, ℤ)) (n : ℕ) : red M (a ^ n) = red M a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, red_one]
  | succ n ih => rw [pow_succ, pow_succ, red_mul, ih]

theorem row_apply (a : SL(2, ℤ)) (i : Fin 2) : row M a i = red M a 1 i := rfl

theorem row_mul (a b : SL(2, ℤ)) : row M (a * b) = Matrix.vecMul (row M a) (red M b) := by
  funext i
  rw [row_apply, red_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rfl

theorem row_gamma0_mul (γ : Gamma0 M) (a : SL(2, ℤ)) :
    row M ((γ : SL(2, ℤ)) * a) = ((((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) • row M a := by
  have h10 : ((((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod M) = 0 := Gamma0_mem.mp γ.2
  funext i
  rw [row_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, row_apply,
    row_apply, row_apply]
  simp only [red, Matrix.map_apply, eq_intCast] at h10 ⊢
  rw [h10, zero_mul, zero_add]

def dU (γ : Gamma0 M) : (ZMod M)ˣ := CohCarrier.gamma0Units M γ

theorem coe_dU (γ : Gamma0 M) :
    ((dU M γ : (ZMod M)ˣ) : ZMod M) = ((((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) := rfl

theorem dU_conj (γ γ₁ : Gamma0 M) : dU M (γ₁⁻¹ * γ * γ₁) = dU M γ := by
  rw [dU, dU, map_mul, map_mul, mul_right_comm, map_inv, inv_mul_cancel, one_mul]

theorem inv_apply_zero_zero (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ]
  rfl

theorem coe_dU_inv (γ : Gamma0 M) :
    ((dU M γ⁻¹ : (ZMod M)ˣ) : ZMod M) = ((((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) := by
  rw [coe_dU]
  have : ((γ⁻¹ : Gamma0 M) : SL(2, ℤ)) = (γ : SL(2, ℤ))⁻¹ := rfl
  rw [this, Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

end Rows

section Tors

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem zmod_smul_eq_val_nsmul {P : A} (hP : M • P = 0) (u : ZMod M) (n : ℕ) (hn : (n : ZMod M) = u) :
    n • P = u.val • P := by
  rw [← hn, val_natCast_nsmul hP]

omit [NeZero M] in
theorem nsmul_nsmul_eq_zero {P : A} (hP : M • P = 0) (n : ℕ) : M • (n • P) = 0 := by
  rw [nsmul_left_comm, hP, nsmul_zero]

omit [NeZero M] in
theorem addOrderOf_units_nsmul {P : A} (hP : addOrderOf P = M) (u : (ZMod M)ˣ) :
    addOrderOf ((u : ZMod M).val • P) = M := by
  have hMP := nsmul_of_addOrderOf_eq hP
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (nsmul_nsmul_eq_zero hMP _)) ?_
  have h : P = ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val • ((u : ZMod M).val • P) := by
    rw [← val_mul_nsmul hMP, ← Units.val_mul, inv_mul_cancel, Units.val_one, val_one_nsmul hMP]
  have hdvd : addOrderOf P ∣ addOrderOf ((u : ZMod M).val • P) := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have : addOrderOf ((u : ZMod M).val • P) •
        (((u⁻¹ : (ZMod M)ˣ) : ZMod M).val • ((u : ZMod M).val • P)) = 0 := by
      rw [nsmul_left_comm, addOrderOf_nsmul_eq_zero, nsmul_zero]
    rwa [← h] at this
  rwa [hP] at hdvd

omit [NeZero M] in
theorem addOrderOf_neg_eq {P : A} (hP : addOrderOf P = M) : addOrderOf (-P) = M := by
  rw [addOrderOf_neg]; exact hP

omit [NeZero M] in
theorem addOrderOf_map_of_injOn (φ : A →+ B)
    (hφ : ∀ P Q : A, M • P = 0 → M • Q = 0 → φ P = φ Q → P = Q) {P : A}
    (hP : addOrderOf P = M) : addOrderOf (φ P) = M := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← hP]; exact addOrderOf_map_dvd φ P
  · rw [← hP, addOrderOf_dvd_iff_nsmul_eq_zero]
    have h1 : addOrderOf (φ P) • φ P = 0 := addOrderOf_nsmul_eq_zero _
    exact hφ _ _ (nsmul_nsmul_eq_zero (nsmul_of_addOrderOf_eq hP) _) (nsmul_zero _)
      (by rw [map_nsmul, h1, map_zero])

theorem exists_units_of_mem_zmultiples {P Q : A} (hP : addOrderOf P = M) (hQ : addOrderOf Q = M)
    (h : Q ∈ AddSubgroup.zmultiples P) : ∃ u : (ZMod M)ˣ, Q = (u : ZMod M).val • P := by
  have hMP := nsmul_of_addOrderOf_eq hP
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h

  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hk : k • P = (k % (M : ℤ)).toNat • P := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k M]
    rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hMP, zsmul_zero, add_zero]
    conv_lhs => rw [← Int.toNat_of_nonneg (Int.emod_nonneg k hM0), natCast_zsmul]
  set n : ℕ := (k % (M : ℤ)).toNat with hn
  rw [hk] at hQ ⊢

  have hcop : Nat.Coprime n M := by
    set g : ℕ := Nat.gcd n M with hg
    obtain ⟨c, hc⟩ : g ∣ M := Nat.gcd_dvd_right n M
    obtain ⟨n', hn'⟩ : g ∣ n := Nat.gcd_dvd_left n M
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hcpos : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc; omega

    have hcQ : c • (n • P) = 0 := by
      rw [← mul_nsmul', show c * n = n' * M by rw [hn', hc]; ring, mul_nsmul', hMP, nsmul_zero]
    have hMc : M ∣ c := by
      rw [← hQ]; exact addOrderOf_dvd_of_nsmul_eq_zero hcQ

    have hg1 : g * c ∣ 1 * c := by rw [one_mul, ← hc]; exact hMc
    have : g ∣ 1 := (Nat.mul_dvd_mul_iff_right hcpos).mp hg1
    exact Nat.dvd_one.mp this
  refine ⟨ZMod.unitOfCoprime n hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, val_natCast_nsmul hMP]

omit [NeZero M] in
theorem zmultiples_units_nsmul {P : A} (hP : M • P = 0) (u : (ZMod M)ˣ) :
    AddSubgroup.zmultiples ((u : ZMod M).val • P) = AddSubgroup.zmultiples P := by
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]
    exact (AddSubgroup.zmultiples P).nsmul_mem (AddSubgroup.mem_zmultiples P) _
  · rw [AddSubgroup.zmultiples_le]
    have h : P = ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val • ((u : ZMod M).val • P) := by
      rw [← val_mul_nsmul hP, ← Units.val_mul, inv_mul_cancel, Units.val_one, val_one_nsmul hP]
    have hmem : ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val • ((u : ZMod M).val • P) ∈
        AddSubgroup.zmultiples ((u : ZMod M).val • P) :=
      (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
    rwa [← h] at hmem

end Tors

section Core

def PM {A : Type*} [AddCommGroup A] (a b : A) : Prop := a = b ∨ a = -b

namespace PM

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem rfl' (a : A) : PM a a := Or.inl rfl

theorem trans {a b c : A} (h₁ : PM a b) (h₂ : PM b c) : PM a c := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg c)

theorem symm {a b : A} (h : PM a b) : PM b a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg b).symm

theorem map (f : A →+ B) {a b : A} (h : PM a b) : PM (f a) (f b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (map_neg f b)

theorem neg_left {a b : A} (h : PM a b) : PM (-a) b := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg b)

theorem nsmul (n : ℕ) {a b : A} (h : PM a b) : PM (n • a) (n • b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (smul_neg n b)

end PM

variable (M : ℕ) [NeZero M]

abbrev OrdM (Pt : Type*) [AddCommGroup Pt] : Type _ := {R : Pt // addOrderOf R = M}

structure Setup (Pt A₀ G X X₀ PlF Pl0 : Type*) [AddCommGroup Pt] [AddCommGroup A₀] [Group G] where
  g₀ : SL(2, ℤ)
  D : Subgroup G
  act : G → Pt →+ Pt
  θ : Pt →+ A₀
  σ₀ : AddMonoid.End A₀
  ιb : (Fin 2 → ZMod M) →+ A₀
  res : X → X₀
  actX : G → X → X
  actX₀ : G → X₀ → X₀
  πF : X → PlF
  π₀ : X₀ → Pl0
  ovr : PlF → Pl0
  pF : PlF → Prop
  p0 : Pl0 → Prop
  Ψ : OrdM M Pt → X
  dia : Gamma0 M → PlF → PlF
  g₀_fin : IsOfFinOrder g₀
  act_one : ∀ P, act 1 P = P
  act_mul : ∀ σ τ P, act (σ * τ) P = act σ (act τ P)
  θ_inj : ∀ P Q, M • P = 0 → M • Q = 0 → θ P = θ Q → P = Q
  ιb_inj : Function.Injective ιb
  ιb_surj : ∀ T, M • T = 0 → ∃ v, ιb v = T
  σ_ιb : ∀ v, σ₀ (ιb v) = -ιb (Matrix.vecMul v (red M g₀))
  shadow : ∃ τ ∈ D, ∀ P, PM (θ (act τ P)) (σ₀ (θ P))
  res_act : ∀ σ ψ, res (actX σ ψ) = actX₀ σ (res ψ)
  ovr_π : ∀ ψ, ovr (πF ψ) = π₀ (res ψ)
  p_ovr : ∀ Q, p0 (ovr Q) → pF Q
  F3 : ∀ Q, pF Q → ∃ ψ, πF ψ = Q
  F4 : ∀ ψ ψ', πF ψ = πF ψ' ↔ ∃ σ ∈ D, ψ' = actX σ ψ
  O3 : ∀ P, p0 P → ∃ ψ₀, π₀ ψ₀ = P
  O4 : ∀ ψ₀ ψ₀', π₀ ψ₀ = π₀ ψ₀' ↔ ∃ σ ∈ D, ψ₀' = actX₀ σ ψ₀
  Ψnat : ∀ (σ : G) (R R' : OrdM M Pt), R'.1 = act σ R.1 → Ψ R' = actX σ (Ψ R)
  Ψres : ∀ (u : (ZMod M)ˣ) (R R' : OrdM M Pt), R'.1 = (u : ZMod M).val • R.1 → res (Ψ R') = res (Ψ R)
  Ψneg : ∀ R R' : OrdM M Pt, R'.1 = -R.1 → Ψ R' = Ψ R
  Ψsep0 : ∀ R R' : OrdM M Pt, res (Ψ R) = res (Ψ R') → ∃ u : (ZMod M)ˣ, R'.1 = (u : ZMod M).val • R.1
  Ψexh : ∀ ψ, ∃ R, Ψ R = ψ
  tors_fin : Finite {P : Pt // M • P = 0}
  X₀_fin : Finite X₀
  cardX₀ : Nat.card X₀ = Nat.card {C : AddSubgroup Pt // IsAddCyclic C ∧ Nat.card C = M}
  dia_Ψ : ∀ (γ : Gamma0 M) (R R' : OrdM M Pt),
    R'.1 = ((dU M γ : (ZMod M)ˣ) : ZMod M).val • R.1 → dia γ (πF (Ψ R)) = πF (Ψ R')

namespace Setup

variable {M}
variable {Pt A₀ G X X₀ PlF Pl0 : Type*} [AddCommGroup Pt] [AddCommGroup A₀] [Group G]
variable (S : Setup M Pt A₀ G X X₀ PlF Pl0)

omit [NeZero M] in
theorem act_injective (σ : G) : Function.Injective (S.act σ) := by
  intro P Q h
  have := congrArg (S.act σ⁻¹) h
  rwa [← S.act_mul, ← S.act_mul, inv_mul_cancel, S.act_one, S.act_one] at this

omit [NeZero M] in
theorem act_inv_act (σ : G) (P : Pt) : S.act σ⁻¹ (S.act σ P) = P := by
  rw [← S.act_mul, inv_mul_cancel, S.act_one]

omit [NeZero M] in
theorem act_act_inv (σ : G) (P : Pt) : S.act σ (S.act σ⁻¹ P) = P := by
  rw [← S.act_mul, mul_inv_cancel, S.act_one]

def mkU (u : (ZMod M)ˣ) (R : OrdM M Pt) : OrdM M Pt := ⟨(u : ZMod M).val • R.1, addOrderOf_units_nsmul R.2 u⟩

def mkA (σ : G) (R : OrdM M Pt) : OrdM M Pt :=
  ⟨S.act σ R.1, by rw [addOrderOf_injective (S.act σ) (S.act_injective σ)]; exact R.2⟩

def mkN (R : OrdM M Pt) : OrdM M Pt := ⟨-R.1, addOrderOf_neg_eq R.2⟩

omit [NeZero M] in
@[scoped simp] theorem mkU_val (u : (ZMod M)ˣ) (R : OrdM M Pt) : (mkU u R).1 = (u : ZMod M).val • R.1 := rfl
omit [NeZero M] in
@[scoped simp] theorem mkA_val (σ : G) (R : OrdM M Pt) : (S.mkA σ R).1 = S.act σ R.1 := rfl
omit [NeZero M] in
@[scoped simp] theorem mkN_val (R : OrdM M Pt) : (mkN (M := M) R).1 = -R.1 := rfl

omit [NeZero M] in
theorem tors (R : OrdM M Pt) : M • R.1 = 0 := nsmul_of_addOrderOf_eq R.2

omit [NeZero M] in
theorem Ψ_mkA (σ : G) (R : OrdM M Pt) : S.Ψ (S.mkA σ R) = S.actX σ (S.Ψ R) := S.Ψnat σ R _ rfl

omit [NeZero M] in
theorem res_Ψ_mkU (u : (ZMod M)ˣ) (R : OrdM M Pt) : S.res (S.Ψ (mkU u R)) = S.res (S.Ψ R) := S.Ψres u R _ rfl

omit [NeZero M] in
theorem Ψ_mkN (R : OrdM M Pt) : S.Ψ (mkN R) = S.Ψ R := S.Ψneg R _ rfl

omit [NeZero M] in
theorem Ψ_eq_of_PM {R R' : OrdM M Pt} {T : Pt} (hT : PM R'.1 T) (u : (ZMod M)ˣ) (hu : T = (u : ZMod M).val • R.1) :
    S.res (S.Ψ R') = S.res (S.Ψ R) := by
  rcases hT with h | h
  · rw [hu] at h
    exact S.Ψres u R R' h
  · rw [hu] at h
    have h1 : S.Ψ R' = S.Ψ (mkU u R) := S.Ψneg (mkU u R) R' h
    rw [h1]
    exact S.res_Ψ_mkU u R

omit [NeZero M] in
theorem addOrderOf_θ (R : OrdM M Pt) : addOrderOf (S.θ R.1) = M :=
  addOrderOf_map_of_injOn S.θ S.θ_inj R.2

omit [NeZero M] in
theorem tors_θ (R : OrdM M Pt) : M • S.θ R.1 = 0 := by
  rw [← map_nsmul, tors R, map_zero]

def vco (R : OrdM M Pt) : Fin 2 → ZMod M := Classical.choose (S.ιb_surj _ (S.tors_θ R))

omit [NeZero M] in
theorem ιb_vco (R : OrdM M Pt) : S.ιb (S.vco R) = S.θ R.1 := Classical.choose_spec (S.ιb_surj _ (S.tors_θ R))

omit [NeZero M] in
theorem addOrderOf_vco (R : OrdM M Pt) : addOrderOf (S.vco R) = M := by
  rw [← addOrderOf_injective S.ιb S.ιb_inj, S.ιb_vco, S.addOrderOf_θ]

def pairEquiv : (Fin 2 → ZMod M) ≃+ ZMod M × ZMod M :=
  AddEquiv.mk' (piFinTwoEquiv fun _ => ZMod M) (fun _ _ => rfl)

theorem exists_row_eq (v : Fin 2 → ZMod M) (hv : addOrderOf v = M) : ∃ a : SL(2, ℤ), row M a = v := by
  have hv' : addOrderOf (pairEquiv (M := M) v) = M := by rw [AddEquiv.addOrderOf_eq]; exact hv
  obtain ⟨a, ha0, ha1⟩ :=
    (CohCarrier.exists_bottomRow_eq_and_torsionOrbit_bottomRow_eq_iff M ⊤).1 (pairEquiv (M := M) v) hv'
  refine ⟨a, funext fun i => ?_⟩
  fin_cases i
  · exact ha0
  · exact ha1

def gmat (R : OrdM M Pt) : SL(2, ℤ) := Classical.choose (exists_row_eq (S.vco R) (S.addOrderOf_vco R))

theorem row_gmat (R : OrdM M Pt) : row M (S.gmat R) = S.vco R :=
  Classical.choose_spec (exists_row_eq (S.vco R) (S.addOrderOf_vco R))

abbrev C : Subgroup SL(2, ℤ) := Subgroup.zpowers S.g₀

def dc (R : OrdM M Pt) : DoubleCoset.Quotient (Gamma0 M : Set SL(2, ℤ)) (S.C : Set SL(2, ℤ)) :=
  DoubleCoset.mk (Gamma0 M) S.C (S.gmat R)

omit [NeZero M] in
theorem mem_C_iff (c : SL(2, ℤ)) : c ∈ S.C ↔ ∃ m : ℕ, S.g₀ ^ m = c := by
  rw [← S.g₀_fin.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]

omit [NeZero M] in
theorem shadow_pow (m : ℕ) : ∃ τ ∈ S.D, ∀ P, PM (S.θ (S.act τ P)) ((S.σ₀ ^ m) (S.θ P)) := by
  induction m with
  | zero => exact ⟨1, S.D.one_mem, fun P => Or.inl (by rw [S.act_one, pow_zero]; rfl)⟩
  | succ m ih =>
    obtain ⟨τ, hτ, h⟩ := ih
    obtain ⟨τ₀, hτ₀, h₀⟩ := S.shadow
    refine ⟨τ₀ * τ, S.D.mul_mem hτ₀ hτ, fun P => ?_⟩
    rw [S.act_mul, pow_succ']
    exact (h₀ _).trans ((h P).map (S.σ₀ : A₀ →+ A₀))

omit [NeZero M] in
theorem ιb_vecMul_pow (v : Fin 2 → ZMod M) (m : ℕ) :
    PM (S.ιb (Matrix.vecMul v (red M (S.g₀ ^ m)))) ((S.σ₀ ^ m) (S.ιb v)) := by
  induction m with
  | zero =>
    left
    rw [pow_zero, red_one, Matrix.vecMul_one, pow_zero]
    rfl
  | succ m ih =>
    rw [pow_succ, red_mul, ← Matrix.vecMul_vecMul, pow_succ']
    have h1 : S.ιb (Matrix.vecMul (Matrix.vecMul v (red M (S.g₀ ^ m))) (red M S.g₀)) =
        -S.σ₀ (S.ιb (Matrix.vecMul v (red M (S.g₀ ^ m)))) := by
      rw [S.σ_ιb, neg_neg]
    rw [h1]
    exact (ih.map (S.σ₀ : A₀ →+ A₀)).neg_left

theorem ιb_smul (d : ZMod M) (v : Fin 2 → ZMod M) : S.ιb (d • v) = d.val • S.ιb v := by
  have : d • v = d.val • v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [this, map_nsmul]

theorem exists_act_PM (R : OrdM M Pt) (a : SL(2, ℤ)) (ha : row M a = S.vco R) (γ : Gamma0 M) (m : ℕ)
    (h : (γ : SL(2, ℤ)) * a = a * S.g₀ ^ m) :
    ∃ τ ∈ S.D, PM (S.act τ R.1) (((dU M γ : (ZMod M)ˣ) : ZMod M).val • R.1) := by

  have hrow : ((dU M γ : (ZMod M)ˣ) : ZMod M) • S.vco R = Matrix.vecMul (S.vco R) (red M (S.g₀ ^ m)) := by
    rw [coe_dU, ← ha, ← row_gamma0_mul, h, row_mul]

  have hθ : ((dU M γ : (ZMod M)ˣ) : ZMod M).val • S.θ R.1 = S.ιb (Matrix.vecMul (S.vco R) (red M (S.g₀ ^ m))) := by
    rw [← S.ιb_vco, ← S.ιb_smul, hrow]
  obtain ⟨τ, hτ, hshadow⟩ := S.shadow_pow m
  refine ⟨τ, hτ, ?_⟩

  have h1 : PM (S.θ (S.act τ R.1)) (S.θ (((dU M γ : (ZMod M)ˣ) : ZMod M).val • R.1)) := by
    rw [map_nsmul, hθ]
    have h2 := S.ιb_vecMul_pow (S.vco R) m
    rw [S.ιb_vco] at h2
    exact (hshadow R.1).trans h2.symm
  have ht1 : M • S.act τ R.1 = 0 := by rw [← map_nsmul, tors R, map_zero]
  have ht2 : M • (((dU M γ : (ZMod M)ˣ) : ZMod M).val • R.1) = 0 := nsmul_nsmul_eq_zero (tors R) _
  rcases h1 with h1 | h1
  · exact Or.inl (S.θ_inj _ _ ht1 ht2 h1)
  · refine Or.inr (S.θ_inj _ _ ht1 (by rw [neg_nsmul, ht2, neg_zero]) ?_)
    rw [h1, map_neg]

abbrev Cyc (Pt : Type*) [AddCommGroup Pt] (M : ℕ) : Type _ := {C : AddSubgroup Pt // IsAddCyclic C ∧ Nat.card C = M}

def cyc (R : OrdM M Pt) : Cyc Pt M :=
  ⟨AddSubgroup.zmultiples R.1, inferInstance, by rw [Nat.card_zmultiples, R.2]⟩

omit [NeZero M] in
theorem cyc_surjective : Function.Surjective (cyc (M := M) (Pt := Pt)) := by
  rintro ⟨C, hC, hcard⟩
  have := hC
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := C)
  have hord : addOrderOf (g : Pt) = M := by
    change addOrderOf (C.subtype g) = M
    rw [addOrderOf_injective C.subtype Subtype.val_injective g, ← Nat.card_zmultiples]
    have htop : AddSubgroup.zmultiples g = ⊤ := by
      rw [eq_top_iff]; intro x _; exact hg x
    rw [htop, Nat.card_congr (AddSubgroup.topEquiv (G := C)).toEquiv, hcard]
  refine ⟨⟨g, hord⟩, Subtype.ext ?_⟩
  show AddSubgroup.zmultiples (g : Pt) = C
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]; exact g.2
  · intro x hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

omit [NeZero M] in
theorem finite_cyc (hfin : Finite {P : Pt // M • P = 0}) : Finite (Cyc Pt M) := by
  have := hfin
  let f : Cyc Pt M → Set {P : Pt // M • P = 0} := fun C => {P | P.1 ∈ C.1}
  refine Finite.of_injective f fun C C' h => Subtype.ext ?_
  have key : ∀ (C : Cyc Pt M) (x : Pt), x ∈ C.1 → M • x = 0 := by
    intro C x hx
    have h1 : Nat.card C.1 • (⟨x, hx⟩ : C.1) = 0 := card_nsmul_eq_zero'
    rw [C.2.2] at h1
    exact congrArg Subtype.val h1
  ext x
  constructor
  · intro hx
    have := congrArg (fun s => (⟨x, key C x hx⟩ : {P : Pt // M • P = 0}) ∈ s) h
    simpa [f, hx] using this
  · intro hx
    have := congrArg (fun s => (⟨x, key C' x hx⟩ : {P : Pt // M • P = 0}) ∈ s) h
    simpa [f, hx] using this

theorem cyc_eq_iff (R R' : OrdM M Pt) : cyc R = cyc R' ↔ ∃ u : (ZMod M)ˣ, R'.1 = (u : ZMod M).val • R.1 := by
  constructor
  · intro h
    have h1 : AddSubgroup.zmultiples R.1 = AddSubgroup.zmultiples R'.1 := congrArg Subtype.val h
    have hmem : R'.1 ∈ AddSubgroup.zmultiples R.1 := by rw [h1]; exact AddSubgroup.mem_zmultiples _
    exact exists_units_of_mem_zmultiples R.2 R'.2 hmem
  · rintro ⟨u, hu⟩
    apply Subtype.ext
    show AddSubgroup.zmultiples R.1 = AddSubgroup.zmultiples R'.1
    rw [hu, zmultiples_units_nsmul (tors R)]

def gen (C : Cyc Pt M) : OrdM M Pt := Classical.choose (cyc_surjective C)

omit [NeZero M] in
theorem cyc_gen (C : Cyc Pt M) : cyc (gen C) = C := Classical.choose_spec (cyc_surjective C)

theorem exh0 (ψ₀ : X₀) : ∃ R : OrdM M Pt, S.res (S.Ψ R) = ψ₀ := by
  have : Finite (Cyc Pt M) := finite_cyc S.tors_fin
  have : Finite X₀ := S.X₀_fin
  let f : Cyc Pt M → X₀ := fun C => S.res (S.Ψ (gen C))
  have hf : Function.Injective f := by
    intro C C' h
    obtain ⟨u, hu⟩ := S.Ψsep0 _ _ h
    rw [← cyc_gen C, ← cyc_gen C']
    exact (cyc_eq_iff _ _).mpr ⟨u, hu⟩
  have hbij := hf.bijective_of_nat_card_le (le_of_eq S.cardX₀)
  obtain ⟨C, hC⟩ := hbij.2 ψ₀
  exact ⟨gen C, hC⟩

theorem exists_RP (P : {P : Pl0 // S.p0 P}) : ∃ R : OrdM M Pt, S.π₀ (S.res (S.Ψ R)) = P.1 := by
  obtain ⟨ψ₀, hψ₀⟩ := S.O3 P.1 P.2
  obtain ⟨R, hR⟩ := S.exh0 ψ₀
  exact ⟨R, by rw [hR, hψ₀]⟩

def RP (P : {P : Pl0 // S.p0 P}) : OrdM M Pt := Classical.choose (S.exists_RP P)

theorem π₀_RP (P : {P : Pl0 // S.p0 P}) : S.π₀ (S.res (S.Ψ (S.RP P))) = P.1 :=
  Classical.choose_spec (S.exists_RP P)

def ι (P : {P : Pl0 // S.p0 P}) : DoubleCoset.Quotient (Gamma0 M : Set SL(2, ℤ)) (S.C : Set SL(2, ℤ)) :=
  S.dc (S.RP P)

omit [NeZero M] in
theorem π₀_res_Ψ_mkA {τ : G} (hτ : τ ∈ S.D) (R : OrdM M Pt) :
    S.π₀ (S.res (S.Ψ (S.mkA τ R))) = S.π₀ (S.res (S.Ψ R)) := by
  rw [S.Ψ_mkA, S.res_act]
  exact ((S.O4 _ _).mpr ⟨τ, hτ, rfl⟩).symm

omit [NeZero M] in
theorem πF_Ψ_mkA {τ : G} (hτ : τ ∈ S.D) (R : OrdM M Pt) : S.πF (S.Ψ (S.mkA τ R)) = S.πF (S.Ψ R) := by
  rw [S.Ψ_mkA]
  exact ((S.F4 _ _).mpr ⟨τ, hτ, rfl⟩).symm

theorem ι_injective : Function.Injective S.ι := by
  intro P₁ P₂ h

  obtain ⟨γ, hγ, c, hc, hgc⟩ := (DoubleCoset.eq.mp h)
  obtain ⟨m, rfl⟩ := (S.mem_C_iff c).mp hc
  set R₁ := S.RP P₁
  set R₂ := S.RP P₂
  set γ' : Gamma0 M := ⟨γ, hγ⟩
  set d : ZMod M := ((dU M γ' : (ZMod M)ˣ) : ZMod M) with hd

  have hrow : S.vco R₂ = d • Matrix.vecMul (S.vco R₁) (red M (S.g₀ ^ m)) := by
    have h1 := S.row_gmat R₂
    rw [hgc, row_mul, show γ = (γ' : SL(2, ℤ)) from rfl, row_gamma0_mul, S.row_gmat,
      Matrix.smul_vecMul] at h1
    rw [← h1, hd, coe_dU]

  obtain ⟨τ, hτ, hshadow⟩ := S.shadow_pow m
  have hPM : PM (S.θ R₂.1) (S.θ (d.val • S.act τ R₁.1)) := by
    rw [← S.ιb_vco R₂, hrow, S.ιb_smul, map_nsmul]
    refine PM.nsmul d.val ?_
    have h2 := S.ιb_vecMul_pow (S.vco R₁) m
    rw [S.ιb_vco] at h2
    exact h2.trans (hshadow R₁.1).symm

  have ht2 : M • R₂.1 = 0 := tors R₂
  have ht1 : M • (d.val • S.act τ R₁.1) = 0 := nsmul_nsmul_eq_zero (tors (S.mkA τ R₁)) _
  have hR : PM R₂.1 (d.val • S.act τ R₁.1) := by
    rcases hPM with h1 | h1
    · exact Or.inl (S.θ_inj _ _ ht2 ht1 h1)
    · exact Or.inr (S.θ_inj _ _ ht2 (by rw [neg_nsmul, ht1, neg_zero]) (by rw [h1, map_neg]))
  have hres : S.res (S.Ψ R₂) = S.res (S.Ψ (S.mkA τ R₁)) :=
    S.Ψ_eq_of_PM (R := S.mkA τ R₁) hR (dU M γ') rfl
  apply Subtype.ext
  rw [← S.π₀_RP P₁, ← S.π₀_RP P₂]
  change S.π₀ (S.res (S.Ψ R₁)) = S.π₀ (S.res (S.Ψ R₂))
  rw [hres, S.π₀_res_Ψ_mkA hτ]

omit [NeZero M] in
theorem Ψ_eq_of_PM_mkU {R R' : OrdM M Pt} (u : (ZMod M)ˣ) (h : PM R'.1 ((u : ZMod M).val • R.1)) :
    S.Ψ R' = S.Ψ (mkU u R) := by
  rcases h with h | h
  · have : R' = mkU u R := Subtype.ext h
    rw [this]
  · exact S.Ψneg (mkU u R) R' h

theorem stab (P : {P : Pl0 // S.p0 P}) (g : SL(2, ℤ)) (hg : S.ι P = DoubleCoset.mk (Gamma0 M) S.C g)
    (γ : Gamma0 M) (hγ : g⁻¹ * (γ : SL(2, ℤ)) * g ∈ S.C) (Q : PlF) (hQ : S.ovr Q = P.1) :
    S.dia γ Q = Q := by
  set R₁ := S.RP P
  set a := S.gmat R₁

  obtain ⟨γ₁, hγ₁, c₁, hc₁, hgc⟩ := (DoubleCoset.eq.mp hg)
  set γ₁' : Gamma0 M := ⟨γ₁, hγ₁⟩
  set γ' : Gamma0 M := γ₁'⁻¹ * γ * γ₁'

  have hmem : a⁻¹ * (γ' : SL(2, ℤ)) * a ∈ S.C := by
    have h1 : a⁻¹ * (γ' : SL(2, ℤ)) * a = c₁ * (g⁻¹ * (γ : SL(2, ℤ)) * g) * c₁⁻¹ := by
      have hγ'coe : (γ' : SL(2, ℤ)) = γ₁⁻¹ * (γ : SL(2, ℤ)) * γ₁ := rfl
      rw [hgc, hγ'coe]
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      rfl
    rw [h1]
    exact S.C.mul_mem (S.C.mul_mem hc₁ hγ) (S.C.inv_mem hc₁)
  obtain ⟨m, hm⟩ := (S.mem_C_iff _).mp hmem
  have hcomm : (γ' : SL(2, ℤ)) * a = a * S.g₀ ^ m := by
    rw [hm, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

  obtain ⟨τ₀, hτ₀, h₀⟩ := S.exists_act_PM R₁ a (S.row_gmat R₁) γ' m hcomm
  have hd : dU M γ' = dU M γ := dU_conj M γ γ₁'
  rw [hd] at h₀
  set d : ZMod M := ((dU M γ : (ZMod M)ˣ) : ZMod M) with hdd

  have hpQ : S.pF Q := S.p_ovr Q (by rw [hQ]; exact P.2)
  obtain ⟨ψ, hψ⟩ := S.F3 Q hpQ
  obtain ⟨R, hR⟩ := S.Ψexh ψ
  rw [← hR] at hψ

  have hπ : S.π₀ (S.res (S.Ψ R₁)) = S.π₀ (S.res (S.Ψ R)) := by
    rw [S.π₀_RP P, ← S.ovr_π, hψ, hQ]
  obtain ⟨τ, hτ, hτeq⟩ := (S.O4 _ _).mp hπ
  rw [← S.res_act, ← S.Ψ_mkA] at hτeq
  obtain ⟨u, hu⟩ := S.Ψsep0 (S.mkA τ R₁) R hτeq.symm
  rw [mkA_val] at hu

  set τ' : G := τ * τ₀ * τ⁻¹
  have hτ' : τ' ∈ S.D := S.D.mul_mem (S.D.mul_mem hτ hτ₀) (S.D.inv_mem hτ)
  have hR' : PM (S.act τ' R.1) (d.val • R.1) := by
    have h1 : S.act τ' R.1 = S.act τ ((u : ZMod M).val • S.act τ₀ R₁.1) := by
      simp only [τ']
      rw [S.act_mul, S.act_mul, hu, map_nsmul, S.act_inv_act, map_nsmul]
    rw [h1, hu, smul_comm d.val (u : ZMod M).val, ← map_nsmul (S.act τ) d.val, ← map_nsmul (S.act τ)]
    exact ((h₀.nsmul (u : ZMod M).val).map (S.act τ))

  have hfix : S.πF (S.Ψ (S.mkA τ' R)) = Q := by rw [S.πF_Ψ_mkA hτ', hψ]
  have hΨ : S.Ψ (S.mkA τ' R) = S.Ψ (mkU (dU M γ) R) := S.Ψ_eq_of_PM_mkU (dU M γ) hR'
  rw [← hψ, S.dia_Ψ γ R (mkU (dU M γ) R) rfl, ← hΨ, hfix, hψ]

theorem core : ∃ ι : {P : Pl0 // S.p0 P} → DoubleCoset.Quotient (Gamma0 M : Set SL(2, ℤ)) (S.C : Set SL(2, ℤ)),
    Function.Injective ι ∧
    ∀ (P : {P : Pl0 // S.p0 P}) (g : SL(2, ℤ)), ι P = DoubleCoset.mk (Gamma0 M) S.C g →
      ∀ γ : Gamma0 M, g⁻¹ * (γ : SL(2, ℤ)) * g ∈ S.C → ∀ Q : PlF, S.ovr Q = P.1 → S.dia γ Q = Q :=
  ⟨S.ι, S.ι_injective, S.stab⟩

end Setup

end Core

end DoubleCosetOrdPos

open ModularCurve.QExpNaturality (isIntegral_of_apply_eq autPt autPt_apply autPt_eq_iff_heq autPt_injective castPt_eq_iff_heq)

namespace DoubleCosetOrdPos

section Concrete

private theorem rho_incl {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (ρ : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K))
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hfix : ∀ (γ : Gamma0 M) (x : FbK M H K), (x : LaurentSeries K) ∈ modularFunctionFieldFullC K M → ρ γ x = x)
    (γ : Gamma0 M) (y : FullK M K) : ρ γ (incl hle y) = incl hle y :=
  hfix γ _ (by rw [coe_incl]; exact y.2)

private theorem exists_incl_eq_of_mem_Fix {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] [IsAlgClosed K]
    (ρ : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K))
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hfix : ∀ (γ : Gamma0 M) (x : FbK M H K), (x : LaurentSeries K) ∈ modularFunctionFieldFullC K M → ρ γ x = x)
    (hℓM : ¬ ℓ ∣ M) (hρ : IsDiamondPullbackModL K M H ρ)
    (u : FbK M H K) (hu : u ∈ Fix ρ) :
    ∃ y : FullK M K, incl hle y = u := by
  have hmem : (u : LaurentSeries K) ∈ modularFunctionFieldFullC K M :=
    ModularCurve.coe_mem_modularFunctionFieldFullC_of_forall_diamondPullbackModL_apply_eq M H hℓM K ρ hρ
      hfix u ((mem_Fix_iff (ρ := ρ) u).mp hu)
  exact ⟨⟨u, hmem⟩, Subtype.ext (coe_incl hle _)⟩

private theorem incl_isIntegral {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] [IsAlgClosed K]
    (ρ : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K))
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hfix : ∀ (γ : Gamma0 M) (x : FbK M H K), (x : LaurentSeries K) ∈ modularFunctionFieldFullC K M → ρ γ x = x)
    (hℓM : ¬ ℓ ∣ M) (hρ : IsDiamondPullbackModL K M H ρ) :
    (incl hle : FullK M K →ₐ[K] FbK M H K).toRingHom.IsIntegral := by
  have := finite_range (ρ := ρ) hρ
  intro u
  obtain ⟨p, hp, hpu⟩ := FixedPoints.isIntegral ρ.range (FbK M H K) u

  classical
  let ψ : Fix ρ → FullK M K := fun c => (exists_incl_eq_of_mem_Fix ρ hle hfix hℓM hρ c.1 c.2).choose
  have hψ : ∀ c : Fix ρ, incl hle (ψ c) = c.1 := fun c =>
    (exists_incl_eq_of_mem_Fix ρ hle hfix hℓM hρ c.1 c.2).choose_spec
  have hinj : Function.Injective (incl hle : FullK M K →ₐ[K] FbK M H K) := (incl hle).injective
  let ψh : Fix ρ →+* FullK M K :=
    { toFun := ψ
      map_one' := hinj (show incl hle (ψ 1) = incl hle 1 by rw [hψ, map_one]; rfl)
      map_mul' := fun a b => hinj (show incl hle (ψ (a * b)) = incl hle (ψ a * ψ b) by
        rw [hψ, map_mul, hψ, hψ]; rfl)
      map_zero' := hinj (show incl hle (ψ 0) = incl hle 0 by rw [hψ, map_zero]; rfl)
      map_add' := fun a b => hinj (show incl hle (ψ (a + b)) = incl hle (ψ a + ψ b) by
        rw [hψ, map_add, hψ, hψ]; rfl) }
  refine ⟨p.map ψh, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (incl hle : FullK M K →ₐ[K] FbK M H K).toRingHom.comp ψh = algebraMap (Fix ρ) (FbK M H K) := by
    ext c : 1
    exact hψ c
  rw [this]
  exact hpu

private theorem exists_rho_of_comp_incl_eq {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] [IsAlgClosed K]
    {Ω : Type*} [Field Ω] [Algebra K Ω]
    (ρ : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K))
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hfix : ∀ (γ : Gamma0 M) (x : FbK M H K), (x : LaurentSeries K) ∈ modularFunctionFieldFullC K M → ρ γ x = x)
    (hℓM : ¬ ℓ ∣ M) (hρ : IsDiamondPullbackModL K M H ρ)
    (ψ ψ' : FbK M H K →ₐ[K] Ω)
    (h : ψ.comp (incl hle) = ψ'.comp (incl hle)) :
    ∃ γ : Gamma0 M, ψ' = ψ.comp (ρ γ : FbK M H K →ₐ[K] FbK M H K) := by
  have := finite_range (ρ := ρ) hρ

  have hagree : ∀ c : Fix ρ, ψ' c.1 = ψ c.1 := by
    intro c
    obtain ⟨y, hy⟩ := exists_incl_eq_of_mem_Fix ρ hle hfix hℓM hρ c.1 c.2
    rw [← hy]
    exact (AlgHom.congr_fun h y).symm
  let _iA1 : Algebra (Fix ρ) Ω := (ψ.toRingHom.comp (Fix ρ).subtype).toAlgebra
  let _iA2 : Algebra (FbK M H K) Ω := ψ.toRingHom.toAlgebra
  have _iT : @IsScalarTower (Fix ρ) (FbK M H K) Ω _ _iA2.toSMul _iA1.toSMul :=
    @IsScalarTower.of_algebraMap_eq (Fix ρ) (FbK M H K) Ω _ _ _ _ _iA2 _iA1 fun c => rfl
  have _igal : IsGalois (Fix ρ) (FbK M H K) := IsGalois.of_fixed_field (FbK M H K) ρ.range
  let ψ'F : FbK M H K →ₐ[Fix ρ] Ω := { ψ'.toRingHom with commutes' := fun c => hagree c }
  let g : FbK M H K →ₐ[Fix ρ] FbK M H K :=
    @AlgHom.restrictNormal _ _ _ _ _ _ _ _iA1 ψ'F (FbK M H K) _ _ _ _iA2 _ _iT _
  have hg : ∀ y, ψ (g y) = ψ' y := fun y =>
    @AlgHom.restrictNormal_commutes _ _ _ _ _ _ _ _iA1 ψ'F (FbK M H K) _ _ _ _iA2 _ _iT _ y
  let ge : FbK M H K ≃ₐ[Fix ρ] FbK M H K := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  obtain ⟨gr, hgr⟩ := FixedPoints.toAlgAut_surjective ρ.range (FbK M H K) ge
  obtain ⟨γ, hγ⟩ := gr.2
  refine ⟨γ, AlgHom.ext fun y => ?_⟩
  rw [AlgHom.comp_apply, ← hg y]
  change ψ (ge y) = ψ ((ρ γ : FbK M H K →ₐ[K] FbK M H K) y)
  rw [← hgr, MulSemiringAction.toAlgAut_apply, AlgEquiv.coe_toAlgHom, hγ]
  rfl

private theorem smul_restrictAlong {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {Ω : Type*} [Field Ω] [Algebra K Ω] (τ : FbK M H K ≃ₐ[K] FbK M H K)
    (W : Place K Ω) (ψ : FbK M H K →ₐ[K] Ω) (h : ψ.toRingHom.IsIntegral)
    (h' : (ψ.comp (τ.symm : FbK M H K →ₐ[K] FbK M H K)).toRingHom.IsIntegral) :
    τ • W.restrictAlong ψ h = W.restrictAlong (ψ.comp (τ.symm : FbK M H K →ₐ[K] FbK M H K)) h' := by
  apply Place.ext
  ext y
  rw [Place.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  let _ := algebraAlong ψ
  let _ := algebraAlong (ψ.comp (τ.symm : FbK M H K →ₐ[K] FbK M H K))
  rfl

private theorem restrictAlong_restrictAlong {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {Ω : Type*} [Field Ω] [Algebra K Ω]
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (W : Place K Ω) (ψ : FbK M H K →ₐ[K] Ω) (h : ψ.toRingHom.IsIntegral)
    (hi : (incl hle : FullK M K →ₐ[K] FbK M H K).toRingHom.IsIntegral)
    (h' : (ψ.comp (incl hle)).toRingHom.IsIntegral) :
    (W.restrictAlong ψ h).restrictAlong (incl hle) hi = W.restrictAlong (ψ.comp (incl hle)) h' := by
  apply Place.ext
  let _ := algebraAlong ψ
  let _ := algebraAlong (incl hle : FullK M K →ₐ[K] FbK M H K)
  let _ := algebraAlong (ψ.comp (incl hle))
  rfl

private theorem comap_eq_iff {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (Q : Place K (FbK M H K)) (P : Place K (FullK M K))
    (hi : (incl hle : FullK M K →ₐ[K] FbK M H K).toRingHom.IsIntegral) :
    Q.toValuationSubring.comap (IntermediateField.inclusion hle).toRingHom = P.toValuationSubring ↔
      Q.restrictAlong (incl hle) hi = P := by
  rw [Place.ext_iff]
  let _ := algebraAlong (incl hle : FullK M K →ₐ[K] FbK M H K)
  exact Iff.rfl

private theorem exists_gamma0_apply_eq {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) :
    ∃ γ : Gamma0 M, ((((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) = u := by

  have hord : addOrderOf (![0, ((u⁻¹ : (ZMod M)ˣ) : ZMod M)] : Fin 2 → ZMod M) = M := by
    rw [← AddEquiv.addOrderOf_eq (Setup.pairEquiv (M := M)), show Setup.pairEquiv (M := M) ![0, _] =
      ((0 : ZMod M), ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) from rfl, Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_left]
    have : ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = ((((u⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℕ) : ZMod M) :=
      (ZMod.natCast_zmod_val _).symm
    rw [this, ZMod.addOrderOf_coe _ (NeZero.ne M)]
    have hcop : Nat.Coprime (((u⁻¹ : (ZMod M)ˣ) : ZMod M).val) M := ZMod.val_coe_unit_coprime u⁻¹
    rw [Nat.Coprime] at hcop
    rw [Nat.gcd_comm, hcop, Nat.div_one]
  obtain ⟨a, ha⟩ := Setup.exists_row_eq _ hord
  have ha0 : (((a : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod M) = 0 := congrFun ha 0
  have ha1 : (((a : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) = ((u⁻¹ : (ZMod M)ˣ) : ZMod M) := congrFun ha 1
  refine ⟨⟨a, Gamma0_mem.mpr ha0⟩, ?_⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe a
  rw [Matrix.det_fin_two] at hdet
  have hdet' := congrArg (fun z : ℤ => (z : ZMod M)) hdet
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, ha0, ha1, mul_zero, sub_zero] at hdet'
  change (((a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) = u
  calc (((a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M)
      = (((a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * u := by
        rw [mul_assoc, Units.inv_mul, mul_one]
    _ = u := by rw [hdet', one_mul]

end Concrete

end DoubleCosetOrdPos

namespace DoubleCosetOrdPos

section MainAt

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
  {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]

private def ιbOf {A : Type*} [AddCommGroup A] (P Q : A) (hP : M • P = 0) (hQ : M • Q = 0) :
    (Fin 2 → ZMod M) →+ A where
  toFun v := (v 0).val • P + (v 1).val • Q
  map_zero' := by simp
  map_add' v w := by
    simp only [Pi.add_apply, val_add_nsmul hP, val_add_nsmul hQ]
    abel

private theorem ιbOf_apply {A : Type*} [AddCommGroup A] (P Q : A) (hP : M • P = 0) (hQ : M • Q = 0)
    (v : Fin 2 → ZMod M) :
    ιbOf P Q hP hQ v = (v 0).val • P + (v 1).val • Q := rfl

private theorem smulRestrictAlongEq {K : Type*} [Field K] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] [IsAlgClosed K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    (W₀ : Place K Ω) (ρ : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K))
    (γ : Gamma0 M) (ψ ψ' : FbK M H K →ₐ[K] Ω)
    (hintψ : ψ.toRingHom.IsIntegral) (hintψ' : ψ'.toRingHom.IsIntegral)
    (h2 : ψ' = ψ.comp (ρ γ⁻¹ : FbK M H K →ₐ[K] FbK M H K))
    (hρsymm : ((ρ γ).symm : FbK M H K →ₐ[K] FbK M H K) = (ρ γ⁻¹ : FbK M H K →ₐ[K] FbK M H K))
    (rA_congr : ∀ (φ φ' : FbK M H K →ₐ[K] Ω) (h : φ.toRingHom.IsIntegral) (h' : φ'.toRingHom.IsIntegral),
      φ = φ' → W₀.restrictAlong φ h = W₀.restrictAlong φ' h') :
    ρ γ • W₀.restrictAlong ψ hintψ = W₀.restrictAlong ψ' hintψ' := by
  have hint' : (ψ.comp ((ρ γ).symm : FbK M H K →ₐ[K] FbK M H K)).toRingHom.IsIntegral := by
    rw [hρsymm, ← h2]; exact hintψ'
  rw [smul_restrictAlong (ρ γ) W₀ ψ hintψ hint']
  exact rA_congr _ _ _ _ (by rw [hρsymm, ← h2])

private theorem main_at (hℓM : ¬ ℓ ∣ M)
    (ρ : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K)) (hρ : IsDiamondPullbackModL K M H ρ)
    (hle : modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hfix : ∀ (γ : Gamma0 M) (x : FbK M H K),
      (x : LaurentSeries K) ∈ modularFunctionFieldFullC K M → ρ γ x = x)
    (j₀ : K) (g₀ : SL(2, ℤ)) (hg₀ : IsOfFinOrder g₀)
    (E₀ : WeierstrassCurve K) [E₀.IsElliptic] (hE₀ : E₀.j = j₀) (σv : VariableChange K) (hσv : σv • E₀ = E₀)
    (Pb Qb : E₀.toAffine.Point) (hPb : M • Pb = 0) (hQb : M • Qb = 0)
    (hbasis : ∀ T : E₀.toAffine.Point, M • T = 0 → ∃! c : ZMod M × ZMod M, T = c.1.val • Pb + c.2.val • Qb)
    (hσιb : ∀ v : Fin 2 → ZMod M,
      autPt σv hσv (ιbOf Pb Qb hPb hQb v) = -ιbOf Pb Qb hPb hQb (Matrix.vecMul v (red M g₀))) :
    ∃ ι : {P : Place K (FullK M K) // 0 < P.ord (jFull M K - algebraMap K (FullK M K) j₀)} →
        DoubleCoset.Quotient (Gamma0 M : Set SL(2, ℤ)) (Subgroup.zpowers g₀ : Set SL(2, ℤ)),
      Function.Injective ι ∧
      ∀ (P : {P : Place K (FullK M K) // 0 < P.ord (jFull M K - algebraMap K (FullK M K) j₀)}) (g : SL(2, ℤ)),
        ι P = DoubleCoset.mk (Gamma0 M) (Subgroup.zpowers g₀) g →
        ∀ γ : Gamma0 M, g⁻¹ * (γ : SL(2, ℤ)) * g ∈ Subgroup.zpowers g₀ →
        ∀ Q : Place K (FbK M H K),
          Q.toValuationSubring.comap (IntermediateField.inclusion hle).toRingHom = P.1.toValuationSubring →
          ρ γ • Q = Q := by
  have hMK : (M : K) ≠ 0 := fun h => hℓM ((CharP.cast_eq_zero_iff K ℓ M).mp h)

  obtain ⟨𝕄, _iF, _iD, _iA, t, ht, hfin, hgal, W₀, hW₀, θ, ρD, hfull, hθinj, -, -, -, hsurjC, -⟩ :=
    ModularCurve.exists_equivariant_torsion_reduction_ofJ K ℓ M hMK j₀ E₀ hE₀
  have := hfin
  have := hgal

  let tk : K⟮t⟯ := ⟨t, IntermediateField.mem_adjoin_simple_self K t⟩
  let E : WeierstrassCurve K⟮t⟯ := WeierstrassCurve.ofJ tk
  have hEj : E.j = tk := WeierstrassCurve.ofJ_j tk
  have hjt : algebraMap K⟮t⟯ 𝕄 E.j = t := by rw [hEj]; rfl
  have hEtr : Transcendental K E.j := by
    rw [hEj]
    intro halg
    exact ht (by simpa using halg.algebraMap (A := 𝕄))

  let xH : FbK M H K := incl hle (jFull M K)
  have hxH : (xH : LaurentSeries K) = jqModC K := coe_incl hle _

  obtain ⟨Ψ, hnat, hdia, hlev, hsep, hexh⟩ :=
    ModularCurve.exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j
      K M hMK H xH hxH K⟮t⟯ 𝕄 E hEtr hfull
  obtain ⟨Φ₀, -⟩ :=
    ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j K M hMK K⟮t⟯ 𝕄 E hEtr hfull
  have hΨt : ∀ R, ((Ψ R).1 : FbK M H K →ₐ[K] 𝕄) xH = t := fun R => by rw [(Ψ R).2, hjt]

  let Pt : Type u := (E.baseChange 𝕄).toAffine.Point
  let G : Type u := 𝕄 ≃ₐ[K⟮t⟯] 𝕄
  let X : Type u := {ψ : FbK M H K →ₐ[K] 𝕄 // ψ xH = t}
  let X₀ : Type u := {ψ₀ : FullK M K →ₐ[K] 𝕄 // ψ₀ (jFull M K) = t}

  let toSA : G →* SemilinearAut K 𝕄 :=
    { toFun := fun σ => SemilinearAut.ofAlgAut (σ.restrictScalars K)
      map_one' := by rw [show (1 : G).restrictScalars K = 1 from AlgEquiv.ext fun _ => rfl, map_one]
      map_mul' := fun σ τ => by
        rw [show (σ * τ : G).restrictScalars K = σ.restrictScalars K * τ.restrictScalars K from
          AlgEquiv.ext fun _ => rfl, map_mul] }
  let _inst : MulAction G (Place K 𝕄) := MulAction.compHom (Place K 𝕄) toSA
  let D : Subgroup G := MulAction.stabilizer G W₀
  have hD : ∀ σ : G, σ ∈ D ↔ SemilinearAut.ofAlgAut (σ.restrictScalars K) • W₀ = W₀ := fun σ => Iff.rfl

  have hint : ∀ ψ : FbK M H K →ₐ[K] 𝕄, ψ xH = t → ψ.toRingHom.IsIntegral :=
    fun ψ hψ => isIntegral_of_apply_eq xH t ψ hψ
  have hint₀ : ∀ ψ₀ : FullK M K →ₐ[K] 𝕄, ψ₀ (jFull M K) = t → ψ₀.toRingHom.IsIntegral :=
    fun ψ₀ hψ₀ => isIntegral_of_apply_eq (jFull M K) t ψ₀ hψ₀
  have hincl : (incl hle : FullK M K →ₐ[K] FbK M H K).toRingHom.IsIntegral :=
    incl_isIntegral ρ hle hfix hℓM hρ

  let ιb : (Fin 2 → ZMod M) →+ E₀.toAffine.Point := ιbOf Pb Qb hPb hQb
  have hιb_inj : Function.Injective ιb := by
    intro v w h
    have hT : M • ιb v = 0 := by rw [← map_nsmul, show M • v = 0 by ext i; simp, map_zero]
    obtain ⟨c, -, huniq⟩ := hbasis _ hT
    have h1 : (v 0, v 1) = c := huniq (v 0, v 1) rfl
    have h2 : (w 0, w 1) = c := huniq (w 0, w 1) (by rw [h]; rfl)
    have h12 := h1.trans h2.symm
    funext i
    fin_cases i
    · exact congrArg Prod.fst h12
    · exact congrArg Prod.snd h12
  have hιb_surj : ∀ T : E₀.toAffine.Point, M • T = 0 → ∃ v, ιb v = T := by
    intro T hT
    obtain ⟨c, hc, -⟩ := hbasis T hT
    exact ⟨![c.1, c.2], hc.symm⟩
  have hθ_inj : ∀ P Q : Pt, M • P = 0 → M • Q = 0 → θ P = θ Q → P = Q := by
    intro P Q hP hQ h
    have := hθinj M (P - Q) hℓM (by rw [nsmul_sub, hP, hQ, sub_zero]) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp this
  obtain ⟨R₁⟩ : Nonempty (OrdM M Pt) := by

    let v₀ : Fin 2 → ZMod M := ![1, 0]
    have hv₀ : addOrderOf v₀ = M := by
      rw [← AddEquiv.addOrderOf_eq (Setup.pairEquiv (M := M)),
        show Setup.pairEquiv (M := M) v₀ = ((1 : ZMod M), (0 : ZMod M)) from rfl, Prod.addOrderOf_mk,
        addOrderOf_zero, ZMod.addOrderOf_one, Nat.lcm_one_right]
    have hT₀ : addOrderOf (ιb v₀) = M := by rw [addOrderOf_injective ιb hιb_inj, hv₀]

    have hcardV : Nat.card (Fin 2 → ZMod M) = M ^ 2 := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    let ιr : (Fin 2 → ZMod M) → {T : E₀.toAffine.Point // M • T = 0} :=
      fun v => ⟨ιb v, by rw [← map_nsmul, show M • v = 0 by ext i; simp, map_zero]⟩
    have hιr : Function.Bijective ιr :=
      ⟨fun v w h => hιb_inj (congrArg Subtype.val h), fun T => by
        obtain ⟨v, hv⟩ := hιb_surj T.1 T.2; exact ⟨v, Subtype.ext hv⟩⟩
    have hcard₀ : Nat.card {T : E₀.toAffine.Point // M • T = 0} = M ^ 2 := by
      rw [← Nat.card_eq_of_bijective ιr hιr, hcardV]
    let θr : {P : Pt // M • P = 0} → {T : E₀.toAffine.Point // M • T = 0} :=
      fun P => ⟨θ P.1, by rw [← map_nsmul, P.2, map_zero]⟩
    have hθr : Function.Injective θr := fun P Q h => Subtype.ext (hθ_inj _ _ P.2 Q.2 (congrArg Subtype.val h))
    have : Finite {T : E₀.toAffine.Point // M • T = 0} :=
      Nat.finite_of_card_ne_zero (by rw [hcard₀]; exact pow_ne_zero 2 (NeZero.ne M))
    obtain ⟨⟨R, hR⟩, hθR⟩ := (hθr.bijective_of_nat_card_le (by rw [hcard₀, hfull])).2 ⟨ιb v₀, nsmul_of_addOrderOf_eq hT₀⟩
    have hθR' : θ R = ιb v₀ := congrArg Subtype.val hθR
    refine ⟨⟨R, Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hR) ?_⟩⟩
    rw [← hT₀, ← hθR']
    exact addOrderOf_map_dvd θ R

  obtain ⟨-, hFi, hFii, hFiii, -⟩ :=
    AlgebraicCurve.Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois K xH t j₀ (Ψ R₁).1 (hΨt R₁) hfin hgal
      hint W₀ hW₀
  obtain ⟨-, hOi, hOii, hOiii, -⟩ :=
    AlgebraicCurve.Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois K (jFull M K) t j₀
      (((Ψ R₁).1 : FbK M H K →ₐ[K] 𝕄).comp (incl hle)) (hΨt R₁) hfin hgal hint₀ W₀ hW₀

  have rA_congr : ∀ (φ φ' : FbK M H K →ₐ[K] 𝕄) (h : φ.toRingHom.IsIntegral) (h' : φ'.toRingHom.IsIntegral),
      φ = φ' → W₀.restrictAlong φ h = W₀.restrictAlong φ' h' := by
    rintro φ φ' h h' rfl; rfl

  have hρsymm : ∀ γ : Gamma0 M, ((ρ γ).symm : FbK M H K →ₐ[K] FbK M H K) = (ρ γ⁻¹ : FbK M H K →ₐ[K] FbK M H K) := by
    intro γ; rw [map_inv, AlgEquiv.aut_inv]

  let S : Setup M Pt E₀.toAffine.Point G X X₀ (Place K (FbK M H K)) (Place K (FullK M K)) :=
    { g₀ := g₀
      D := D
      act := fun σ => Point.map (σ : 𝕄 →ₐ[K⟮t⟯] 𝕄)
      θ := θ
      σ₀ := autPt σv hσv
      ιb := ιb
      res := fun ψ => ⟨ψ.1.comp (incl hle), ψ.2⟩
      actX := fun σ ψ => ⟨((σ : 𝕄 →ₐ[K⟮t⟯] 𝕄).restrictScalars K).comp ψ.1, by
        show σ (ψ.1 xH) = t
        rw [ψ.2]; exact σ.commutes tk⟩
      actX₀ := fun σ ψ₀ => ⟨((σ : 𝕄 →ₐ[K⟮t⟯] 𝕄).restrictScalars K).comp ψ₀.1, by
        show σ (ψ₀.1 (jFull M K)) = t
        rw [ψ₀.2]; exact σ.commutes tk⟩
      πF := fun ψ => W₀.restrictAlong ψ.1 (hint ψ.1 ψ.2)
      π₀ := fun ψ₀ => W₀.restrictAlong ψ₀.1 (hint₀ ψ₀.1 ψ₀.2)
      ovr := fun Q => Q.restrictAlong (incl hle) hincl
      pF := fun Q => 0 < Q.ord (xH - algebraMap K (FbK M H K) j₀)
      p0 := fun P => 0 < P.ord (jFull M K - algebraMap K (FullK M K) j₀)
      Ψ := fun R => ⟨(Ψ R).1, hΨt R⟩
      dia := fun γ Q => ρ γ • Q
      g₀_fin := hg₀
      act_one := fun P => by rcases P with _ | ⟨x, y, h⟩ <;> rfl
      act_mul := fun σ τ P => by
        show Point.map ((σ * τ : G) : 𝕄 →ₐ[K⟮t⟯] 𝕄) P =
          Point.map (σ : 𝕄 →ₐ[K⟮t⟯] 𝕄) (Point.map (τ : 𝕄 →ₐ[K⟮t⟯] 𝕄) P)
        rw [Point.map_map]; rfl
      θ_inj := hθ_inj
      ιb_inj := hιb_inj
      ιb_surj := hιb_surj
      σ_ιb := hσιb
      shadow := by
        obtain ⟨τ, hτ, hh⟩ := hsurjC σv hσv
        refine ⟨τ, (hD τ).mpr hτ, fun P => ?_⟩
        rcases hh with hh | hh
        · exact Or.inl ((autPt_eq_iff_heq σv hσv (θ P) _).mpr (hh P)).symm
        · right
          have h1 := (autPt_eq_iff_heq σv hσv (θ P) _).mpr (hh P)
          rw [← neg_eq_iff_eq_neg, ← h1]
          rfl
      res_act := fun σ ψ => rfl
      ovr_π := fun ψ => restrictAlong_restrictAlong hle W₀ ψ.1 (hint ψ.1 ψ.2) hincl (hint₀ _ ψ.2)
      p_ovr := fun Q hQ => by
        have h1 : xH - algebraMap K (FbK M H K) j₀ = incl hle (jFull M K - algebraMap K (FullK M K) j₀) := by
          rw [map_sub, AlgHom.commutes]
        rw [h1, Place.ord_restrictAlong (incl hle) hincl]
        refine mul_pos ?_ hQ
        let _ := algebraAlong (incl hle : FullK M K →ₐ[K] FbK M H K)
        have _ := isScalarTower_along (incl hle : FullK M K →ₐ[K] FbK M H K)
        have _ := isIntegral_along (incl hle : FullK M K →ₐ[K] FbK M H K) hincl
        exact_mod_cast Q.ramificationIndex_pos (F := FullK M K)
      F3 := fun Q hQ => by
        obtain ⟨ψ, hψ, h⟩ := hFii Q hQ
        exact ⟨⟨ψ, hψ⟩, h⟩
      F4 := fun ψ ψ' => by
        rw [hFiii ψ.1 ψ'.1 ψ.2 ψ'.2]
        refine exists_congr fun σ => ?_
        rw [Subtype.ext_iff]
        exact Iff.rfl
      O3 := fun P hP => by
        obtain ⟨ψ₀, hψ₀, h⟩ := hOii P hP
        exact ⟨⟨ψ₀, hψ₀⟩, h⟩
      O4 := fun ψ₀ ψ₀' => by
        rw [hOiii ψ₀.1 ψ₀'.1 ψ₀.2 ψ₀'.2]
        refine exists_congr fun σ => ?_
        rw [Subtype.ext_iff]
        exact Iff.rfl
      Ψnat := fun σ R R' h => Subtype.ext (hnat σ R R' h)
      Ψres := fun u R R' h => by
        obtain ⟨γ, hγ⟩ := exists_gamma0_apply_eq (M := M) u
        have h1 := hdia ρ hρ γ R R' (by rw [h, hγ])
        apply Subtype.ext
        change ((Ψ R').1 : FbK M H K →ₐ[K] 𝕄).comp (incl hle) = ((Ψ R).1 : FbK M H K →ₐ[K] 𝕄).comp (incl hle)
        rw [h1]
        exact AlgHom.ext fun y => congrArg ((Ψ R).1 : FbK M H K →ₐ[K] 𝕄) (rho_incl ρ hle hfix γ y)
      Ψneg := fun R R' h => by
        apply Subtype.ext
        change ((Ψ R').1 : FbK M H K →ₐ[K] 𝕄) = (Ψ R).1
        rw [hlev (-1) R R' (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))]
        rw [h, Units.val_neg, Units.val_one, val_neg_nsmul (nsmul_of_addOrderOf_eq R.2),
          val_one_nsmul (nsmul_of_addOrderOf_eq R.2)]
      Ψsep0 := fun R R' h => by
        have h1 : ((Ψ R).1 : FbK M H K →ₐ[K] 𝕄).comp (incl hle) = ((Ψ R').1 : FbK M H K →ₐ[K] 𝕄).comp (incl hle) :=
          congrArg Subtype.val h
        obtain ⟨γ, hγ⟩ := exists_rho_of_comp_incl_eq ρ hle hfix hℓM hρ _ _ h1
        let a : (ZMod M)ˣ := dU M γ⁻¹
        have h2 := hdia ρ hρ γ R (Setup.mkU a R) (by rw [Setup.mkU_val, coe_dU_inv])
        have h3 : Ψ R' = Ψ (Setup.mkU a R) := Subtype.ext (hγ.trans h2.symm)
        obtain ⟨w, -, hw⟩ := hsep (Setup.mkU a R) R' h3
        refine ⟨w * a, ?_⟩
        rw [hw, Setup.mkU_val, Units.val_mul, val_mul_nsmul (nsmul_of_addOrderOf_eq R.2)]
      Ψexh := fun ψ => by
        obtain ⟨R, hR⟩ := hexh ψ.1 (by rw [ψ.2, hjt])
        exact ⟨R, Subtype.ext hR⟩
      tors_fin := Nat.finite_of_card_ne_zero (by rw [hfull]; exact pow_ne_zero 2 (NeZero.ne M))
      X₀_fin := by
        have : Finite (Setup.Cyc Pt M) :=
          Setup.finite_cyc (Nat.finite_of_card_ne_zero (by rw [hfull]; exact pow_ne_zero 2 (NeZero.ne M)))
        exact Finite.of_equiv _ (Φ₀.trans (Equiv.subtypeEquivRight fun ψ₀ => by rw [hjt]; exact Iff.rfl))
      cardX₀ := by
        rw [Nat.card_congr (Φ₀.trans (Equiv.subtypeEquivRight fun ψ₀ => by rw [hjt]; exact Iff.rfl)).symm]
      dia_Ψ := fun γ R R' h => by
        change ρ γ • W₀.restrictAlong (Ψ R).1 (hint _ (hΨt R)) = W₀.restrictAlong (Ψ R').1 (hint _ (hΨt R'))
        have h' : R'.1 = ((((((γ⁻¹ : Gamma0 M) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M).val) • R.1 := by
          rw [h, ← coe_dU_inv, inv_inv]
        have h2 := hdia ρ hρ γ⁻¹ R R' h'
        exact smulRestrictAlongEq W₀ ρ γ ((Ψ R).1) ((Ψ R').1) (hint _ (hΨt R))
          (hint _ (hΨt R')) h2 (hρsymm γ) rA_congr }

  obtain ⟨ι, hι, hstab⟩ := S.core
  refine ⟨ι, hι, fun P g hg γ hγ Q hQ => hstab P g hg γ hγ Q ?_⟩
  exact (comap_eq_iff hle Q P.1 hincl).mp hQ

end MainAt

end DoubleCosetOrdPos

namespace DoubleCosetOrdPos

section Values

variable (M : ℕ) [NeZero M]

omit [NeZero M] in
private theorem red_ST : red M (ModularGroup.S * ModularGroup.T) = !![0, -1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [red, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T]

omit [NeZero M] in
private theorem red_S : red M ModularGroup.S = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [red, ModularGroup.coe_S]

omit [NeZero M] in
omit [NeZero M] in
private theorem vecMul_red_ST (v : Fin 2 → ZMod M) :
    Matrix.vecMul v (red M (ModularGroup.S * ModularGroup.T)) = ![v 1, -v 0 + v 1] := by
  rw [red_ST]
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

omit [NeZero M] in
private theorem vecMul_red_S (v : Fin 2 → ZMod M) :
    Matrix.vecMul v (red M ModularGroup.S) = ![v 1, -v 0] := by
  rw [red_S]
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem isOfFinOrder_ST : IsOfFinOrder (ModularGroup.S * ModularGroup.T) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T,
      pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem isOfFinOrder_S : IsOfFinOrder ModularGroup.S := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_two]

variable {M}
variable {L : Type*} [Field L] [DecidableEq L] {E₀ : WeierstrassCurve L} (σv : VariableChange L) (hσv : σv • E₀ = E₀)
  {Pb Qb : E₀.toAffine.Point} (hPb : M • Pb = 0) (hQb : M • Qb = 0)

private theorem autPt_ιbOf_ST (h1 : HEq (Point.vcInvFun σv E₀.toAffine Pb) Qb)
    (h2 : HEq (Point.vcInvFun σv E₀.toAffine Qb) (-Pb - Qb)) (v : Fin 2 → ZMod M) :
    autPt σv hσv (ιbOf Pb Qb hPb hQb v) = -ιbOf Pb Qb hPb hQb
      (Matrix.vecMul v (red M (ModularGroup.S * ModularGroup.T))) := by
  have e1 : autPt σv hσv Pb = Qb := (autPt_eq_iff_heq σv hσv Pb Qb).mpr h1
  have e2 : autPt σv hσv Qb = -Pb - Qb := (autPt_eq_iff_heq σv hσv Qb _).mpr h2
  rw [vecMul_red_ST, ιbOf_apply, ιbOf_apply, map_add, map_nsmul, map_nsmul, e1, e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [val_add_nsmul hQb, val_neg_nsmul hQb, nsmul_sub, smul_neg]
  abel

private theorem autPt_ιbOf_S (h1 : HEq (Point.vcInvFun σv E₀.toAffine Pb) Qb)
    (h2 : HEq (Point.vcInvFun σv E₀.toAffine Qb) (-Pb)) (v : Fin 2 → ZMod M) :
    autPt σv hσv (ιbOf Pb Qb hPb hQb v) = -ιbOf Pb Qb hPb hQb
      (Matrix.vecMul v (red M ModularGroup.S)) := by
  have e1 : autPt σv hσv Pb = Qb := (autPt_eq_iff_heq σv hσv Pb Qb).mpr h1
  have e2 : autPt σv hσv Qb = -Pb := (autPt_eq_iff_heq σv hσv Qb _).mpr h2
  rw [vecMul_red_S, ιbOf_apply, ιbOf_apply, map_add, map_nsmul, map_nsmul, e1, e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [val_neg_nsmul hQb, smul_neg]
  abel

end Values

end DoubleCosetOrdPos

namespace ModularCurve

open ModularCurve.QExpNaturality
open DoubleCosetOrdPos

theorem exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (K : Type*) [Field K] [IsAlgClosed K] [CharP K ℓ]
    (ρ : CongruenceSubgroup.Gamma0 M →*
      (ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H) ≃ₐ[K]
        ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H)))
    (hρ : ModularCurve.IsDiamondPullbackModL K M H ρ)
    (hle : ModularCurve.modularFunctionFieldFullC K M ≤
      ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hfix : ∀ (γ : CongruenceSubgroup.Gamma0 M)
      (x : ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H)),
      (x : LaurentSeries K) ∈ ModularCurve.modularFunctionFieldFullC K M → ρ γ x = x) :
    (∃ ι : {P : AlgebraicCurve.Place K (ModularCurve.modularFunctionFieldFullC K M) //
              0 < P.ord (⟨ModularCurve.jqModC K, ModularCurve.jqModC_mem_full K M⟩ :
                ModularCurve.modularFunctionFieldFullC K M)} →
            DoubleCoset.Quotient
              (CongruenceSubgroup.Gamma0 M : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
              (Subgroup.zpowers (ModularGroup.S * ModularGroup.T) :
                Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
        Function.Injective ι ∧
        ∀ P (g : Matrix.SpecialLinearGroup (Fin 2) ℤ),
          ι P = DoubleCoset.mk (CongruenceSubgroup.Gamma0 M)
            (Subgroup.zpowers (ModularGroup.S * ModularGroup.T)) g →
          ∀ γ : CongruenceSubgroup.Gamma0 M,
            g⁻¹ * (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) * g ∈
              Subgroup.zpowers (ModularGroup.S * ModularGroup.T) →
            ∀ Q : AlgebraicCurve.Place K (ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H)),
              Q.toValuationSubring.comap (IntermediateField.inclusion hle).toRingHom =
                P.1.toValuationSubring →
              ρ γ • Q = Q) ∧
    (∃ ι : {P : AlgebraicCurve.Place K (ModularCurve.modularFunctionFieldFullC K M) //
              0 < P.ord ((⟨ModularCurve.jqModC K, ModularCurve.jqModC_mem_full K M⟩ :
                ModularCurve.modularFunctionFieldFullC K M) -
                algebraMap K (ModularCurve.modularFunctionFieldFullC K M) 1728)} →
            DoubleCoset.Quotient
              (CongruenceSubgroup.Gamma0 M : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
              (Subgroup.zpowers ModularGroup.S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
        Function.Injective ι ∧
        ∀ P (g : Matrix.SpecialLinearGroup (Fin 2) ℤ),
          ι P = DoubleCoset.mk (CongruenceSubgroup.Gamma0 M) (Subgroup.zpowers ModularGroup.S) g →
          ∀ γ : CongruenceSubgroup.Gamma0 M,
            g⁻¹ * (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) * g ∈ Subgroup.zpowers ModularGroup.S →
            ∀ Q : AlgebraicCurve.Place K (ModularCurve.qExpFunctionFieldC K (CohCarrier.GammaH M H)),
              Q.toValuationSubring.comap (IntermediateField.inclusion hle).toRingHom =
                P.1.toValuationSubring →
              ρ γ • Q = Q) := by
  classical
  have hMK : (M : K) ≠ 0 := fun h => hℓM ((CharP.cast_eq_zero_iff K ℓ M).mp h)
  constructor
  ·
    obtain ⟨E₀, hE, σv, Pb, Qb, hj, hσv, hPb, hQb, hbasis, h1, h2⟩ :=
      WeierstrassCurve.exists_j_eq_zero_torsion_basis_heq_vcInvFun_of_order_three K M hMK
    have := hE
    have h0 := main_at hℓM ρ hρ hle hfix 0 (ModularGroup.S * ModularGroup.T) (isOfFinOrder_ST) E₀ hj σv hσv
      Pb Qb hPb hQb hbasis (autPt_ιbOf_ST σv hσv hPb hQb h1 h2)
    have e0 : jFull M K - algebraMap K (FullK M K) 0 = jFull M K := by rw [map_zero, sub_zero]
    rw [e0] at h0
    exact h0
  ·
    obtain ⟨E₀, hE, σv, Pb, Qb, hj, hσv, hPb, hQb, hbasis, h1, h2⟩ :=
      WeierstrassCurve.exists_j_eq_1728_torsion_basis_heq_vcInvFun_of_order_four K M hMK
    have := hE
    exact main_at hℓM ρ hρ hle hfix 1728 ModularGroup.S (isOfFinOrder_S) E₀ hj σv hσv
      Pb Qb hPb hQb hbasis (autPt_ιbOf_S σv hσv hPb hQb h1 h2)

end ModularCurve

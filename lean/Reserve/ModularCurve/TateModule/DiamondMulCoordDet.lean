/-
The determinant identity for the diamond action on a rational Tate-module basis.

This transcribes the pin's
`P2M/Sol/S_ModularCurve_diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH.lean`
(`ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH`).  Given a basis
`b` of the rational Tate module of `J_H(M)` over the adjoined Hecke algebra, the
diamond operator `D_ℓ` times the determinant of the Frobenius matrix in the basis is
the scalar `ℓ`.  The proof is the pin's determinant computation `WeilDetPkg` over a
commutative base-change algebra, fed by the row-926 pairing and the commutation of the
generators on `J_H(M)`.

All pin helper blocks (`WeilDetPkg`, `WeilDetJH`) are kept `private`; only the headline
is public.

spec-pin: Theorems/Thm_ModularCurve_diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH.lean
spec-pin: P2M/Sol/S_ModularCurve_diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH.lean
-/
module

public import FLTForHuman.ModularCurve.TateModule.SimilitudePairing
public import FLTForHuman.ModularCurve.XH.Operators
public import FLTForHuman.ModularCurve.XH.HeckeCommute
public import FLTForHuman.ModularCurve.XH.DiamondLift
public import FLTForHuman.ModularCurve.HeckeDiamondCommute
public import FLTForHuman.ModularCurve.X1.Inputs

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace ModularCurve

namespace DiamondMulCoordDet

namespace WeilDetPkg

section Poly

open scoped IsMulCommutative

variable {K A' : Type} [Field K] [Ring A'] [Algebra K A'] (S : Subalgebra K A')
  [IsMulCommutative S]

private theorem det_smul_identity (x c00 c01 c10 c11 : S) :
    c00 * (x * c11) - c01 * (x * c10) = x * (c00 * c11 - c10 * c01) := by
  ring

private theorem sub_mul_right_comm (D d s : S) (ℓ : ℕ) :
    (D * d - ℓ) * s = D * s * d - ℓ * s := by
  ring

end Poly

variable {p : ℕ} [Fact p.Prime]
variable {T : Type} [AddCommGroup T] [Module ℤ_[p] T]

abbrev baseChangedTateModule (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[p] T] : Type :=
  ℚ_[p] ⊗[ℤ_[p]] T

noncomputable abbrev endomorphismBaseChange (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T]
    [Module ℤ_[p] T] : Module.End ℤ_[p] T →ₐ[ℤ_[p]] Module.End ℚ_[p] (baseChangedTateModule p T) :=
  Module.End.baseChangeHom ℤ_[p] ℚ_[p] T

private theorem bc_apply (f : Module.End ℤ_[p] T) : endomorphismBaseChange p T f = f.baseChange ℚ_[p] := rfl

variable {ι₀ : Type} (A : ι₀ → Module.End ℤ_[p] T)

noncomputable def tateEndomorphismAlgebra (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T]
    [Module ℤ_[p] T] (A : ι₀ → Module.End ℤ_[p] T) : Subalgebra ℚ_[p] (Module.End ℚ_[p] (baseChangedTateModule p T)) :=
  Algebra.adjoin ℚ_[p] (Set.range fun g : ι₀ => (A g).baseChange ℚ_[p])

private theorem bc_mem_R (i : ι₀) : endomorphismBaseChange p T (A i) ∈ tateEndomorphismAlgebra p T A :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private theorem isMulCommutative_R (hA : ∀ (g g' : ι₀) (x : T), A g (A g' x) = A g' (A g x)) :
    IsMulCommutative (tateEndomorphismAlgebra p T A) := by
  refine Algebra.isMulCommutative_adjoin ℚ_[p] ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  show endomorphismBaseChange p T (A i) * endomorphismBaseChange p T (A j) = endomorphismBaseChange p T (A j) * endomorphismBaseChange p T (A i)
  rw [← map_mul, ← map_mul]
  congr 1
  exact LinearMap.ext fun x => hA i j x

private theorem mul_comm_R [IsMulCommutative (tateEndomorphismAlgebra p T A)] (r s : tateEndomorphismAlgebra p T A) : r * s = s * r :=
  IsMulCommutative.is_comm.comm r s

variable (φ : Module.End ℤ_[p] T)

private theorem commute_bc (hφ : ∀ (g : ι₀) (x : T), φ (A g x) = A g (φ x))
    {r : Module.End ℚ_[p] (baseChangedTateModule p T)} (hr : r ∈ tateEndomorphismAlgebra p T A) : r * endomorphismBaseChange p T φ = endomorphismBaseChange p T φ * r := by
  have hle : tateEndomorphismAlgebra p T A ≤ Subalgebra.centralizer ℚ_[p] {endomorphismBaseChange p T φ} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩ _ rfl
    show endomorphismBaseChange p T φ * endomorphismBaseChange p T (A i) = endomorphismBaseChange p T (A i) * endomorphismBaseChange p T φ
    rw [← map_mul, ← map_mul]
    congr 1
    exact LinearMap.ext fun x => hφ i x
  exact ((Subalgebra.mem_centralizer_iff ℚ_[p]).mp (hle hr) _ rfl).symm

variable (B : baseChangedTateModule p T →ₗ[ℚ_[p]] baseChangedTateModule p T →ₗ[ℚ_[p]] ℚ_[p])

private theorem B_swap (halt : ∀ v, B v v = 0) (x y : baseChangedTateModule p T) : B x y = -B y x := by
  have h := halt (x + y)
  rw [LinearMap.map_add₂, map_add, map_add, halt x, halt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem bal_R [IsMulCommutative (tateEndomorphismAlgebra p T A)]
    (hbal : ∀ (g : ι₀) (x y : baseChangedTateModule p T), B (endomorphismBaseChange p T (A g) x) y = B x (endomorphismBaseChange p T (A g) y))
    {r : Module.End ℚ_[p] (baseChangedTateModule p T)} (hr : r ∈ tateEndomorphismAlgebra p T A) : ∀ x y : baseChangedTateModule p T, B (r x) y = B x (r y) := by
  induction hr using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    exact hbal g
  | algebraMap a =>
    intro x y
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, LinearMap.map_smul₂, map_smul]
  | add f g _ _ ihf ihg =>
    intro x y
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.map_add₂, map_add, ihf, ihg]
  | mul f g hf hg ihf ihg =>
    intro x y
    have hc : f * g = g * f := congrArg Subtype.val (mul_comm_R A (⟨f, hf⟩ : tateEndomorphismAlgebra p T A) ⟨g, hg⟩)
    conv_rhs => rw [hc]
    rw [Module.End.mul_apply, Module.End.mul_apply, ihf, ihg]

private theorem B_self_R [IsMulCommutative (tateEndomorphismAlgebra p T A)] (halt : ∀ v, B v v = 0)
    (hbal : ∀ (g : ι₀) (x y : baseChangedTateModule p T), B (endomorphismBaseChange p T (A g) x) y = B x (endomorphismBaseChange p T (A g) y))
    {r : Module.End ℚ_[p] (baseChangedTateModule p T)} (hr : r ∈ tateEndomorphismAlgebra p T A) (x : baseChangedTateModule p T) : B x (r x) = 0 := by
  have h1 : B x (r x) = -B (r x) x := B_swap B halt x (r x)
  rw [bal_R A B hbal hr] at h1
  have h2 : B x (r x) + B x (r x) = 0 := add_eq_zero_iff_eq_neg.mpr h1
  rwa [add_self_eq_zero] at h2

variable (b : Module.Basis (Fin 2) (tateEndomorphismAlgebra p T A) (baseChangedTateModule p T))

private noncomputable def lam (r : tateEndomorphismAlgebra p T A) : ℚ_[p] :=
  B (b 0) ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1))

private theorem lam_neg (r : tateEndomorphismAlgebra p T A) : lam A B b (-r) = -lam A B b r := by
  simp only [lam, Subalgebra.coe_neg, LinearMap.neg_apply, map_neg]

private theorem lam_sub (r s : tateEndomorphismAlgebra p T A) : lam A B b (r - s) = lam A B b r - lam A B b s := by
  simp only [lam, Subalgebra.coe_sub, LinearMap.sub_apply, map_sub]

private theorem lam_natCast_mul (n : ℕ) (r : tateEndomorphismAlgebra p T A) :
    lam A B b (n * r) = (n : ℚ_[p]) * lam A B b r := by
  simp only [lam, Subalgebra.coe_mul, Module.End.mul_apply]
  have : ((n : tateEndomorphismAlgebra p T A) : Module.End ℚ_[p] (baseChangedTateModule p T)) = (n : Module.End ℚ_[p] (baseChangedTateModule p T)) :=
    map_natCast (tateEndomorphismAlgebra p T A).val n
  rw [this, Module.End.natCast_apply, map_nsmul, nsmul_eq_mul]

private theorem expand (v : baseChangedTateModule p T) :
    v = (b.repr v 0 : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0) +
      (b.repr v 1 : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1) := by
  conv_lhs => rw [← b.sum_repr v]
  rw [Fin.sum_univ_two]
  rfl

section Comb

variable [IsMulCommutative (tateEndomorphismAlgebra p T A)]
  (halt : ∀ v, B v v = 0)
  (hbal : ∀ (g : ι₀) (x y : baseChangedTateModule p T), B (endomorphismBaseChange p T (A g) x) y = B x (endomorphismBaseChange p T (A g) y))

include hbal in
private theorem B_coe_coe (r s : tateEndomorphismAlgebra p T A) (x y : baseChangedTateModule p T) :
    B ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) x) ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) y)
      = B x (((r * s : tateEndomorphismAlgebra p T A) : Module.End ℚ_[p] (baseChangedTateModule p T)) y) := by
  rw [bal_R A B hbal r.2, Subalgebra.coe_mul, Module.End.mul_apply]

include halt hbal in
private theorem B_coe_same (r s : tateEndomorphismAlgebra p T A) (i : Fin 2) :
    B ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) (b i)) ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b i)) = 0 := by
  rw [B_coe_coe A B hbal]
  exact B_self_R A B halt hbal (r * s).2 (b i)

include hbal in
private theorem B_coe_b0_b1 (r s : tateEndomorphismAlgebra p T A) :
    B ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)) ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1))
      = lam A B b (r * s) := by
  rw [B_coe_coe A B hbal]; rfl

include halt hbal in
private theorem B_coe_b1_b0 (r s : tateEndomorphismAlgebra p T A) :
    B ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1)) ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0))
      = -lam A B b (r * s) := by
  rw [B_coe_coe A B hbal, B_swap B halt, bal_R A B hbal (r * s).2]; rfl

include halt hbal in
private theorem B_comb (r s t u : tateEndomorphismAlgebra p T A) :
    B ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0) + (s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1))
        ((t : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0) + (u : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1))
      = lam A B b (r * u - s * t) := by
  rw [LinearMap.map_add₂, map_add, map_add, B_coe_same A B b halt hbal, B_coe_b0_b1 A B b hbal,
    B_coe_b1_b0 A B b halt hbal, B_coe_same A B b halt hbal, zero_add, add_zero,
    ← sub_eq_add_neg, lam_sub]

end Comb

section Opaque

variable [IsMulCommutative (tateEndomorphismAlgebra p T A)]
variable (F : Module.End ℚ_[p] (baseChangedTateModule p T))
  (hF : ∀ r : tateEndomorphismAlgebra p T A, (r : Module.End ℚ_[p] (baseChangedTateModule p T)) * F = F * r)

private noncomputable def detF : tateEndomorphismAlgebra p T A :=
  b.repr (F (b 0)) 0 * b.repr (F (b 1)) 1 - b.repr (F (b 1)) 0 * b.repr (F (b 0)) 1

omit [IsMulCommutative (tateEndomorphismAlgebra p T A)] in
include hF in
private theorem F_coe_apply (r : tateEndomorphismAlgebra p T A) (v : baseChangedTateModule p T) :
    F ((r : Module.End ℚ_[p] (baseChangedTateModule p T)) v) = (r : Module.End ℚ_[p] (baseChangedTateModule p T)) (F v) := by
  rw [← Module.End.mul_apply, ← hF, Module.End.mul_apply]

variable (halt : ∀ v, B v v = 0) (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
  (hbal : ∀ (g : ι₀) (x y : baseChangedTateModule p T), B (endomorphismBaseChange p T (A g) x) y = B x (endomorphismBaseChange p T (A g) y))

include hF halt hbal in
private theorem B_F_coe_b0_F_b1 (x : tateEndomorphismAlgebra p T A) :
    B (F ((x : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0))) (F (b 1)) =
      lam A B b (x * detF A b F) := by
  have h0 := expand A b (F (b 0))
  have h1 := expand A b (F (b 1))
  have e : (x : Module.End ℚ_[p] (baseChangedTateModule p T)) (F (b 1))
      = ((x * b.repr (F (b 1)) 0 : tateEndomorphismAlgebra p T A) : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)
        + ((x * b.repr (F (b 1)) 1 : tateEndomorphismAlgebra p T A) : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1) := by
    conv_lhs => rw [h1]
    rw [map_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Module.End.mul_apply,
      Module.End.mul_apply]
  rw [F_coe_apply A F hF, bal_R A B hbal x.2, e]
  conv_lhs => rw [h0]
  rw [B_comb A B b halt hbal, det_smul_identity (tateEndomorphismAlgebra p T A)]
  rfl

variable (Dr : tateEndomorphismAlgebra p T A) (ℓ : ℕ)
  (hsim : ∀ x y : baseChangedTateModule p T,
    B ((Dr : Module.End ℚ_[p] (baseChangedTateModule p T)) (F x)) (F y) = (ℓ : ℚ_[p]) * B x y)

private noncomputable def rObs : tateEndomorphismAlgebra p T A := Dr * detF A b F - ℓ

include hF halt hbal hsim in
private theorem lam_rObs_mul (s : tateEndomorphismAlgebra p T A) : lam A B b (rObs A b F Dr ℓ * s) = 0 := by
  have h := hsim ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)) (b 1)
  have hl : B ((Dr : Module.End ℚ_[p] (baseChangedTateModule p T))
      (F ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)))) (F (b 1))
      = lam A B b (Dr * s * detF A b F) := by
    have e : (Dr : Module.End ℚ_[p] (baseChangedTateModule p T)) (F ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)))
        = F (((Dr * s : tateEndomorphismAlgebra p T A) : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)) := by
      rw [← F_coe_apply A F hF, Subalgebra.coe_mul, Module.End.mul_apply]
    rw [e, B_F_coe_b0_F_b1 A B b F hF halt hbal]
  have hr' : (ℓ : ℚ_[p]) * B ((s : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0)) (b 1)
      = lam A B b (ℓ * s) := by
    rw [lam_natCast_mul, bal_R A B hbal s.2]; rfl
  rw [hl, hr'] at h
  have h2 : lam A B b (Dr * s * detF A b F - ℓ * s) = 0 := by rw [lam_sub, h, sub_self]
  rw [rObs, sub_mul_right_comm (tateEndomorphismAlgebra p T A) Dr (detF A b F) s ℓ, h2]

include hF halt hnd hbal hsim in
private theorem rObs_b1 : (rObs A b F Dr ℓ : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 1) = 0 := by
  refine hnd _ fun w => ?_
  have hw := expand A b w
  conv_lhs => rw [hw]
  rw [map_add, B_coe_b1_b0 A B b halt hbal, B_coe_same A B b halt hbal,
    lam_rObs_mul A B b F hF halt hbal Dr ℓ hsim, neg_zero, add_zero]

include hF halt hnd hbal hsim in
private theorem rObs_b0 : (rObs A b F Dr ℓ : Module.End ℚ_[p] (baseChangedTateModule p T)) (b 0) = 0 := by
  refine hnd _ fun w => ?_
  have hw := expand A b w
  conv_lhs => rw [hw]
  rw [map_add, B_coe_same A B b halt hbal, B_coe_b0_b1 A B b hbal,
    lam_rObs_mul A B b F hF halt hbal Dr ℓ hsim, add_zero]

include hF halt hnd hbal hsim in
private theorem coe_rObs : (rObs A b F Dr ℓ : Module.End ℚ_[p] (baseChangedTateModule p T)) = 0 := by
  refine LinearMap.ext fun v => ?_
  set r := rObs A b F Dr ℓ
  have hv := expand A b v
  have hc0 : (r : Module.End ℚ_[p] (baseChangedTateModule p T)) * (b.repr v 0 : Module.End ℚ_[p] (baseChangedTateModule p T))
      = (b.repr v 0 : Module.End ℚ_[p] (baseChangedTateModule p T)) * r :=
    congrArg Subtype.val (mul_comm_R A r (b.repr v 0))
  have hc1 : (r : Module.End ℚ_[p] (baseChangedTateModule p T)) * (b.repr v 1 : Module.End ℚ_[p] (baseChangedTateModule p T))
      = (b.repr v 1 : Module.End ℚ_[p] (baseChangedTateModule p T)) * r :=
    congrArg Subtype.val (mul_comm_R A r (b.repr v 1))
  rw [hv, map_add, ← Module.End.mul_apply, hc0, Module.End.mul_apply,
    rObs_b0 A B b F hF halt hnd hbal Dr ℓ hsim, map_zero, zero_add, ← Module.End.mul_apply, hc1,
    Module.End.mul_apply, rObs_b1 A B b F hF halt hnd hbal Dr ℓ hsim, map_zero,
    LinearMap.zero_apply]

include hF halt hnd hbal hsim in
private theorem coe_mul_detF :
    (Dr : Module.End ℚ_[p] (baseChangedTateModule p T)) * (detF A b F : Module.End ℚ_[p] (baseChangedTateModule p T))
      = (ℓ : Module.End ℚ_[p] (baseChangedTateModule p T)) := by
  have h := coe_rObs A B b F hF halt hnd hbal Dr ℓ hsim
  rw [rObs, Subalgebra.coe_sub, Subalgebra.coe_mul, sub_eq_zero] at h
  rw [h]
  exact map_natCast (tateEndomorphismAlgebra p T A).val ℓ

end Opaque

private theorem main [IsMulCommutative (tateEndomorphismAlgebra p T A)]
    (halt : ∀ v, B v v = 0) (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hbal : ∀ (g : ι₀) (x y : baseChangedTateModule p T), B (endomorphismBaseChange p T (A g) x) y = B x (endomorphismBaseChange p T (A g) y))
    (hφ : ∀ (g : ι₀) (x : T), φ (A g x) = A g (φ x))
    (g₀ : ι₀) (ℓ : ℕ)
    (hsim : ∀ x y : baseChangedTateModule p T,
      B (endomorphismBaseChange p T (A g₀) (endomorphismBaseChange p T φ x)) (endomorphismBaseChange p T φ y) = (ℓ : ℚ_[p]) * B x y) :
    (A g₀).baseChange ℚ_[p] *
        ((b.repr (φ.baseChange ℚ_[p] (b 0)) 0 * b.repr (φ.baseChange ℚ_[p] (b 1)) 1
            - b.repr (φ.baseChange ℚ_[p] (b 1)) 0 * b.repr (φ.baseChange ℚ_[p] (b 0)) 1 : tateEndomorphismAlgebra p T A) :
          Module.End ℚ_[p] (baseChangedTateModule p T))
      = (ℓ : Module.End ℚ_[p] (baseChangedTateModule p T)) := by
  have hDr : ((⟨endomorphismBaseChange p T (A g₀), bc_mem_R A g₀⟩ : tateEndomorphismAlgebra p T A) : Module.End ℚ_[p] (baseChangedTateModule p T))
      = (A g₀).baseChange ℚ_[p] := rfl
  rw [← hDr]
  exact coe_mul_detF A B b (endomorphismBaseChange p T φ) (fun r => commute_bc A φ hφ r.2) halt hnd hbal
    ⟨endomorphismBaseChange p T (A g₀), bc_mem_R A g₀⟩ ℓ hsim

end WeilDetPkg

namespace WeilDetJH

variable (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (S : Finset ℕ)

omit [Fact p.Prime] in
private theorem genOpH_comm (g g' : CohCarrier.Gen M (↑S : Set ℕ)) (P : JH M H) :
    genOpH M H (↑S : Set ℕ) g (genOpH M H (↑S : Set ℕ) g' P)
      = genOpH M H (↑S : Set ℕ) g' (genOpH M H (↑S : Set ℕ) g P) := by
  cases g with
  | T ℓ hℓ hℓS hℓM =>
    have := Fact.mk hℓ
    cases g' with
    | T ℓ' hℓ' hℓ'S hℓ'M =>
      have := Fact.mk hℓ'
      exact heckeOperatorHAlong_comm M H ℓ ℓ' P
    | U q hq hqM =>
      have := Fact.mk hq
      exact heckeOperatorHAlong_comm M H ℓ q P
    | dia d => exact heckeOperatorHAlong_diamondHBar_comm M H ℓ d P
  | U q hq hqM =>
    have := Fact.mk hq
    cases g' with
    | T ℓ' hℓ' hℓ'S hℓ'M =>
      have := Fact.mk hℓ'
      exact heckeOperatorHAlong_comm M H q ℓ' P
    | U q' hq' hq'M =>
      have := Fact.mk hq'
      exact heckeOperatorHAlong_comm M H q q' P
    | dia d => exact heckeOperatorHAlong_diamondHBar_comm M H q d P
  | dia d =>
    cases g' with
    | T ℓ' hℓ' hℓ'S hℓ'M =>
      have := Fact.mk hℓ'
      exact (heckeOperatorHAlong_diamondHBar_comm M H ℓ' d P).symm
    | U q' hq' hq'M =>
      have := Fact.mk hq'
      exact (heckeOperatorHAlong_diamondHBar_comm M H q' d P).symm
    | dia d' =>
      show diamondHBar M H d (diamondHBar M H d' P) =
        diamondHBar M H d' (diamondHBar M H d P)
      rw [← diamondHBar_mul, ← diamondHBar_mul, mul_comm]

private theorem tateGenOpH_comm (g g' : CohCarrier.Gen M (↑S : Set ℕ))
    (x : TateModule p (JH M H)) :
    tateGenOpH M H (↑S : Set ℕ) p g (tateGenOpH M H (↑S : Set ℕ) p g' x)
      = tateGenOpH M H (↑S : Set ℕ) p g' (tateGenOpH M H (↑S : Set ℕ) p g x) :=
  Subtype.ext (funext fun n => genOpH_comm M H S g g' ((x : ℕ → JH M H) n))

private theorem galois_tateGenOpH_comm (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (g : CohCarrier.Gen M (↑S : Set ℕ)) (x : TateModule p (JH M H)) :
    JH.tateGaloisRep M H p σ (tateGenOpH M H (↑S : Set ℕ) p g x)
      = tateGenOpH M H (↑S : Set ℕ) p g (JH.tateGaloisRep M H p σ x) :=
  Subtype.ext (funext fun n =>
    galois_smul_genOpH_comm M H (↑S : Set ℕ) σ g ((x : ℕ → JH M H) n))

end WeilDetJH

end DiamondMulCoordDet

open DiamondMulCoordDet in
/-- **The diamond times the Frobenius determinant identity.** For a basis `b` of the
rational Tate module of `J_H(M)` over the adjoined Hecke algebra, the diamond
operator `D_ℓ` (at a prime `ℓ ∤ M p`) multiplied by the determinant of the Galois
Frobenius matrix in the basis equals the scalar `ℓ`.

This is the pin's
`ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH`. -/
theorem diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH
    (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (S : Finset ℕ)
    (hin : ModularCurve.HeckeDiamondInputsHAll M H)
    (b : Module.Basis (Fin 2)
      ↥(Algebra.adjoin ℚ_[p] (Set.range fun g : CohCarrier.Gen M (↑S : Set ℕ) =>
          (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p g).baseChange ℚ_[p]))
      (TensorProduct ℤ_[p] ℚ_[p] (TateModule p (ModularCurve.JH M H))))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ (↑S : Set ℕ)) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) :
    (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p (CohCarrier.Gen.dia
        (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))).baseChange ℚ_[p] *
      (↑((b.repr ((ModularCurve.JH.tateGaloisRep M H p σ).baseChange ℚ_[p] (b 0))) 0 *
            (b.repr ((ModularCurve.JH.tateGaloisRep M H p σ).baseChange ℚ_[p] (b 1))) 1 -
          (b.repr ((ModularCurve.JH.tateGaloisRep M H p σ).baseChange ℚ_[p] (b 1))) 0 *
            (b.repr ((ModularCurve.JH.tateGaloisRep M H p σ).baseChange ℚ_[p] (b 0))) 1) :
        Module.End ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] (TateModule p (ModularCurve.JH M H)))) =
      (ℓ : Module.End ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] (TateModule p (ModularCurve.JH M H)))) := by
  have _hS : ℓ ∉ (↑S : Set ℕ) := hℓS
  refine (ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH
    M p H hin).elim fun B hB => ?_
  obtain ⟨hT, hD, halt, hnd, hsim⟩ := hB
  have hcommR : IsMulCommutative (DiamondMulCoordDet.WeilDetPkg.tateEndomorphismAlgebra p
      (TateModule p (ModularCurve.JH M H))
      (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p)) :=
    DiamondMulCoordDet.WeilDetPkg.isMulCommutative_R _
      (DiamondMulCoordDet.WeilDetJH.tateGenOpH_comm M p H S)
  have hbal : ∀ (g : CohCarrier.Gen M (↑S : Set ℕ))
      (x y : TensorProduct ℤ_[p] ℚ_[p] (TateModule p (ModularCurve.JH M H))),
      B (DiamondMulCoordDet.WeilDetPkg.endomorphismBaseChange p _
          (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p g) x) y
        = B x (DiamondMulCoordDet.WeilDetPkg.endomorphismBaseChange p _
          (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p g) y) := by
    intro g x y
    cases g with
    | T ℓ' hℓ' hℓ'S hℓ'M => exact hT ℓ' hℓ' x y
    | U q hq hqM => exact hT q hq x y
    | dia d => exact hD d x y
  have hφ : ∀ (g : CohCarrier.Gen M (↑S : Set ℕ)) (x : TateModule p (ModularCurve.JH M H)),
      ModularCurve.JH.tateGaloisRep M H p σ
          (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p g x)
        = ModularCurve.tateGenOpH M H (↑S : Set ℕ) p g
            (ModularCurve.JH.tateGaloisRep M H p σ x) :=
    fun g x => DiamondMulCoordDet.WeilDetJH.galois_tateGenOpH_comm M p H S σ g x
  have hsim' := hsim ℓ hℓ hℓM hℓp A hA σ hσ
  have hmain := @DiamondMulCoordDet.WeilDetPkg.main p _
    (TateModule p (ModularCurve.JH M H)) _ _
    (CohCarrier.Gen M (↑S : Set ℕ)) (ModularCurve.tateGenOpH M H (↑S : Set ℕ) p)
    (ModularCurve.JH.tateGaloisRep M H p σ) B b hcommR halt hnd hbal hφ
    (CohCarrier.Gen.dia (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
    ℓ hsim'
  exact hmain

end ModularCurve

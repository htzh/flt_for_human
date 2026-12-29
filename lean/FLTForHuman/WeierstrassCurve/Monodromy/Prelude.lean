/-
  Shared prelude for the transcendental-`j` monodromy rows: rigidity of a
  variable change fixing an elliptic curve with transcendental `j`, the
  variable-change point equivalence, cardinality transport for torsion, the
  point map along a field homomorphism, and rational-function field generation
  helpers.

  Transcribed from the pinned FLT `aa2d8b3` shared prelude of
  `P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean`
  and the matching `P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j.lean`.
  These two pin files copy the same prelude, written once here.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j.lean>

  spec-pin: P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_WeierstrassCurve_exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j.lean
-/
module

public import FLTForHuman.ModularCurve.TateCurve.PrimitiveRootPrelude
public import FLTForHuman.WeierstrassCurve.Velu.VariableChangePoint
public import FLTForHuman.Elliptic.TorsionZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine ModularCurve.PrimitiveRoot

namespace WeierstrassCurve.Monodromy

universe u v w

theorem u_sq_eq_one_and_r_eq_zero_of_smul_eq {F : Type u} [Field F] (A : VariableChange F)
    (W : WeierstrassCurve F) (h : A • W = W) (hc₄ : W.c₄ ≠ 0) (hc₆ : W.c₆ ≠ 0) :
    ((A.u : F)) ^ 2 = 1 ∧ A.r = 0 := by
  have h4 : (A • W).c₄ = W.c₄ := by rw [h]
  have h6 : (A • W).c₆ = W.c₆ := by rw [h]
  rw [variableChange_c₄] at h4
  rw [variableChange_c₆] at h6
  have hu4 : ((A.u⁻¹ : Fˣ) : F) ^ 4 = 1 := by
    have := mul_right_cancel₀ hc₄ (h4.trans (one_mul _).symm)
    exact this
  have hu6 : ((A.u⁻¹ : Fˣ) : F) ^ 6 = 1 := by
    have := mul_right_cancel₀ hc₆ (h6.trans (one_mul _).symm)
    exact this
  have hv2 : ((A.u⁻¹ : Fˣ) : F) ^ 2 = 1 := by
    have hne : ((A.u⁻¹ : Fˣ) : F) ^ 4 ≠ 0 := by rw [hu4]; exact one_ne_zero
    have : ((A.u⁻¹ : Fˣ) : F) ^ 4 * ((A.u⁻¹ : Fˣ) : F) ^ 2 = ((A.u⁻¹ : Fˣ) : F) ^ 4 * 1 := by
      rw [← pow_add, mul_one]; exact hu6.trans hu4.symm
    exact mul_left_cancel₀ hne this
  have hu2 : ((A.u : F)) ^ 2 = 1 := by
    have hmul : ((A.u : F)) * ((A.u⁻¹ : Fˣ) : F) = 1 := by
      rw [Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ A.u.ne_zero
    calc ((A.u : F)) ^ 2 = ((A.u : F)) ^ 2 * (((A.u⁻¹ : Fˣ) : F) ^ 2) := by rw [hv2, mul_one]
      _ = (((A.u : F)) * ((A.u⁻¹ : Fˣ) : F)) ^ 2 := by ring
      _ = 1 := by rw [hmul, one_pow]
  refine ⟨hu2, ?_⟩
  have h2 : (A • W).b₂ = W.b₂ := by rw [h]
  have h4' : (A • W).b₄ = W.b₄ := by rw [h]
  rw [variableChange_b₂, hv2, one_mul] at h2
  rw [variableChange_b₄] at h4'
  have hv4 : ((A.u⁻¹ : Fˣ) : F) ^ 4 = 1 := hu4
  rw [hv4, one_mul] at h4'
  have e1 : 12 * A.r = 0 := by linear_combination h2
  have e2 : A.r * W.b₂ + 6 * A.r ^ 2 = 0 := by linear_combination h4'
  have e3 : A.r * W.c₄ = 0 := by
    have hc : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [hc]
    linear_combination (W.b₂ - 6 * A.r) * e2 + (3 * A.r ^ 2 - 2 * W.b₄) * e1
  rcases mul_eq_zero.1 e3 with h0 | h0
  · exact h0
  · exact absurd h0 hc₄

theorem exists_pointEquiv_of_smul_eq {F : Type u} [Field F] [DecidableEq F] (C : VariableChange F)
    (W V : WeierstrassCurve F) (h : C • W = V) :
    ∃ e : V.toAffine.Point ≃+ W.toAffine.Point,
      ∀ (x y : F) (hxy : V.toAffine.Nonsingular x y),
        ∃ h' : W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t),
          e (.some x y hxy) = .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) h' := by
  subst h
  let e₀ : (C • W).toAffine.Point ≃ W.toAffine.Point := Point.variableChangeEquiv C W
  have hinv : ∀ P Q : W.toAffine.Point, e₀.symm (P + Q) = e₀.symm P + e₀.symm Q :=
    fun P Q => Point.vcInvFun_add C W P Q
  let eI : W.toAffine.Point ≃+ (C • W).toAffine.Point := AddEquiv.mk' e₀.symm hinv
  refine ⟨eI.symm, fun x y hxy => ?_⟩
  refine ⟨(nonsingular_variableChange_iff x y).mp hxy, ?_⟩
  show e₀ (.some x y hxy) = _
  rfl

theorem exists_eq_of_nsmul_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Injective f) (N : ℕ) [NeZero N]
    (hA : Nat.card {P : A // N • P = 0} = N ^ 2) (hB : Nat.card {Q : B // N • Q = 0} = N ^ 2)
    (Q : B) (hQ : N • Q = 0) : ∃ P : A, N • P = 0 ∧ f P = Q := by
  have : Finite {Q : B // N • Q = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hB]; exact pow_ne_zero 2 (NeZero.ne N))
  let g : {P : A // N • P = 0} → {Q : B // N • Q = 0} := fun P =>
    ⟨f P.1, by rw [← map_nsmul, P.2, map_zero]⟩
  have hg : Function.Injective g := fun P P' h => Subtype.ext (hf (congrArg Subtype.val h))
  have hbij := hg.bijective_of_nat_card_le (by rw [hA, hB])
  obtain ⟨P, hP⟩ := hbij.2 ⟨Q, hQ⟩
  exact ⟨P.1, P.2, congrArg Subtype.val hP⟩

theorem natCard_torsion_of_isAlgClosed {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [DecidableEq Ω] (E : WeierstrassCurve k) [E.IsElliptic] (N : ℕ) [NeZero N]
    (hN : (N : Ω) ≠ 0) :
    Nat.card {Q : (E.baseChange Ω).toAffine.Point // N • Q = 0} = N ^ 2 := by
  obtain ⟨e⟩ := E.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed (K := Ω) hN
  have h1 : Nat.card (Submodule.torsionBy ℤ (E.baseChange Ω).toAffine.Point N) = N ^ 2 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  rw [← h1]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun Q => ?_)
  rw [Submodule.mem_torsionBy_iff]
  change N • Q = 0 ↔ ((N : ℤ)) • Q = 0
  rw [natCast_zsmul]

theorem forall_eq_or_forall_eq_neg {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f g : A →+ B) (h : ∀ a, f a = g a ∨ f a = -g a) :
    (∀ a, f a = g a) ∨ (∀ a, f a = -g a) := by
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
  have ha' : f a = -g a := (h a).resolve_left ha
  have hb' : f b = g b := (h b).resolve_right hb
  rcases h (a + b) with hab | hab
  · apply ha
    have : f a = f (a + b) - f b := by rw [map_add, add_sub_cancel_right]
    rw [this, hab, hb', map_add, add_sub_cancel_right]
  · apply hb
    have : f b = f (a + b) - f a := by rw [map_add, add_sub_cancel_left]
    rw [this, hab, ha', map_add, neg_add, sub_neg_eq_add, neg_add_cancel_comm]

section MapPt

variable {R : Type u} {S : Type v} [Field R] [Field S] [DecidableEq R] [DecidableEq S]

theorem mapPt_zero (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) : mapPt W₀ W₁ f hf hW 0 = 0 := rfl

theorem mapPt_some (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) (x y : R) (h : W₀.toAffine.Nonsingular x y) :
    ∃ h', mapPt W₀ W₁ f hf hW (.some x y h) = .some (f x) (f y) h' := ⟨_, rfl⟩

theorem mapPt_injective (W₀ : WeierstrassCurve R) (W₁ : WeierstrassCurve S) (f : R →+* S)
    (hf : Function.Injective f) (hW : W₀.map f = W₁) : Function.Injective (mapPt W₀ W₁ f hf hW) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · obtain ⟨hx, hy⟩ := Point.some.inj h
    have hx' := hf hx
    have hy' := hf hy
    subst hx' hy'
    rfl

end MapPt

theorem ne_of_transcendental {R A : Type*} [Field R] [Field A] [Algebra R A] {a : A}
    (ha : Transcendental R a) (n : ℕ) : a ≠ (n : A) := by
  intro h
  apply ha
  rw [h, show ((n : A)) = algebraMap R A n by simp]
  exact isAlgebraic_algebraMap _

theorem c₄_ne_zero_of_transcendental_j {A : Type*} [Field A] {R : Type*} [Field R] [Algebra R A]
    (W : WeierstrassCurve A) [W.IsElliptic] (hW : Transcendental R W.j) : W.c₄ ≠ 0 := by
  intro h
  have : W.j = 0 := W.j_eq_zero h
  exact ne_of_transcendental hW 0 (by rw [this, Nat.cast_zero])

theorem c₆_ne_zero_of_transcendental_j {A : Type*} [Field A] {R : Type*} [Field R] [Algebra R A]
    (W : WeierstrassCurve A) [W.IsElliptic] (hW : Transcendental R W.j) : W.c₆ ≠ 0 := by
  intro h
  have hrel := W.c_relation
  rw [h, zero_pow two_ne_zero, sub_zero] at hrel
  have : W.j = 1728 := by
    rw [WeierstrassCurve.j, ← hrel, ← W.coe_Δ', mul_left_comm, Units.inv_mul, mul_one]
  exact ne_of_transcendental hW 1728 (by rw [this]; norm_num)

theorem transcendental_of_algHom {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Injective f) {x : A} (hx : Transcendental K x) :
    Transcendental K (f x) := by
  intro halg
  apply hx
  obtain ⟨p, hp0, hp⟩ := halg
  refine ⟨p, hp0, hf ?_⟩
  rw [← Polynomial.aeval_algHom_apply, hp, map_zero]

section RatFunc

variable (K : Type u) [Field K] {k : Type v} [Field k] [Algebra K k]

theorem exists_algEquiv_ratFunc {x : k} (hx : Transcendental K x)
    (hgen : IntermediateField.adjoin K ({x} : Set k) = ⊤) :
    ∃ φ : RatFunc K ≃ₐ[K] k, φ (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = x := by
  have hinj : Function.Injective (Polynomial.aeval (R := K) x) := transcendental_iff_injective.mp hx
  have hφ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.aeval (R := K) x) (nonZeroDivisors k) := by
    intro p hp
    rw [Submonoid.mem_comap]
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have : p = 0 := hinj (by rw [h0, map_zero])
    exact nonZeroDivisors.ne_zero hp this
  set ψ : RatFunc K →ₐ[K] k := RatFunc.liftAlgHom (Polynomial.aeval x) hφ with hψ
  have hψX : ψ (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = x := by
    have h := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (R := K) x) hφ Polynomial.X 1
    rw [map_one, div_one, map_one, div_one, Polynomial.aeval_X] at h
    exact h
  have hsurj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ (⊤ : IntermediateField K k) := IntermediateField.mem_top
    rw [← hgen] at hy
    have hle : IntermediateField.adjoin K ({x} : Set k) ≤ ψ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact AlgHom.mem_fieldRange.mpr ⟨_, hψX⟩
    exact AlgHom.mem_fieldRange.mp (hle hy)
  exact ⟨AlgEquiv.ofBijective ψ ⟨ψ.toRingHom.injective, hsurj⟩, hψX⟩

theorem exists_algHom_ratFunc {F : Type*} [Field F] [Algebra K F] {y : F} (hy : Transcendental K y) :
    ∃ ψ : RatFunc K →ₐ[K] F, ψ (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = y := by
  have hinj : Function.Injective (Polynomial.aeval (R := K) y) := transcendental_iff_injective.mp hy
  have hφ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.aeval (R := K) y) (nonZeroDivisors F) := by
    intro p hp
    rw [Submonoid.mem_comap]
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have : p = 0 := hinj (by rw [h0, map_zero])
    exact nonZeroDivisors.ne_zero hp this
  refine ⟨RatFunc.liftAlgHom (Polynomial.aeval y) hφ, ?_⟩
  have h := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (R := K) y) hφ Polynomial.X 1
  rw [map_one, div_one, map_one, div_one, Polynomial.aeval_X] at h
  exact h

theorem algHom_ext_of_adjoin_eq_top {F : Type*} [Field F] [Algebra K F] {x : k}
    (hgen : IntermediateField.adjoin K ({x} : Set k) = ⊤) (f g : k →ₐ[K] F) (h : f x = g x) :
    f = g := by
  have hsub : ∀ z ∈ AlgHom.equalizer f g, z⁻¹ ∈ AlgHom.equalizer f g := by
    intro z hz
    rw [AlgHom.mem_equalizer] at hz ⊢
    rw [map_inv₀, map_inv₀, hz]
  let S : IntermediateField K k := (AlgHom.equalizer f g).toIntermediateField hsub
  have hx : x ∈ S := by
    show x ∈ AlgHom.equalizer f g
    rw [AlgHom.mem_equalizer]; exact h
  have hle : IntermediateField.adjoin K ({x} : Set k) ≤ S := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hx
  rw [hgen, top_le_iff] at hle
  apply AlgHom.ext
  intro z
  have hz : z ∈ S := by rw [hle]; exact IntermediateField.mem_top
  exact (AlgHom.mem_equalizer f g z).mp hz

end RatFunc

end WeierstrassCurve.Monodromy

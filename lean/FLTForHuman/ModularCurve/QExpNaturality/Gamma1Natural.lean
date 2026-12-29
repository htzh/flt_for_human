/-
  Naturality of the family of algebraic homomorphisms from the `q`-expansion
  function field at level `Γ₁(M)` to an algebraically closed extension `Ω/k`
  of a transcendental-`j` elliptic curve: the map from points of exact order
  `M` is compatible with the `Ω ≃ₐ[k] Ω`-action on points and respects
  negation.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean>

  spec-pin: Theorems/Thm_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.NaturalityPrelude
public import FLTForHuman.ModularCurve.QExpNaturality.Gamma1
public import FLTForHuman.WeierstrassCurve.Monodromy.TorsionOrbit
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open ModularCurve.QExpNaturality WeierstrassCurve.Monodromy
open scoped MatrixGroups

attribute [local instance] embAction clsAction ptAction

namespace ModularCurve

universe u v

theorem exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j
    (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0)
    (x : qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M))
    (hx : (x : LaurentSeries K) = jqModC K)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j)
    (hfull : Nat.card {P : (E.baseChange Ω).toAffine.Point // M • P = 0} = M ^ 2) :
    ∃ Ψ : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M} →
        {ψ : qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M) →ₐ[K] Ω // ψ x = algebraMap k Ω E.j},
      (∀ (σ : Ω ≃ₐ[k] Ω) (P P' : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M}),
        P'.1 = WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P.1 →
          ((Ψ P').1 : qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M) →ₐ[K] Ω) =
            ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp (Ψ P).1) ∧
      (∀ P P' : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M},
        P'.1 = -P.1 → Ψ P' = Ψ P) := by
  classical
  have _hfull := hfull

  let Ωb := AlgebraicClosure Ω
  let k₀ : IntermediateField K k := IntermediateField.adjoin K ({E.j} : Set k)
  have : IsScalarTower k₀ k Ωb := inferInstance
  have : IsScalarTower K k Ωb := inferInstance
  have : IsScalarTower K k₀ Ωb := inferInstance
  have : IsScalarTower k Ω Ωb := inferInstance
  have : IsScalarTower K Ω Ωb := inferInstance
  let Ω₀ : IntermediateField k₀ Ωb := algebraicClosure k₀ Ωb
  have : IsAlgClosure k₀ Ω₀ := inferInstance
  have : IsScalarTower K k₀ Ω₀ := inferInstance
  have : IsAlgClosed Ω₀ := IsAlgClosure.isAlgClosed k₀
  let t : k₀ := ⟨E.j, IntermediateField.mem_adjoin_simple_self K E.j⟩
  let E₀ : WeierstrassCurve k₀ := WeierstrassCurve.ofJ t
  have : E₀.IsElliptic := inferInstance
  have hE₀j : E₀.j = t := WeierstrassCurve.ofJ_j t
  have ht : algebraMap k₀ k t = E.j := rfl
  have hE₀ : Transcendental K E₀.j := by
    rw [hE₀j, ← transcendental_algebraMap_iff (algebraMap k₀ k).injective, ht]
    exact hE
  have hgen : IntermediateField.adjoin K ({E₀.j} : Set k₀) = ⊤ := by
    rw [hE₀j]
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  have hMk : (M : k) ≠ 0 := fun h =>
    hM ((algebraMap K k).injective (by rw [map_natCast, map_zero]; exact h))
  have hMΩ : (M : Ω) ≠ 0 := fun h =>
    hM ((algebraMap K Ω).injective (by rw [map_natCast, map_zero]; exact h))
  have hMΩb : (M : Ωb) ≠ 0 := fun h =>
    hM ((algebraMap K Ωb).injective (by rw [map_natCast, map_zero]; exact h))
  have hMΩ₀ : (M : Ω₀) ≠ 0 := fun h =>
    hM ((algebraMap K Ω₀).injective (by rw [map_natCast, map_zero]; exact h))

  obtain ⟨P₀, ψ₀, hP₀, hψ₀x, hstab⟩ :=
    ModularCurve.exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg K M hM x hx
      k₀ Ω₀ E₀ hE₀ hgen
  have htrans := WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j
    K M hM k₀ Ω₀ E₀ hE₀ hgen

  let ι₀ : Ω₀ →ₐ[k₀] Ωb := IntermediateField.val Ω₀
  have hι₀ : ∀ z : Ω₀, ι₀ z = (z : Ωb) := fun z => rfl
  let W : WeierstrassCurve Ωb := E₀.baseChange Ωb
  let ι₀p : (E₀.baseChange Ω₀).toAffine.Point →+ W.toAffine.Point := Point.map ι₀
  have hι₀p : Function.Injective ι₀p := Point.map_injective ι₀
  let V : WeierstrassCurve Ωb := E.baseChange Ωb
  let ι : Ω →ₐ[k] Ωb := IsScalarTower.toAlgHom k Ω Ωb
  have hιalg : ∀ z : Ω, ι z = algebraMap Ω Ωb z := fun z => rfl
  let ιp : (E.baseChange Ω).toAffine.Point →+ V.toAffine.Point := Point.map ι
  have hιp : Function.Injective ιp := Point.map_injective ι
  have : W.IsElliptic := show (E₀.map _).IsElliptic from inferInstance
  have : V.IsElliptic := show (E.map _).IsElliptic from inferInstance
  have hWj : W.j = algebraMap k Ωb E.j := by
    change (E₀.map (algebraMap k₀ Ωb)).j = _
    rw [WeierstrassCurve.map_j, hE₀j]
    rfl
  have hjWV : W.j = V.j := by
    rw [hWj]
    change _ = (E.map (algebraMap k Ωb)).j
    rw [WeierstrassCurve.map_j]
  have hWtr : Transcendental K W.j := by
    rw [hWj]
    exact (transcendental_algebraMap_iff (algebraMap k Ωb).injective).2 hE
  have hc₄ : W.c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j W hWtr
  have hc₆ : W.c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j W hWtr
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (E := W) (E' := V) hjWV
  obtain ⟨e, he⟩ := exists_pointEquiv_of_smul_eq C W V hC

  have hWmap : ∀ τ : Ωb ≃ₐ[k] Ωb, W.map ((τ.restrictScalars k₀ : Ωb ≃ₐ[k₀] Ωb) : Ωb →ₐ[k₀] Ωb) = W :=
    fun τ => WeierstrassCurve.map_baseChange E₀ _
  have hVmap : ∀ τ : Ωb ≃ₐ[k] Ωb, V.map (τ : Ωb →ₐ[k] Ωb) = V :=
    fun τ => WeierstrassCurve.map_baseChange E _
  have hfixC : ∀ τ : Ωb ≃ₐ[k] Ωb, τ ((C.u : Ωb) ^ 2) = (C.u : Ωb) ^ 2 ∧ τ C.r = C.r := by
    intro τ

    have h1 : (C.map (τ : Ωb →+* Ωb)) • W = V := by
      have := congrArg (fun X : WeierstrassCurve Ωb => X.map (τ : Ωb →+* Ωb)) hC
      rw [← WeierstrassCurve.map_variableChange] at this
      have hW' : W.map (τ : Ωb →+* Ωb) = W := hWmap τ
      have hV' : V.map (τ : Ωb →+* Ωb) = V := hVmap τ
      rw [hW', hV'] at this
      exact this

    have h2 : (C⁻¹ * C.map (τ : Ωb →+* Ωb)) • W = W := by
      rw [mul_smul, h1, ← hC, inv_smul_smul]
    obtain ⟨hu, hr⟩ := u_sq_eq_one_and_r_eq_zero_of_smul_eq _ W h2 hc₄ hc₆
    simp only [VariableChange.mul_def, VariableChange.inv_def, VariableChange.map, Units.val_mul,
      Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe] at hu hr
    have hu0 : (C.u : Ωb) ≠ 0 := C.u.ne_zero
    have hui : ((C.u⁻¹ : Ωbˣ) : Ωb) = (C.u : Ωb)⁻¹ := Units.val_inv_eq_inv_val C.u
    rw [hui] at hu hr
    rw [mul_pow, inv_pow, inv_mul_eq_one₀ (pow_ne_zero 2 hu0)] at hu

    have hτu : τ ((C.u : Ωb) ^ 2) = (C.u : Ωb) ^ 2 := by rw [map_pow]; exact hu.symm
    refine ⟨hτu, ?_⟩
    rw [← hu, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hu0), mul_one] at hr
    exact (neg_add_eq_zero.1 hr).symm

  have hres : ∀ τ : Ωb ≃ₐ[k] Ωb, ∃ τ₀ : Ω₀ ≃ₐ[k₀] Ω₀, ∀ z : Ω₀, ((τ₀ z : Ω₀) : Ωb) = τ z := by
    intro τ
    exact ⟨algebraicClosure.algEquivOfAlgEquiv (τ.restrictScalars k₀ : Ωb ≃ₐ[k₀] Ωb),
      fun z => rfl⟩

  let mW : (Ωb ≃ₐ[k] Ωb) → W.toAffine.Point →+ W.toAffine.Point := fun τ =>
    Point.map ((τ.restrictScalars k₀ : Ωb ≃ₐ[k₀] Ωb) : Ωb →ₐ[k₀] Ωb)
  let mV : (Ωb ≃ₐ[k] Ωb) → V.toAffine.Point →+ V.toAffine.Point := fun τ =>
    Point.map (τ : Ωb →ₐ[k] Ωb)

  have hmWι₀ : ∀ (τ : Ωb ≃ₐ[k] Ωb) (τ₀ : Ω₀ ≃ₐ[k₀] Ω₀),
      (∀ z : Ω₀, ((τ₀ z : Ω₀) : Ωb) = τ z) → ∀ Q : (E₀.baseChange Ω₀).toAffine.Point,
        mW τ (ι₀p Q) = ι₀p (Point.map (τ₀ : Ω₀ →ₐ[k₀] Ω₀) Q) := by
    intro τ τ₀ hτ₀ Q
    change Point.map _ (Point.map ι₀ Q) = Point.map ι₀ (Point.map _ Q)
    have hc : ((τ.restrictScalars k₀ : Ωb ≃ₐ[k₀] Ωb) : Ωb →ₐ[k₀] Ωb).comp ι₀ =
        ι₀.comp (τ₀ : Ω₀ →ₐ[k₀] Ω₀) := by
      ext z
      exact (hτ₀ z).symm
    rw [Point.map_map, Point.map_map, hc]

  have hsign : ∀ (τ : Ωb ≃ₐ[k] Ωb) (R : V.toAffine.Point),
      e (mV τ R) = mW τ (e R) ∨ e (mV τ R) = -(mW τ (e R)) := by
    intro τ R
    rcases R with (_ | ⟨xR, yR, hR⟩)
    · left
      change e (Point.map _ 0) = Point.map _ (e 0)
      rw [map_zero, map_zero, map_zero]
    · obtain ⟨hτu, hτr⟩ := hfixC τ
      have hmapV : ∀ (a b : Ωb) (hab : V.toAffine.Nonsingular a b),
          ∃ h', mV τ (.some a b hab) = .some (τ a) (τ b) h' := fun a b hab => ⟨_, rfl⟩
      have hmapW : ∀ (a b : Ωb) (hab : W.toAffine.Nonsingular a b),
          ∃ h', mW τ (.some a b hab) = .some (τ a) (τ b) h' := fun a b hab => ⟨_, rfl⟩
      obtain ⟨hR', hmap⟩ := hmapV xR yR hR
      obtain ⟨h₁, he₁⟩ := he (τ xR) (τ yR) hR'
      obtain ⟨h₂, he₂⟩ := he xR yR hR
      rw [hmap, he₁, he₂]
      obtain ⟨h₃, hmap'⟩ := hmapW ((C.u : Ωb) ^ 2 * xR + C.r)
          ((C.u : Ωb) ^ 3 * yR + (C.u : Ωb) ^ 2 * C.s * xR + C.t) h₂
      rw [hmap']
      apply Point.X_eq_iff.1
      rw [map_add, map_mul, hτu, hτr]

  have htorW : Nat.card {Q : W.toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := Ωb) E₀ M hMΩb
  have htor₀ : Nat.card {Q : (E₀.baseChange Ω₀).toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := Ω₀) E₀ M hMΩ₀
  have hhit : ∀ R : W.toAffine.Point, M • R = 0 →
      ∃ Q : (E₀.baseChange Ω₀).toAffine.Point, M • Q = 0 ∧ ι₀p Q = R :=
    exists_eq_of_nsmul_eq_zero ι₀p hι₀p M htor₀ htorW

  have hav : ∀ P : (E.baseChange Ω).toAffine.Point, M • P = 0 →
      ∃ Q : (E₀.baseChange Ω₀).toAffine.Point, ι₀p Q = e (ιp P) := by
    intro P hP
    obtain ⟨Q, -, hQ⟩ := hhit (e (ιp P)) (by rw [← map_nsmul, ← map_nsmul, hP, map_zero, map_zero])
    exact ⟨Q, hQ⟩
  let av : (E.baseChange Ω).toAffine.Point → (E₀.baseChange Ω₀).toAffine.Point := fun P =>
    if h : M • P = 0 then (hav P h).choose else 0
  have hav_spec : ∀ P : (E.baseChange Ω).toAffine.Point, M • P = 0 → ι₀p (av P) = e (ιp P) := by
    intro P hP
    unfold av
    rw [dite_eq_left hP]
    exact (hav P hP).choose_spec
  have hav_ord : ∀ P : (E.baseChange Ω).toAffine.Point, addOrderOf P = M → addOrderOf (av P) = M := by
    intro P hP
    have hP0 : M • P = 0 := by rw [← hP]; exact addOrderOf_nsmul_eq_zero P
    have h1 := addOrderOf_injective ι₀p hι₀p (av P)
    rw [hav_spec P hP0, AddEquiv.addOrderOf_eq e, addOrderOf_injective ιp hιp, hP] at h1
    exact h1.symm

  have hav_nat : ∀ (τ : Ωb ≃ₐ[k] Ωb) (τ₀ : Ω₀ ≃ₐ[k₀] Ω₀),
      (∀ z : Ω₀, ((τ₀ z : Ω₀) : Ωb) = τ z) →
      ∀ P P₁ : (E.baseChange Ω).toAffine.Point, M • P = 0 → M • P₁ = 0 →
        ιp P₁ = mV τ (ιp P) →
          av P₁ = Point.map (τ₀ : Ω₀ →ₐ[k₀] Ω₀) (av P) ∨
            av P₁ = -(Point.map (τ₀ : Ω₀ →ₐ[k₀] Ω₀) (av P)) := by
    intro τ τ₀ hτ₀ P P₁ hP hP₁ hPP
    have h1 : ι₀p (av P₁) = e (mV τ (ιp P)) := by rw [hav_spec P₁ hP₁, hPP]
    rcases hsign τ (ιp P) with h2 | h2
    · left
      apply hι₀p
      rw [h1, h2, ← hav_spec P hP, hmWι₀ τ τ₀ hτ₀]
    · right
      apply hι₀p
      rw [h1, h2, ← hav_spec P hP, hmWι₀ τ τ₀ hτ₀, map_neg]

  let Φ := sprd (K := K) (k := k₀) (Ω := Ω₀) (E := E₀) P₀ ψ₀
  have hΦnat := fun {Q : (E₀.baseChange Ω₀).toAffine.Point} (hQ : addOrderOf Q = M) =>
    sprd_natural (K := K) P₀ ψ₀ hP₀ hstab htrans hQ
  have hΦneg := fun {Q : (E₀.baseChange Ω₀).toAffine.Point} (hQ : addOrderOf Q = M) =>
    sprd_neg (K := K) P₀ ψ₀ hP₀ hstab htrans hQ
  have hΦstab := fun {Q : (E₀.baseChange Ω₀).toAffine.Point} (hQ : addOrderOf Q = M) =>
    sprd_stab (K := K) P₀ ψ₀ hP₀ hstab htrans hQ
  have hΦx : ∀ {Q : (E₀.baseChange Ω₀).toAffine.Point}, addOrderOf Q = M →
      Φ Q x = algebraMap k₀ Ω₀ t := fun hQ =>
    sprd_apply_of_eq (K := K) P₀ ψ₀ hP₀ htrans hQ (by rw [hψ₀x, hE₀j])
  let ι₀K : Ω₀ →ₐ[K] Ωb := ι₀.restrictScalars K
  let Ψ' : (E.baseChange Ω).toAffine.Point →
      (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M) →ₐ[K] Ωb) := fun P => ι₀K.comp (Φ (av P))
  have hΨ'app : ∀ P f, Ψ' P f = ((Φ (av P) f : Ω₀) : Ωb) := fun P f => rfl

  have hΨ'nat : ∀ (τ : Ωb ≃ₐ[k] Ωb) (P P₁ : (E.baseChange Ω).toAffine.Point),
      addOrderOf P = M → addOrderOf P₁ = M → ιp P₁ = mV τ (ιp P) →
        ∀ f, Ψ' P₁ f = τ (Ψ' P f) := by
    intro τ P P₁ hP hP₁ hPP f
    obtain ⟨τ₀, hτ₀⟩ := hres τ
    have hP0 : M • P = 0 := by rw [← hP]; exact addOrderOf_nsmul_eq_zero P
    have hP10 : M • P₁ = 0 := by rw [← hP₁]; exact addOrderOf_nsmul_eq_zero P₁
    rw [hΨ'app, hΨ'app, ← hτ₀]
    congr 1
    have hordτ : addOrderOf (Point.map (τ₀ : Ω₀ →ₐ[k₀] Ω₀) (av P)) = M := by
      rw [addOrderOf_injective _ (Point.map_injective _), hav_ord P hP]
    rcases hav_nat τ τ₀ hτ₀ P P₁ hP0 hP10 hPP with h1 | h1
    · show Φ (av P₁) f = τ₀ (Φ (av P) f)
      rw [h1]
      exact hΦnat (hav_ord P hP) τ₀ f
    · show Φ (av P₁) f = τ₀ (Φ (av P) f)
      rw [h1, hΦneg hordτ]
      exact hΦnat (hav_ord P hP) τ₀ f

  have hfixΩ : ∀ (P : (E.baseChange Ω).toAffine.Point), addOrderOf P = M →
      ∀ (τ : Ωb ≃ₐ[Ω] Ωb) (f), τ (Ψ' P f) = Ψ' P f := by
    intro P hP τ f
    let τk : Ωb ≃ₐ[k] Ωb := τ.restrictScalars k
    have hιτ : ιp P = mV τk (ιp P) := by
      change Point.map ι P = Point.map _ (Point.map ι P)
      have hc : (τk : Ωb →ₐ[k] Ωb).comp ι = ι := by
        ext z
        exact τ.commutes z
      rw [Point.map_map, hc]
    exact (hΨ'nat τk P P hP hP hιτ f).symm

  let ιK : Ω →ₐ[K] Ωb := ι.restrictScalars K
  have hιK : ∀ z, ιK z = algebraMap Ω Ωb z := fun z => rfl
  have hιKinj : Function.Injective ιK := (algebraMap Ω Ωb).injective
  have hsepF := ModularCurve.isSeparable_adjoin_qExpFunctionFieldC_gamma1 K M x hx
  have hΨ'x : ∀ P : (E.baseChange Ω).toAffine.Point, addOrderOf P = M →
      Ψ' P x = ιK (algebraMap k Ω E.j) := by
    intro P hP
    rw [hΨ'app, hΦx (hav_ord P hP), hιK, ← IsScalarTower.algebraMap_apply]
    rfl
  have hsepΩ : ∀ (P : (E.baseChange Ω).toAffine.Point), addOrderOf P = M → ∀ f,
      ∃ p : Polynomial Ω, p.Separable ∧ (p.map (algebraMap Ω Ωb)).IsRoot (Ψ' P f) := by
    intro P hP f
    set Kx := IntermediateField.adjoin K
      ({x} : Set (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M))) with hKx
    have hsep : (minpoly Kx f).Separable := Algebra.IsSeparable.isSeparable Kx f

    let φ : Kx →+* Ωb := (Ψ' P).toRingHom.comp (algebraMap Kx _)
    have hφroot : ((minpoly Kx f).map φ).IsRoot (Ψ' P f) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]
      change Polynomial.eval₂ ((Ψ' P).toRingHom.comp (algebraMap Kx _)) ((Ψ' P).toRingHom f)
        (minpoly Kx f) = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

    have hφΩ : ∀ z : Kx, φ z ∈ Set.range (algebraMap Ω Ωb) := by
      let T : IntermediateField K (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) :=
        IntermediateField.comap (Ψ' P) ιK.fieldRange
      have hle : Kx ≤ T := by
        rw [hKx, IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        change (Ψ' P) x ∈ ιK.fieldRange
        rw [hΨ'x P hP]
        exact ⟨_, rfl⟩
      intro z
      have hz : (z : qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) ∈ T := hle z.2
      change (Ψ' P) z ∈ ιK.fieldRange at hz
      obtain ⟨w, hw⟩ := AlgHom.mem_fieldRange.1 hz
      exact ⟨w, hw⟩
    have hlift : (minpoly Kx f).map φ ∈ Polynomial.lifts (algebraMap Ω Ωb) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact hφΩ _
    obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).1 hlift
    refine ⟨p, ?_, ?_⟩
    · rw [← Polynomial.separable_map (algebraMap Ω Ωb), hp]
      exact hsep.map
    · rw [hp]; exact hφroot
  have hrange : ∀ (P : (E.baseChange Ω).toAffine.Point), addOrderOf P = M → ∀ f,
      Ψ' P f ∈ ιK.range := by
    intro P hP f
    obtain ⟨p, hpsep, hproot⟩ := hsepΩ P hP f
    obtain ⟨z, hz⟩ := mem_range_of_fixed (Ψ' P f) p hpsep hproot (fun τ => hfixΩ P hP τ f)
    exact ⟨z, hz⟩

  let eΩ : Ω ≃ₐ[K] ιK.range := AlgEquiv.ofInjective ιK hιKinj
  have heΩ : ∀ z : ιK.range, ιK (eΩ.symm z) = (z : Ωb) := fun z => by
    rw [← AlgEquiv.ofInjective_apply ιK hιKinj]; simp [eΩ]
  let Ψ₁ : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M} →
      (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M) →ₐ[K] Ω) := fun P =>
    (eΩ.symm : ιK.range →ₐ[K] Ω).comp ((Ψ' P.1).codRestrict ιK.range (hrange P.1 P.2))
  have hΨ₁ : ∀ (P : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M}) (f),
      ιK (Ψ₁ P f) = Ψ' P.1 f := by
    intro P f
    change ιK (eΩ.symm _) = _
    rw [heΩ]
    rfl
  have hΨ₁x : ∀ P : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M},
      Ψ₁ P x = algebraMap k Ω E.j := by
    intro P
    apply hιKinj
    rw [hΨ₁, hΨ'x P.1 P.2]
  refine ⟨fun P => ⟨Ψ₁ P, hΨ₁x P⟩, ?_, ?_⟩
  ·
    intro σ P P' hPP'
    apply AlgHom.ext
    intro f
    change Ψ₁ P' f = σ (Ψ₁ P f)
    apply hιKinj
    let σM : Ωb ≃+* Ωb := IsAlgClosure.equivOfEquiv Ωb Ωb (σ : Ω ≃+* Ω)
    have hσM : ∀ y : Ω, σM (algebraMap Ω Ωb y) = algebraMap Ω Ωb (σ y) := fun y =>
      IsAlgClosure.equivOfEquiv_algebraMap Ωb Ωb (σ : Ω ≃+* Ω) y
    let σb : Ωb ≃ₐ[k] Ωb := AlgEquiv.ofRingEquiv (f := σM) fun c => by
      rw [IsScalarTower.algebraMap_apply k Ω Ωb, hσM, AlgEquiv.commutes]
    have hσb : ∀ y : Ω, σb (ιK y) = ιK (σ y) := hσM
    have hιτ : ιp P'.1 = mV σb (ιp P.1) := by
      change Point.map ι P'.1 = Point.map _ (Point.map ι P.1)
      have hc : ι.comp (σ : Ω →ₐ[k] Ω) = (σb : Ωb →ₐ[k] Ωb).comp ι := by
        ext z
        exact (hσb z).symm
      rw [hPP', Point.map_map, Point.map_map, hc]
    rw [hΨ₁, ← hσb, hΨ₁, hΨ'nat σb P.1 P'.1 P.2 P'.2 hιτ f]
  ·
    intro P P' hPP'
    apply Subtype.ext
    apply AlgHom.ext
    intro f
    change Ψ₁ P' f = Ψ₁ P f
    apply hιKinj
    rw [hΨ₁, hΨ₁, hΨ'app, hΨ'app]
    have hP0 : M • P.1 = 0 := by
      have := addOrderOf_nsmul_eq_zero P.1
      rwa [P.2] at this
    have hP'0 : M • P'.1 = 0 := by
      have := addOrderOf_nsmul_eq_zero P'.1
      rwa [P'.2] at this
    have hneg : av P'.1 = -(av P.1) := by
      apply hι₀p
      rw [hav_spec P'.1 hP'0, map_neg, hav_spec P.1 hP0, hPP', map_neg, map_neg]
    rw [hneg, hΦneg (hav_ord P.1 P.2)]

end ModularCurve

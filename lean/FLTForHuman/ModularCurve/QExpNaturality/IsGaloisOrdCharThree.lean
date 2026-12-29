/-
  Existence of a finite Galois extension of the `Γ_H(M)` `q`-expansion function
  field over an algebraically closed field `K` of characteristic three (with
  `3 ∤ M`), together with a `K`-algebra map sending the distinguished point
  `x` with `q`-expansion `jqModC` to an element all of whose positive-order
  places have order dividing `6`:

  `ModularCurve.exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three`.

  The statement is transcribed from the pinned FLT `aa2d8b3` wrapper
  `Theorems/Thm_ModularCurve_exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three.lean`;
  the proof is transcribed from
  `P2M/Sol/S_ModularCurve_exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three.lean>

  Reused public port assets: the point-transport equivalence `castPt` and
  `QExpNaturality.castPt_eq_iff_heq` / `isIntegral_of_apply_eq` from the shared
  preludes, and the orbit-order helpers `addOrderOf_map_eq` / `addOrderOf_neg_eq`
  from `QExpNaturality/Descent.lean`.  The pin's global `attribute` walls and its
  `maxHeartbeats` / `synthInstance.maxHeartbeats` options are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.Gamma1Natural
public import FLTForHuman.ModularCurve.QExpNaturality.FibrePrelude
public import FLTForHuman.ModularCurve.QExpNaturality.Descent
public import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality
public import FLTForHuman.ModularCurve.Reduction.EquivariantTorsion
public import FLTForHuman.WeierstrassCurve.Torsion.NatCardStructure
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine ModularCurve AlgebraicCurve
open WeierstrassCurve.Automorphism ModularCurve.QExpNaturality
open scoped IntermediateField

namespace ModularCurve
namespace QExpNaturality
namespace OrdCharThree

section CastPt

variable {L : Type*} [Field L] [DecidableEq L]

theorem castPt_zero {W₁ W₂ : WeierstrassCurve L} (e : W₁ = W₂) : castPt e 0 = 0 := map_zero _

theorem castPt_some {W₁ W₂ : WeierstrassCurve L} (e : W₁ = W₂) {x y : L}
    (h : W₁.toAffine.Nonsingular x y) :
    castPt e (.some x y h) = .some x y (e ▸ h) := by
  subst e; rfl

omit [DecidableEq L] in
theorem some_eq_some {W : Affine L} {x₁ y₁ x₂ y₂ : L} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  subst hx hy; rfl

end CastPt

section E0

variable (K : Type*) [Field K] [CharP K 3]

omit [CharP K 3] in
def E₀ : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩

theorem three_eq_zero : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3

theorem two_ne_zero' : (2 : K) ≠ 0 := by
  have h : ((2 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K 3]; decide
  simpa using h

theorem one_ne_neg_one : (1 : K) ≠ -1 := by
  intro h
  apply two_ne_zero' K
  linear_combination h

omit [CharP K 3] in
theorem E₀_b₂ : (E₀ K).b₂ = 0 := by simp [E₀, WeierstrassCurve.b₂]

theorem E₀_Δ : (E₀ K).Δ = 1 := by
  have h3 := three_eq_zero K
  simp only [E₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination (21 : K) * h3

instance e0IsElliptic : (E₀ K).IsElliptic := ⟨by rw [E₀_Δ]; exact isUnit_one⟩

theorem E₀_j : (E₀ K).j = 0 := WeierstrassCurve.j_eq_zero_of_char_three (E₀ K) (E₀_b₂ K)

theorem stab_E₀ {γ : VariableChange K} (h : γ • E₀ K = E₀ K) :
    γ.s = 0 ∧ γ.t = 0 ∧ ((γ.u⁻¹ : Kˣ) : K) ^ 4 = 1 ∧ γ.r ^ 3 = γ.r := by
  have h2 := two_ne_zero' K
  have h3 := three_eq_zero K
  set v : K := ((γ.u⁻¹ : Kˣ) : K) with hv_def
  have hv : v ≠ 0 := (γ.u⁻¹).ne_zero
  have ha₁ : (γ • E₀ K).a₁ = (E₀ K).a₁ := by rw [h]
  have ha₃ : (γ • E₀ K).a₃ = (E₀ K).a₃ := by rw [h]
  have ha₄ : (γ • E₀ K).a₄ = (E₀ K).a₄ := by rw [h]
  have ha₆ : (γ • E₀ K).a₆ = (E₀ K).a₆ := by rw [h]
  simp only [variableChange_a₁, variableChange_a₃, variableChange_a₄, variableChange_a₆, E₀,
    ← hv_def] at ha₁ ha₃ ha₄ ha₆
  have hs : γ.s = 0 := by
    have h' : v * (2 * γ.s) = 0 := by linear_combination ha₁
    rcases mul_eq_zero.mp h' with h' | h'
    · exact absurd h' hv
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact absurd h' h2
      · exact h'
  have ht : γ.t = 0 := by
    have h' : v ^ 3 * (2 * γ.t) = 0 := by linear_combination ha₃
    rcases mul_eq_zero.mp h' with h' | h'
    · exact absurd (pow_eq_zero_iff (three_ne_zero) |>.mp h') hv
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact absurd h' h2
      · exact h'
  refine ⟨hs, ht, ?_, ?_⟩
  · linear_combination -ha₄ + (v ^ 4 * γ.r ^ 2) * h3 - (2 * v ^ 4 * γ.t) * hs
  · have h' : v ^ 6 * (γ.r ^ 3 - γ.r) = 0 := by
      linear_combination ha₆ + (v ^ 6 * γ.t) * ht
    rcases mul_eq_zero.mp h' with h' | h'
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h') hv
    · linear_combination h'

omit [CharP K 3] in
def negOne : VariableChange K := ⟨-1, 0, 0, 0⟩

omit [CharP K 3] in
theorem negOne_smul : negOne K • E₀ K = E₀ K := by
  ext <;> norm_num [negOne, E₀, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

omit [CharP K 3] in
theorem eq_neg_of_heq_vcInvFun [DecidableEq K] {γ : VariableChange K} (hγ : γ = negOne K)
    (Q R : (E₀ K).toAffine.Point) (h : HEq (Point.vcInvFun γ (E₀ K).toAffine Q) R) : R = -Q := by
  subst hγ
  have h' : castPt (negOne_smul K) (Point.vcInvFun (negOne K) (E₀ K).toAffine Q) = R :=
    (castPt_eq_iff_heq (negOne_smul K) _ _).mpr h
  rw [← h']
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact castPt_zero _
  · show castPt (negOne_smul K) (Point.some _ _ _) = _
    rw [castPt_some, Affine.Point.neg_some]
    exact some_eq_some (by simp [vcXInv, negOne]) (by norm_num [vcYInv, negOne, Affine.negY, E₀])

end E0

section AutHom

variable (K : Type*) [Field K] [CharP K 3]

omit [CharP K 3] in
abbrev S3 : Type _ := {x : K // x ^ 3 = x}

omit [CharP K 3] in
theorem cube_eq_self_iff (x : K) : x ^ 3 = x ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have : x * (x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (by linear_combination h'))
    · exact Or.inr (Or.inr (by linear_combination h'))
  · rintro (rfl | rfl | rfl) <;> ring

omit [CharP K 3] in
private instance S3.fintype [DecidableEq K] : Fintype (S3 K) :=
  Fintype.subtype ({0, 1, -1} : Finset K) (fun x => by simp [cube_eq_self_iff])

theorem natCard_S3 : Nat.card (S3 K) = 3 := by
  classical
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h0m : (0 : K) ≠ -1 := (neg_ne_zero.mpr (one_ne_zero (α := K))).symm
  have h1m : (1 : K) ≠ -1 := one_ne_neg_one K
  rw [Nat.card_eq_fintype_card,
    Fintype.card_of_subtype ({0, 1, -1} : Finset K) (fun x => by simp [cube_eq_self_iff]),
    Finset.card_insert_of_notMem (by simp [h01, h0m]),
    Finset.card_insert_of_notMem (by simp [h1m]), Finset.card_singleton]

theorem natCard_perm_S3 : Nat.card (Equiv.Perm (S3 K)) = 6 := by
  classical
  have h := natCard_S3 K
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, h]
  rfl

variable {K}

theorem cube_sub {a b : K} : (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  linear_combination (-(a ^ 2 * b) + a * b ^ 2) * three_eq_zero K

theorem cube_add {a b : K} : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * three_eq_zero K

theorem cube_affine {v r x : K} (hv : v ^ 4 = 1) (hr : r ^ 3 = r) (hx : x ^ 3 = x) :
    (v ^ 2 * (x - r)) ^ 3 = v ^ 2 * (x - r) := by
  rw [mul_pow, cube_sub, hx, hr]
  linear_combination (v ^ 2 * (x - r)) * hv

theorem cube_affine' {u r x : K} (hu : u ^ 4 = 1) (hr : r ^ 3 = r) (hx : x ^ 3 = x) :
    (u ^ 2 * x + r) ^ 3 = u ^ 2 * x + r := by
  rw [cube_add, mul_pow, hx, hr]
  linear_combination (u ^ 2 * x) * hu

theorem u_pow_four {γ : VariableChange K} (h : γ • E₀ K = E₀ K) : ((γ.u : Kˣ) : K) ^ 4 = 1 := by
  have hv := (stab_E₀ K h).2.2.1
  rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at hv
  exact hv

def autPerm (γ : VariableChange K) (h : γ • E₀ K = E₀ K) : Equiv.Perm (S3 K) where
  toFun x := ⟨((γ.u⁻¹ : Kˣ) : K) ^ 2 * (x.1 - γ.r),
    cube_affine (stab_E₀ K h).2.2.1 (stab_E₀ K h).2.2.2 x.2⟩
  invFun x := ⟨((γ.u : Kˣ) : K) ^ 2 * x.1 + γ.r, cube_affine' (u_pow_four h) (stab_E₀ K h).2.2.2 x.2⟩
  left_inv x := by
    apply Subtype.ext
    have hu : ((γ.u : Kˣ) : K) ≠ 0 := γ.u.ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  right_inv x := by
    apply Subtype.ext
    have hu : ((γ.u : Kˣ) : K) ≠ 0 := γ.u.ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring

theorem autPerm_apply_val (γ : VariableChange K) (h : γ • E₀ K = E₀ K) (x : S3 K) :
    (autPerm γ h x).1 = ((γ.u⁻¹ : Kˣ) : K) ^ 2 * (x.1 - γ.r) := rfl

variable (K) in

def autPermHom : MulAction.stabilizer (VariableChange K) (E₀ K) →* Equiv.Perm (S3 K) where
  toFun γ := autPerm γ.1 (MulAction.mem_stabilizer_iff.mp γ.2)
  map_one' := by
    ext x
    rw [autPerm_apply_val]
    simp [VariableChange.one_def]
  map_mul' γ γ' := by
    ext x
    rw [Equiv.Perm.mul_apply, autPerm_apply_val, autPerm_apply_val, autPerm_apply_val]
    have hu : ((γ.1.u : Kˣ) : K) ≠ 0 := γ.1.u.ne_zero
    have hu' : ((γ'.1.u : Kˣ) : K) ≠ 0 := γ'.1.u.ne_zero
    simp only [Subgroup.coe_mul, VariableChange.mul_def, mul_inv, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp
    ring

theorem autPermHom_apply_val (γ : MulAction.stabilizer (VariableChange K) (E₀ K)) (x : S3 K) :
    (autPermHom K γ x).1 = ((γ.1.u⁻¹ : Kˣ) : K) ^ 2 * (x.1 - γ.1.r) := rfl

theorem eq_one_or_eq_negOne_of_autPermHom_eq_one
    {γ : MulAction.stabilizer (VariableChange K) (E₀ K)} (h : autPermHom K γ = 1) :
    γ.1 = 1 ∨ γ.1 = negOne K := by
  obtain ⟨hs, ht, hv4, hr⟩ := stab_E₀ K (MulAction.mem_stabilizer_iff.mp γ.2)
  have hv : ((γ.1.u⁻¹ : Kˣ) : K) ≠ 0 := (γ.1.u⁻¹).ne_zero
  have h0 : ((γ.1.u⁻¹ : Kˣ) : K) ^ 2 * (0 - γ.1.r) = 0 := by
    have := congrArg (fun e : Equiv.Perm (S3 K) => (e ⟨0, by ring⟩).1) h
    simpa only [autPermHom_apply_val, Equiv.Perm.coe_one, id_eq] using this
  have hr0 : γ.1.r = 0 := by
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') hv
    · linear_combination -h'
  have h1 : ((γ.1.u⁻¹ : Kˣ) : K) ^ 2 * (1 - γ.1.r) = 1 := by
    have := congrArg (fun e : Equiv.Perm (S3 K) => (e ⟨1, by ring⟩).1) h
    simpa only [autPermHom_apply_val, Equiv.Perm.coe_one, id_eq] using this
  rw [hr0, sub_zero, mul_one, Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at h1
  rcases sq_eq_one_iff.mp h1 with hu | hu
  · left
    have hu' : γ.1.u = 1 := Units.ext hu
    ext <;> simp [VariableChange.one_def, hu', hr0, hs, ht]
  · right
    have hu' : γ.1.u = -1 := Units.ext (by simpa using hu)
    ext <;> simp [negOne, hu', hr0, hs, ht]

end AutHom

section Orbit

theorem natCard_orbit_dvd {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X] {P : Type*} [Group P]
    (π : Γ →* P) (x : X) (hker : ∀ g, π g = 1 → g • x = x) :
    Nat.card (MulAction.orbit Γ x) ∣ Nat.card P := by
  have h1 : (MulAction.stabilizer Γ x).index = Nat.card (MulAction.orbit Γ x) := by
    rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
  have h2 : π.ker ≤ MulAction.stabilizer Γ x := fun g hg => hker g hg
  have h3 : (MulAction.stabilizer Γ x).index ∣ π.ker.index := Subgroup.index_dvd_of_le h2
  rw [Subgroup.index_ker, h1] at h3
  exact h3.trans (Subgroup.card_subgroup_dvd_card π.range)

end Orbit

section GaloisAction

variable {K k M F : Type*} [Field K] [Field k] [Field M] [Field F] [Algebra K k] [Algebra K M]
  [Algebra k M] [IsScalarTower K k M] [Algebra K F]

omit F [Field F] [Algebra K F] in
abbrev resK (K : Type*) [Field K] [Algebra K k] [Algebra K M] [IsScalarTower K k M]
    (σ : M ≃ₐ[k] M) : M →ₐ[K] M :=
  ((σ : M →ₐ[k] M).restrictScalars K)

omit F [Field F] [Algebra K F] in
@[scoped simp] theorem resK_apply (σ : M ≃ₐ[k] M) (x : M) : resK K σ x = σ x := rfl

omit F [Field F] [Algebra K F] in
theorem resK_mul (σ τ : M ≃ₐ[k] M) : resK K (σ * τ) = (resK K σ).comp (resK K τ) := by
  ext x; rfl

omit F [Field F] [Algebra K F] in
theorem resK_one : resK K (1 : M ≃ₐ[k] M) = AlgHom.id K M := by ext x; rfl

@[reducible] def homAction (K k M F : Type*) [Field K] [Field k] [Field M] [Field F] [Algebra K k]
    [Algebra K M] [Algebra k M] [IsScalarTower K k M] [Algebra K F] :
    MulAction (M ≃ₐ[k] M) (F →ₐ[K] M) where
  smul σ ψ := (resK K σ).comp ψ
  one_smul ψ := by ext x; rfl
  mul_smul σ τ ψ := by ext x; rfl

attribute [local instance] homAction

theorem smul_hom_def (σ : M ≃ₐ[k] M) (ψ : F →ₐ[K] M) : σ • ψ = (resK K σ).comp ψ := rfl

@[scoped simp] theorem smul_hom_apply (σ : M ≃ₐ[k] M) (ψ : F →ₐ[K] M) (x : F) : (σ • ψ) x = σ (ψ x) := rfl

omit F [Field F] [Algebra K F] in
def rsHom (K k M : Type*) [Field K] [Field k] [Field M] [Algebra K k] [Algebra K M] [Algebra k M]
    [IsScalarTower K k M] : (M ≃ₐ[k] M) →* (M ≃ₐ[K] M) where
  toFun σ := σ.restrictScalars K
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

omit F [Field F] [Algebra K F] in
def decomp (K : Type*) [Field K] [Algebra K k] [Algebra K M] [IsScalarTower K k M]
    (W₀ : Place K M) : Subgroup (M ≃ₐ[k] M) where
  carrier := {σ | SemilinearAut.ofAlgAut (σ.restrictScalars K) • W₀ = W₀}
  mul_mem' {σ τ} hσ hτ := by
    show SemilinearAut.ofAlgAut (rsHom K k M (σ * τ)) • W₀ = W₀
    rw [map_mul, map_mul, mul_smul]
    exact (congrArg _ hτ).trans hσ
  one_mem' := by
    show SemilinearAut.ofAlgAut (rsHom K k M 1) • W₀ = W₀
    rw [map_one, map_one, one_smul]
  inv_mem' {σ} hσ := by
    show SemilinearAut.ofAlgAut (rsHom K k M σ⁻¹) • W₀ = W₀
    rw [map_inv, map_inv, inv_smul_eq_iff]
    exact hσ.symm

omit F [Field F] [Algebra K F] in
theorem mem_decomp {W₀ : Place K M} {σ : M ≃ₐ[k] M} :
    σ ∈ decomp K W₀ ↔ SemilinearAut.ofAlgAut (σ.restrictScalars K) • W₀ = W₀ := Iff.rfl

def fixer (S : Set (F →ₐ[K] M)) (_hS : ∀ (σ : M ≃ₐ[k] M), ∀ ψ ∈ S, σ • ψ ∈ S) :
    Subgroup (M ≃ₐ[k] M) where
  carrier := {σ | ∀ ψ ∈ S, σ • ψ = ψ}
  mul_mem' {σ τ} hσ hτ ψ hψ := by rw [mul_smul, hτ ψ hψ, hσ ψ hψ]
  one_mem' ψ hψ := one_smul _ ψ
  inv_mem' {σ} hσ ψ hψ := by rw [inv_smul_eq_iff, hσ ψ hψ]

theorem mem_fixer {S : Set (F →ₐ[K] M)} {hS : ∀ (σ : M ≃ₐ[k] M), ∀ ψ ∈ S, σ • ψ ∈ S}
    {σ : M ≃ₐ[k] M} : σ ∈ fixer S hS ↔ ∀ ψ ∈ S, σ • ψ = ψ := Iff.rfl

private instance fixer_normal (S : Set (F →ₐ[K] M)) (hS : ∀ (σ : M ≃ₐ[k] M), ∀ ψ ∈ S, σ • ψ ∈ S) :
    (fixer S hS).Normal := by
  refine ⟨fun σ hσ τ ψ hψ => ?_⟩
  have h := hσ (τ⁻¹ • ψ) (hS _ ψ hψ)
  rw [mul_smul, mul_smul, h, smul_inv_smul]

theorem apply_mem_fixedField_fixer (S : Set (F →ₐ[K] M))
    (hS : ∀ (σ : M ≃ₐ[k] M), ∀ ψ ∈ S, σ • ψ ∈ S) {ψ : F →ₐ[K] M} (hψ : ψ ∈ S) (y : F) :
    ψ y ∈ IntermediateField.fixedField (fixer S hS) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact congrArg (fun φ : F →ₐ[K] M => φ y) (hσ ψ hψ)

end GaloisAction

section Frame

variable {K M : Type*} [Field K] [Field M] [Algebra K M] (t : M) (L : IntermediateField K⟮t⟯ M)

private instance isScalarTower_KLM : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl

def tL : L := ⟨t, L.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self K t⟩⟩

@[scoped simp] theorem coe_tL : ((tL t L : L) : M) = t := rfl

def toAdjoinL : K⟮t⟯ →+* IntermediateField.adjoin K ({tL t L} : Set L) where
  toFun c := ⟨algebraMap K⟮t⟯ L c, by
    have hmap : (IntermediateField.adjoin K ({tL t L} : Set L)).map
        (IsScalarTower.toAlgHom K L M) = K⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    have hc : (c : M) ∈ (IntermediateField.adjoin K ({tL t L} : Set L)).map
        (IsScalarTower.toAlgHom K L M) := by
      rw [hmap]; exact c.2
    obtain ⟨y, hy, hyc⟩ := hc
    have : y = algebraMap K⟮t⟯ L c := Subtype.ext hyc
    exact this ▸ hy⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem finiteDimensional_isGalois_adjoin_tL [FiniteDimensional K⟮t⟯ L] [IsGalois K⟮t⟯ L] :
    FiniteDimensional (IntermediateField.adjoin K ({tL t L} : Set L)) L ∧
      IsGalois (IntermediateField.adjoin K ({tL t L} : Set L)) L := by
  let A : IntermediateField K L := IntermediateField.adjoin K ({tL t L} : Set L)
  let : Algebra K⟮t⟯ A := (toAdjoinL t L).toAlgebra
  have : IsScalarTower K⟮t⟯ A L :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  exact ⟨Module.Finite.of_restrictScalars_finite K⟮t⟯ A L, IsGalois.tower_top_of_isGalois K⟮t⟯ A L⟩

def liftK (ψ : L →ₐ[K] M) (hψ : ψ (tL t L) = t) : L →ₐ[K⟮t⟯] M :=
  { ψ with
    commutes' := fun c => by
      have key : (ψ.comp (IsScalarTower.toAlgHom K K⟮t⟯ L)) = IsScalarTower.toAlgHom K K⟮t⟯ M := by
        apply IntermediateField.adjoin_algHom_ext K
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hψ
      exact congrArg (fun φ : K⟮t⟯ →ₐ[K] M => φ c) key }

@[scoped simp] theorem liftK_apply (ψ : L →ₐ[K] M) (hψ : ψ (tL t L) = t) (y : L) : liftK t L ψ hψ y = ψ y :=
  rfl

theorem apply_mem_of_normal [Normal K⟮t⟯ L] (ψ : L →ₐ[K] M) (hψ : ψ (tL t L) = t) (y : L) :
    ψ y ∈ L := by
  have h := AlgHom.fieldRange_of_normal (E := L) (liftK t L ψ hψ)
  have hy : ψ y ∈ (liftK t L ψ hψ).fieldRange := ⟨y, rfl⟩
  rw [h] at hy
  exact hy

end Frame

section Ord

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {M : ℕ}

omit B [AddCommGroup B] in
theorem nsmul_eq_zero_of_addOrderOf_eq {P : A} (hP : addOrderOf P = M) : M • P = 0 := by
  rw [← hP]; exact addOrderOf_nsmul_eq_zero P

end Ord

end OrdCharThree
end QExpNaturality
end ModularCurve

attribute [local instance] ModularCurve.QExpNaturality.OrdCharThree.homAction

namespace ModularCurve

universe u

open ModularCurve.QExpNaturality.OrdCharThree

theorem exists_isGalois_ord_dvd_six_qExpFunctionFieldC_gammaH_of_char_three
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (hM : ¬ 3 ∣ M)
    (K : Type u) [Field K] [IsAlgClosed K] [CharP K 3]
    (x : qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hx : (x : LaurentSeries K) = jqModC K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
      (ι : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] L),
      FiniteDimensional (IntermediateField.adjoin K ({ι x} : Set L)) L ∧
        IsGalois (IntermediateField.adjoin K ({ι x} : Set L)) L ∧
        ∀ P : Place K L, 0 < P.ord (ι x) → P.ord (ι x) ∣ 6 := by
  classical
  have hMK : (M : K) ≠ 0 := fun h => hM ((CharP.cast_eq_zero_iff K 3 M).mp h)

  let F := qExpFunctionFieldC K (CohCarrier.GammaH M H)
  let F₁ := qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)
  have hle : F ≤ F₁ := qExpFunctionFieldC_mono K (CohCarrier.Gamma1_le_GammaH M H)
  let incl : F →ₐ[K] F₁ := IntermediateField.inclusion hle

  let x₁ : F₁ := ⟨(x : LaurentSeries K), hle x.2⟩
  have hx₁ : (x₁ : LaurentSeries K) = jqModC K := (Subtype.coe_mk _ _).trans hx
  have hincl : incl x = x₁ := rfl

  obtain ⟨𝕄, _iF, _iD, _iA, t, ht, hfin, hgal, W₀, hW₀, θ, ρ, hfull, hθinj, hρE, hρmul, hequivC, -,
    hfaith⟩ := ModularCurve.exists_equivariant_torsion_reduction_ofJ K 3 M hMK 0 (E₀ K) (E₀_j K)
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
  have hMk : (M : K⟮t⟯) ≠ 0 := by
    rw [Ne, ← map_natCast (algebraMap K K⟮t⟯) M, map_eq_zero_iff _ (algebraMap K K⟮t⟯).injective]
    exact hMK

  obtain ⟨Ψ, hnat, hneg⟩ :=
    ModularCurve.exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j
      K M hMK x₁ hx₁ K⟮t⟯ 𝕄 E hEtr hfull

  let G := 𝕄 ≃ₐ[K⟮t⟯] 𝕄
  let Tor := {P : (E.baseChange 𝕄).toAffine.Point // addOrderOf P = M}
  have hσinj : ∀ σ : G, Function.Injective
      (WeierstrassCurve.Affine.Point.map (W' := E) (σ : 𝕄 →ₐ[K⟮t⟯] 𝕄)) :=
    fun σ => WeierstrassCurve.Affine.Point.map_injective (W' := E) (σ : 𝕄 →ₐ[K⟮t⟯] 𝕄)
  let act : G → Tor → Tor := fun σ P =>
    ⟨WeierstrassCurve.Affine.Point.map (σ : 𝕄 →ₐ[K⟮t⟯] 𝕄) P.1,
      addOrderOf_map_eq (hσinj σ) P.2⟩
  let S : Set (F₁ →ₐ[K] 𝕄) := Set.range fun P : Tor => ((Ψ P).1 : F₁ →ₐ[K] 𝕄)
  have hS : ∀ (σ : G), ∀ ψ ∈ S, σ • ψ ∈ S := by
    rintro σ ψ ⟨P, rfl⟩
    exact ⟨act σ P, hnat σ P (act σ P) rfl⟩
  let Z : Subgroup G := fixer S hS
  have : Z.Normal := inferInstance
  let L : IntermediateField K⟮t⟯ 𝕄 := IntermediateField.fixedField Z
  have : IsGalois K⟮t⟯ L := IsGalois.of_fixedField_normal_subgroup Z

  obtain ⟨eT⟩ :=
    WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_natCard_torsion_eq_sq E M hMk hfull
  have hg₀ : addOrderOf ((eT (1, 0)).1) = M := by
    have h1 : addOrderOf ((eT (1, 0)).1) = addOrderOf (eT (1, 0)) :=
      addOrderOf_injective (Submodule.torsionBy ℤ _ M).subtype.toAddMonoidHom
        Subtype.val_injective (eT (1, 0))
    rw [h1, AddEquiv.addOrderOf_eq eT, Prod.addOrderOf_mk, ZMod.addOrderOf_one, addOrderOf_zero,
      Nat.lcm_one_right]
  let P₀ : Tor := ⟨_, hg₀⟩
  let φ₀ : F₁ →ₐ[K] 𝕄 := (Ψ P₀).1
  have hφ₀ : φ₀ ∈ S := ⟨P₀, rfl⟩
  have hφ₀L : ∀ y, φ₀ y ∈ L := fun y => apply_mem_fixedField_fixer S hS hφ₀ y
  let ι₁ : F₁ →ₐ[K] L :=
    { toFun := fun y => ⟨φ₀ y, hφ₀L y⟩
      map_one' := Subtype.ext (map_one φ₀)
      map_mul' := fun a b => Subtype.ext (map_mul φ₀ a b)
      map_zero' := Subtype.ext (map_zero φ₀)
      map_add' := fun a b => Subtype.ext (map_add φ₀ a b)
      commutes' := fun c => by
        apply Subtype.ext
        show φ₀ (algebraMap K F₁ c) = algebraMap K 𝕄 c
        exact φ₀.commutes c }
  let ι : F →ₐ[K] L := ι₁.comp incl
  have hιj : ι x = tL t L := by
    apply Subtype.ext
    show φ₀ (incl x) = t
    rw [hincl]
    exact (Ψ P₀).2.trans hjt
  refine ⟨L, inferInstance, inferInstance, ι, ?_⟩
  rw [show ι x = tL t L from hιj]
  obtain ⟨hfdL, hgalL⟩ := finiteDimensional_isGalois_adjoin_tL t L
  refine ⟨hfdL, hgalL, ?_⟩

  intro P hP

  have hint : ∀ ψ : L →ₐ[K] 𝕄, ψ (tL t L) = t → ψ.toRingHom.IsIntegral :=
    fun ψ hψ => isIntegral_of_apply_eq (tL t L) t ψ hψ
  let val : L →ₐ[K] 𝕄 := IsScalarTower.toAlgHom K L 𝕄
  have hval : val (tL t L) = t := rfl
  obtain ⟨-, -, hBii, hBiii, hBiv⟩ :=
    AlgebraicCurve.Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois K (tL t L) t 0 val hval
      hfin hgal hint W₀ hW₀
  simp only [map_zero, sub_zero] at hBii hBiv
  obtain ⟨ψ, hψ, hψP⟩ := hBii P hP
  subst hψP
  rw [hBiv ψ hψ]

  let D : Subgroup G := decomp K W₀
  have hρ1 : ρ 1 = 1 := by
    have h := hρmul 1 1 D.one_mem D.one_mem
    rw [one_mul] at h
    exact mul_eq_left.mp h.symm
  let ρD : D →* MulAction.stabilizer (VariableChange K) (E₀ K) :=
    { toFun := fun σ => ⟨ρ σ.1, hρE σ.1 σ.2⟩
      map_one' := Subtype.ext hρ1
      map_mul' := fun σ τ => Subtype.ext (hρmul σ.1 τ.1 σ.2 τ.2) }
  let π : D →* Equiv.Perm (S3 K) := (autPermHom K).comp ρD

  have hker : ∀ g : D, π g = 1 → g • ψ = ψ := by
    intro g hg
    have hg' : autPermHom K (ρD g) = 1 := hg
    rcases eq_one_or_eq_negOne_of_autPermHom_eq_one hg' with h1 | hneg1
    · have : g.1 = 1 := hfaith g.1 g.2 h1
      rw [Subgroup.smul_def, this, one_smul]
    ·
      have hnegP : ∀ Q : (E.baseChange 𝕄).toAffine.Point, M • Q = 0 →
          WeierstrassCurve.Affine.Point.map (g.1 : 𝕄 →ₐ[K⟮t⟯] 𝕄) Q = -Q := by
        intro Q hQ
        have h1 : θ (Point.map (g.1 : 𝕄 →ₐ[K⟮t⟯] 𝕄) Q) = -θ Q :=
          eq_neg_of_heq_vcInvFun K hneg1 (θ Q) _ (hequivC g.1 g.2 Q)
        have h2 : θ (Point.map (g.1 : 𝕄 →ₐ[K⟮t⟯] 𝕄) Q + Q) = 0 := by
          rw [map_add, h1, neg_add_cancel]
        have h3 : M • (Point.map (g.1 : 𝕄 →ₐ[K⟮t⟯] 𝕄) Q + Q) = 0 := by
          rw [nsmul_add, ← map_nsmul, hQ, map_zero, zero_add]
        exact eq_neg_of_add_eq_zero_left (hθinj M _ hM h3 h2)

      have hgZ : g.1 ∈ Z := by
        rintro φ ⟨Q, rfl⟩
        let Q' : Tor := ⟨-Q.1, addOrderOf_neg_eq Q.2⟩
        have hQ' : Q'.1 = WeierstrassCurve.Affine.Point.map (g.1 : 𝕄 →ₐ[K⟮t⟯] 𝕄) Q.1 := by
          rw [hnegP Q.1 (nsmul_eq_zero_of_addOrderOf_eq Q.2)]
        have key := hnat g.1 Q Q' hQ'
        rw [hneg Q Q' rfl] at key
        exact key.symm

      have hfixL : ∀ y : L, g.1 (y : 𝕄) = y := fun y =>
        (IntermediateField.mem_fixedField_iff Z y.1).mp y.2 g.1 hgZ
      ext y
      exact hfixL ⟨ψ y, apply_mem_of_normal t L ψ hψ y⟩

  have horb : Nat.card {ψ' : {ψ' : L →ₐ[K] 𝕄 // ψ' (tL t L) = t} //
      W₀.restrictAlong ψ'.1 (hint ψ'.1 ψ'.2) = W₀.restrictAlong ψ (hint ψ hψ)} =
      Nat.card (MulAction.orbit D ψ) := by
    have hσt : ∀ σ : G, σ t = t := fun σ => σ.commutes tk
    have hyt : ∀ y : MulAction.orbit D ψ, (y.1 : L →ₐ[K] 𝕄) (tL t L) = t := by
      intro y
      obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.mp y.2
      rw [← hd, Subgroup.smul_def, smul_hom_apply, hψ, hσt]
    have hyeq : ∀ y : MulAction.orbit D ψ,
        W₀.restrictAlong y.1 (hint y.1 (hyt y)) = W₀.restrictAlong ψ (hint ψ hψ) := by
      intro y
      obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.mp y.2
      refine (hBiii y.1 ψ (hyt y) hψ).mpr ⟨(d⁻¹ : D).1, (d⁻¹).2, ?_⟩
      show ψ = (d⁻¹ : D) • y.1
      rw [← hd, inv_smul_smul]
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, hyt y⟩, hyeq y⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
    obtain ⟨σ, hσ, hσψ⟩ := (hBiii x.1.1 ψ x.1.2 hψ).mp x.2
    refine MulAction.mem_orbit_iff.mpr ⟨⟨σ, hσ⟩⁻¹, ?_⟩
    rw [Subgroup.smul_def, Subgroup.coe_inv, inv_smul_eq_iff]
    exact hσψ
  rw [horb]
  exact Int.natCast_dvd_natCast.mpr
    ((natCard_orbit_dvd π ψ hker).trans (dvd_of_eq (natCard_perm_S3 K)))

end ModularCurve

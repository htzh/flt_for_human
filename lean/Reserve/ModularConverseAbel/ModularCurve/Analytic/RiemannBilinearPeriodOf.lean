/-
  Surjectivity of the Riemann bilinear pairing on period lattices.

  For a finite-index subgroup `Γ ≤ SL(2, ℤ)` containing `-1` and an element `δ ∈ Γ`, there is an
  integral parabolic homomorphism `φ : Γ →+ ℤ` whose weighted edge sum on every cusp form `g`
  equals the period of `g` at `δ`.  The proof constructs the cocycle with prescribed values at `S`
  and `S * T` from the `SL(2, ℤ)`-cocycle uniqueness theorem `CoeffCocyclesSL2Z`, rewrites `δ` as a
  word in `S` and `T` using the coset permutation presentation, and evaluates the edge integrals
  along the two rays and the arc.

  spec-pin: Theorems/Thm_ModularCurve_exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Analytic.RiemannBilinearIntegrality
public import Reserve.ModularConverseAbel.ModularForms.EichlerShimura.CoeffCocyclesSL2Z

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter Complex MeasureTheory Asymptotics
open scoped MatrixGroups Topology ModularForm ComplexConjugate Real NNReal Pointwise

namespace ModularCurve

open PoincareDualIntegrality


namespace PoincareDualSurjectivity

section Algebra

variable {Γ : Subgroup SL(2, ℤ)} [hn : Fact ((-1 : SL(2, ℤ)) ∈ Γ)]

local notation "Q" => SL(2, ℤ) ⧸ Γ

private theorem ST_pow_three : (ModularGroup.S * ModularGroup.T) ^ 3 = -1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem neg_smul (M : SL(2, ℤ)) (q : Q) : (-M) • q = M • q := by
  rw [← neg_one_mul, mul_smul, PoincareDualIntegrality.neg_one_smul]

private theorem S_inv_smul (q : Q) : ModularGroup.S⁻¹ • q = ModularGroup.S • q := by
  rw [inv_smul_eq_iff, PoincareDualIntegrality.S_smul_S_smul]

private theorem S_inv : ModularGroup.S⁻¹ = -ModularGroup.S := by
  rw [inv_eq_iff_mul_eq_one, mul_neg, ← pow_two, PoincareDualIntegrality.S_pow_two, neg_neg]

private theorem ST_inv_smul3 (q : Q) :
    (ModularGroup.S * ModularGroup.T)⁻¹ • (ModularGroup.S * ModularGroup.T)⁻¹ •
      (ModularGroup.S * ModularGroup.T)⁻¹ • q = q := by
  rw [← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev, ← pow_three, ST_pow_three,
    show (-1 : SL(2, ℤ))⁻¹ = -1 by simp, PoincareDualIntegrality.neg_one_smul]

private def q0 : Q := ((1 : SL(2, ℤ)) : Q)

omit hn in
private theorem smul_q0 (g : SL(2, ℤ)) : g • (q0 : Q) = (g : Q) := by
  rw [q0, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

omit hn in
private theorem smul_q0_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) : γ • (q0 : Q) = q0 := by
  rw [smul_q0, q0, QuotientGroup.eq, mul_one]
  exact inv_mem hγ

omit hn in
private theorem out_smul_q0 (q : Q) : Quotient.out q • (q0 : Q) = q := by
  rw [smul_q0, QuotientGroup.out_eq']

omit hn in
private theorem smul_eq_of_conj_mem {M β : SL(2, ℤ)} (h : M * β * M⁻¹ ∈ Γ) :
    β • M⁻¹ • (q0 : Q) = M⁻¹ • q0 := by
  have : β * M⁻¹ = M⁻¹ * (M * β * M⁻¹) := by group
  rw [← mul_smul, this, mul_smul, smul_q0_of_mem h]

def coinducedRepresentation : Representation ℤ SL(2, ℤ) (Q → ℤ) where
  toFun M :=
    { toFun := fun f q => f (M⁻¹ • q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f q; simp
  map_mul' M M' := by
    ext f q
    simp [mul_smul]

omit hn in
@[scoped simp] private theorem coind_apply (M : SL(2, ℤ)) (f : Q → ℤ) (q : Q) : coinducedRepresentation M f q = f (M⁻¹ • q) := rfl

variable (Γ) in

structure Cocycle where
  z : SL(2, ℤ) → (SL(2, ℤ) ⧸ Γ) → ℤ
  cocycle : ∀ g h, z (g * h) = z g + coinducedRepresentation g (z h)

private theorem exists_cocycle (c : Q → ℤ) :
    ∃ Z : Cocycle Γ, Z.z ModularGroup.S = 0 ∧
      Z.z (ModularGroup.S * ModularGroup.T) = coinducedRepresentation (ModularGroup.S * ModularGroup.T) c - c := by
  have h3 : ∀ f : Q → ℤ, coinducedRepresentation (ModularGroup.S * ModularGroup.T)
      (coinducedRepresentation (ModularGroup.S * ModularGroup.T) (coinducedRepresentation (ModularGroup.S * ModularGroup.T) f)) = f := by
    intro f
    ext q
    simp only [coind_apply]
    rw [ST_inv_smul3]
  have hy : coinducedRepresentation (ModularGroup.S * ModularGroup.T) c - c
      + coinducedRepresentation (ModularGroup.S * ModularGroup.T) (coinducedRepresentation (ModularGroup.S * ModularGroup.T) c - c)
      + coinducedRepresentation (ModularGroup.S * ModularGroup.T) (coinducedRepresentation (ModularGroup.S * ModularGroup.T)
          (coinducedRepresentation (ModularGroup.S * ModularGroup.T) c - c)) = 0 := by
    have e := h3 c
    ext q
    have e' := congr_fun e q
    simp only [coind_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e' ⊢
    rw [e']
    ring
  obtain ⟨zz, hzS, hzU⟩ := (HeckeEis.existsUnique_coeffCocycles_sl2z_apply_S_ST_eq ℤ (Q → ℤ) coinducedRepresentation 0
    _ (by simp) hy).exists
  exact ⟨⟨zz, (HeckeEis.mem_coeffCocycles_iff coinducedRepresentation (zz : SL(2, ℤ) → Q → ℤ)).1 zz.2⟩, hzS, hzU⟩

namespace Cocycle

variable (Z : Cocycle Γ)

omit hn in
private theorem mul_apply (g h : SL(2, ℤ)) (p : Q) : Z.z (g * h) p = Z.z g p + Z.z h (g⁻¹ • p) := by
  rw [Z.cocycle]; rfl

omit hn in
private theorem one_apply (p : Q) : Z.z 1 p = 0 := by
  have h := Z.mul_apply 1 1 p
  rw [mul_one, inv_one, one_smul] at h
  linarith

omit hn in
private theorem inv_apply (M : SL(2, ℤ)) (p : Q) : Z.z M⁻¹ p = -Z.z M (M • p) := by
  have h := Z.mul_apply M M⁻¹ (M • p)
  rw [mul_inv_cancel, Z.one_apply, inv_smul_smul] at h
  linarith

private theorem neg_one_apply (p : Q) : Z.z (-1) p = 0 := by
  have h := Z.mul_apply (-1) (-1) p
  rw [show (-1 : SL(2, ℤ)) * -1 = 1 by simp, Z.one_apply,
    show (-1 : SL(2, ℤ))⁻¹ = -1 by simp, PoincareDualIntegrality.neg_one_smul] at h
  linarith

private theorem eps_mul_apply {ε : SL(2, ℤ)} (hε : ε = 1 ∨ ε = -1) (M : SL(2, ℤ)) (p : Q) :
    Z.z (ε * M) p = Z.z M p := by
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [Z.mul_apply, Z.neg_one_apply, show (-1 : SL(2, ℤ))⁻¹ = -1 by simp, PoincareDualIntegrality.neg_one_smul,
      zero_add]

private def hom : Additive Γ →+ ℤ where
  toFun a := Z.z ((Additive.toMul a : Γ) : SL(2, ℤ)) q0
  map_zero' := by simp [Z.one_apply]
  map_add' a b := by
    simp only [toMul_add, Subgroup.coe_mul]
    rw [Z.mul_apply, smul_q0_of_mem (inv_mem (Additive.toMul a).2)]

omit hn in
private theorem hom_apply (γ : Γ) : Z.hom (Additive.ofMul γ) = Z.z (γ : SL(2, ℤ)) q0 := rfl

private def em (q : Q) : ℤ := -Z.z (Quotient.out q) q

omit hn in
private theorem hom_gam (M : SL(2, ℤ)) (q : Q) :
    Z.hom (Additive.ofMul (PoincareDualIntegrality.gam M q)) = Z.z M (M • q) + Z.em (M • q) - Z.em q := by
  rw [hom_apply, PoincareDualIntegrality.coe_gam, Z.mul_apply, Z.mul_apply, Z.inv_apply, em, em]
  have h1 : (Quotient.out (M • q))⁻¹⁻¹ • (q0 : Q) = M • q := by rw [inv_inv, out_smul_q0]
  have h2 : ((Quotient.out (M • q))⁻¹ * M)⁻¹ • (q0 : Q) = q := by
    rw [mul_inv_rev, inv_inv, mul_smul, out_smul_q0, inv_smul_smul]
  rw [h1, h2, out_smul_q0]
  ring

omit hn in
private theorem hom_conj (M β : SL(2, ℤ)) (h : M * β * M⁻¹ ∈ Γ) :
    Z.hom (Additive.ofMul (⟨M * β * M⁻¹, h⟩ : Γ)) = Z.z β (M⁻¹ • q0) := by
  rw [hom_apply, Subgroup.coe_mk, Z.mul_apply, Z.mul_apply, Z.inv_apply]
  have h1 : (M * β)⁻¹ • (q0 : Q) = M⁻¹ • q0 := by
    rw [mul_inv_rev, mul_smul]
    have h' : M * β⁻¹ * M⁻¹ ∈ Γ := by
      have : M * β⁻¹ * M⁻¹ = (M * β * M⁻¹)⁻¹ := by group
      rw [this]; exact inv_mem h
    exact smul_eq_of_conj_mem h'
  rw [h1, smul_inv_smul]
  ring

section Values

private def IsAdapted (Z : Cocycle Γ) (c : Q → ℤ) : Prop :=
  Z.z ModularGroup.S = 0 ∧
    Z.z (ModularGroup.S * ModularGroup.T) = coinducedRepresentation (ModularGroup.S * ModularGroup.T) c - c

variable {Z}

omit hn in
private theorem T_apply {c : Q → ℤ} (h : Z.IsAdapted c) (p : Q) :
    Z.z ModularGroup.T p = c (ModularGroup.T⁻¹ • p) - c (ModularGroup.S • p) := by
  have hT : Z.z ModularGroup.T p = Z.z (ModularGroup.S⁻¹ * (ModularGroup.S * ModularGroup.T)) p := by
    rw [inv_mul_cancel_left]
  rw [hT, Z.mul_apply, Z.inv_apply, h.1, h.2, inv_inv]
  simp only [Pi.zero_apply, neg_zero, zero_add, Pi.sub_apply, coind_apply]
  rw [← mul_smul, show (ModularGroup.S * ModularGroup.T)⁻¹ * ModularGroup.S = ModularGroup.T⁻¹ by group]

omit hn in
private theorem hom_gam_S {c : Q → ℤ} (h : Z.IsAdapted c) (q : Q) :
    Z.hom (Additive.ofMul (PoincareDualIntegrality.gam ModularGroup.S q)) = Z.em (ModularGroup.S • q) - Z.em q := by
  rw [hom_gam, h.1, Pi.zero_apply, zero_add]

omit hn in
private theorem hom_gam_T {c : Q → ℤ} (h : Z.IsAdapted c) (q : Q) :
    Z.hom (Additive.ofMul (PoincareDualIntegrality.gam ModularGroup.T q)) =
      c q - c ((ModularGroup.S * ModularGroup.T) • q) + Z.em (ModularGroup.T • q) - Z.em q := by
  rw [hom_gam, T_apply h, inv_smul_smul, ← mul_smul]

omit hn in
private theorem T_inv_pow_apply {c : Q → ℤ} (h : Z.IsAdapted c) {n : Q → ℤ}
    (hflux : ∀ q, c (ModularGroup.S • q) - c q = n (ModularGroup.T • q) - n q) (k : ℕ) (p : Q) :
    Z.z (ModularGroup.T⁻¹ ^ k) p =
      (c ((ModularGroup.T ^ k) • p) + n (ModularGroup.T • (ModularGroup.T ^ k) • p)) -
        (c p + n (ModularGroup.T • p)) := by
  induction k generalizing p with
  | zero => simp [Z.one_apply]
  | succ k ih =>
    rw [pow_succ', Z.mul_apply, inv_inv, ih, Z.inv_apply, T_apply h, inv_smul_smul,
      pow_succ, mul_smul]
    linear_combination hflux (ModularGroup.T • p)

omit hn in
private theorem T_zpow_apply_eq_zero {c : Q → ℤ} (h : Z.IsAdapted c) {n : Q → ℤ}
    (hflux : ∀ q, c (ModularGroup.S • q) - c q = n (ModularGroup.T • q) - n q) (j : ℤ) (p : Q)
    (hp : (ModularGroup.T ^ j) • p = p) : Z.z (ModularGroup.T ^ j) p = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast] at hp ⊢
    have h1 : ModularGroup.T ^ k = (ModularGroup.T⁻¹ ^ k)⁻¹ := by rw [inv_pow, inv_inv]
    have hp' : (ModularGroup.T⁻¹ ^ k) • p = p := by
      rw [inv_pow, inv_smul_eq_iff, hp]
    rw [h1, Z.inv_apply, hp', T_inv_pow_apply h hflux, hp, sub_self, neg_zero]
  · rw [zpow_neg, zpow_natCast, ← inv_pow] at hp ⊢
    have hp' : (ModularGroup.T ^ k) • p = p := by
      rw [inv_pow, inv_smul_eq_iff] at hp; exact hp.symm
    rw [T_inv_pow_apply h hflux, hp', sub_self]

end Values

end Cocycle

private theorem exists_conj_apply_one_zero_eq_zero (γ : SL(2, ℤ))
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4) :
    ∃ M : SL(2, ℤ), ((M⁻¹ * γ * M : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  set a := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with ha
  set b := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hb
  set c := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hc
  set d := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hd
  have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] := Matrix.eta_fin_two _
  have hdet : a * d - b * c = 1 := by
    have := γ.2; rw [hγ, Matrix.det_fin_two_of] at this; exact this
  have htr : (a + d) ^ 2 = 4 := by
    rw [hγ, Matrix.trace_fin_two_of] at h; exact h
  by_cases hc0 : c = 0
  · exact ⟨1, by simp [← hc, hc0]⟩

  set x : ℚ := (a - d) / (2 * c) with hx
  have hx2 : 2 * (c : ℚ) * x = a - d := by
    rw [hx]; field_simp
  have key : (c : ℚ) * x ^ 2 - (a - d) * x - b = 0 := by
    have hdet' : (a : ℚ) * d - b * c = 1 := by exact_mod_cast hdet
    have htr' : ((a : ℚ) + d) ^ 2 = 4 := by exact_mod_cast htr
    have h4 : 4 * (c : ℚ) * (c * x ^ 2 - (a - d) * x - b) = 0 := by
      linear_combination (2 * c * x - (a - d)) * hx2 - htr' + 4 * hdet'
    have hc' : (4 * c : ℚ) ≠ 0 := by exact_mod_cast (show 4 * c ≠ 0 by omega)
    exact (mul_eq_zero.1 h4).resolve_left hc'
  set p : ℤ := x.num with hp
  set r : ℤ := (x.den : ℤ) with hr
  have hxpr : (p : ℚ) = x * r := by
    rw [hp, hr, Int.cast_natCast, Rat.mul_den_eq_num]
  have hint : c * p ^ 2 - (a - d) * p * r - b * r ^ 2 = 0 := by
    have : ((c * p ^ 2 - (a - d) * p * r - b * r ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hxpr]
      linear_combination (r : ℚ) ^ 2 * key
    exact_mod_cast this
  obtain ⟨u, v, huv⟩ : IsCoprime p r := by
    rw [hp, hr, Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact x.reduced
  let M : SL(2, ℤ) := ⟨!![p, -v; r, u], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  refine ⟨M, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, hγ]
  simp only [M, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination hint

private theorem exists_eq_eps_mul_T_zpow (β : SL(2, ℤ)) (h : (β : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0) :
    ∃ (ε : SL(2, ℤ)) (j : ℤ), (ε = 1 ∨ ε = -1) ∧ β = ε * ModularGroup.T ^ j := by
  have hdet := β.2
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨1, (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1, Or.inl rfl, ?_⟩
    ext i j
    rw [one_mul, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h, h0, h1]
  · refine ⟨-1, -(β : Matrix (Fin 2) (Fin 2) ℤ) 0 1, Or.inr rfl, ?_⟩
    ext i j
    rw [neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h, h0, h1]

private theorem isParabolicHom_hom (Z : Cocycle Γ) {c n : Q → ℤ} (h : Z.IsAdapted c)
    (hflux : ∀ q, c (ModularGroup.S • q) - c q = n (ModularGroup.T • q) - n q) :
    ModularCurve.Period.IsParabolicHom Γ Z.hom := by
  intro γ hγ
  obtain ⟨M, hM⟩ := exists_conj_apply_one_zero_eq_zero (γ : SL(2, ℤ)) hγ
  obtain ⟨ε, j, hε, hβ⟩ := exists_eq_eps_mul_T_zpow _ hM
  have hγeq : (γ : SL(2, ℤ)) = M * (ε * ModularGroup.T ^ j) * M⁻¹ := by rw [← hβ]; group
  have hmem : M * (ε * ModularGroup.T ^ j) * M⁻¹ ∈ Γ := hγeq ▸ γ.2
  have hγ' : γ = ⟨M * (ε * ModularGroup.T ^ j) * M⁻¹, hmem⟩ := Subtype.ext hγeq
  rw [hγ', Z.hom_conj, Z.eps_mul_apply hε]
  apply Cocycle.T_zpow_apply_eq_zero h hflux
  have hmem' : M * ModularGroup.T ^ j * M⁻¹ ∈ Γ := by
    rcases hε with rfl | rfl
    · simpa using hmem
    · have : M * ModularGroup.T ^ j * M⁻¹ = -1 * (M * (-1 * ModularGroup.T ^ j) * M⁻¹) := by
        simp
      rw [this]; exact mul_mem PoincareDualIntegrality.neg_one_mem hmem
  exact smul_eq_of_conj_mem hmem'

open Classical in

private def ind (p : Q) (q : Q) : ℤ := if q = p then 1 else 0

omit hn in
private theorem sum_ind_mul [Fintype Q] (p : Q) (h : Q → ℂ) : ∑ q, (ind p q : ℂ) * h q = h p := by
  rw [Finset.sum_eq_single p]
  · simp [ind]
  · intro q _ hq; simp [ind, hq]
  · intro hp; exact absurd (Finset.mem_univ p) hp

omit hn in
private theorem ind_smul (M : SL(2, ℤ)) (p q : Q) : ind (M • p) q = ind p (M⁻¹ • q) := by
  by_cases hq : q = M • p
  · subst hq; simp [ind]
  · have hq' : M⁻¹ • q ≠ p := fun h' => hq (by rw [← h', smul_inv_smul])
    simp [ind, hq, hq']

variable [Fintype (SL(2, ℤ) ⧸ Γ)]

private def WordProp (M : SL(2, ℤ)) : Prop :=
  ∃ a n : Q → ℤ,
    (∀ q, a (ModularGroup.S • q) - a q + n q - n (ModularGroup.T • q) =
      ind (M⁻¹ • q0) q - ind q0 q) ∧
    ∀ ℓ : SL(2, ℤ) → ℂ, (∀ X, ℓ (X * ModularGroup.T) = ℓ X) → (∀ X, ℓ (-X) = ℓ X) →
      (∀ γ : SL(2, ℤ), γ ∈ Γ → ∀ X,
        ℓ (γ * X * ModularGroup.S) - ℓ (γ * X) = ℓ (X * ModularGroup.S) - ℓ X) →
      ℓ M - ℓ 1 = ∑ q, (a q : ℂ) * (ℓ ((Quotient.out q)⁻¹ * ModularGroup.S) - ℓ (Quotient.out q)⁻¹)

omit [Fintype Q] in
omit hn in
private theorem ell_out (ℓ : SL(2, ℤ) → ℂ)
    (hΓ : ∀ γ : SL(2, ℤ), γ ∈ Γ → ∀ X,
      ℓ (γ * X * ModularGroup.S) - ℓ (γ * X) = ℓ (X * ModularGroup.S) - ℓ X) (M : SL(2, ℤ)) :
    ℓ ((Quotient.out (M⁻¹ • (q0 : Q)))⁻¹ * ModularGroup.S) - ℓ (Quotient.out (M⁻¹ • (q0 : Q)))⁻¹ =
      ℓ (M * ModularGroup.S) - ℓ M := by
  rw [smul_q0]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Γ) M⁻¹
  rw [hh, mul_inv_rev, inv_inv]
  exact hΓ _ (inv_mem h.2) M

omit hn in
private theorem wordProp_one : WordProp (Γ := Γ) 1 := by
  refine ⟨0, 0, fun q => by simp, fun ℓ _ _ _ => by simp⟩

omit hn in
private theorem wordProp_mul_T {M : SL(2, ℤ)} (hM : WordProp (Γ := Γ) M) :
    WordProp (Γ := Γ) (M * ModularGroup.T) := by
  obtain ⟨a, n, h1, h2⟩ := hM
  refine ⟨a, n - ind (M⁻¹ • q0), fun q => ?_, fun ℓ hT hneg hΓ => ?_⟩
  · simp only [Pi.sub_apply]
    rw [mul_inv_rev, mul_smul, ind_smul ModularGroup.T⁻¹ (M⁻¹ • q0) q, inv_inv]
    linear_combination h1 q
  · rw [hT, h2 ℓ hT hneg hΓ]

omit hn in
private theorem wordProp_mul_T_inv {M : SL(2, ℤ)} (hM : WordProp (Γ := Γ) M) :
    WordProp (Γ := Γ) (M * ModularGroup.T⁻¹) := by
  obtain ⟨a, n, h1, h2⟩ := hM
  refine ⟨a, n + ind (ModularGroup.T • M⁻¹ • q0), fun q => ?_, fun ℓ hT hneg hΓ => ?_⟩
  · simp only [Pi.add_apply]
    rw [mul_inv_rev, inv_inv, mul_smul, ind_smul ModularGroup.T (M⁻¹ • q0) (ModularGroup.T • q),
      inv_smul_smul]
    linear_combination h1 q
  · rw [← hT (M * ModularGroup.T⁻¹), inv_mul_cancel_right]
    exact h2 ℓ hT hneg hΓ

private theorem wordProp_mul_S {M : SL(2, ℤ)} (hM : WordProp (Γ := Γ) M) :
    WordProp (Γ := Γ) (M * ModularGroup.S) := by
  obtain ⟨a, n, h1, h2⟩ := hM
  refine ⟨a + ind (M⁻¹ • q0), n, fun q => ?_, fun ℓ hT hneg hΓ => ?_⟩
  · simp only [Pi.add_apply]
    rw [mul_inv_rev, mul_smul, S_inv_smul, ind_smul ModularGroup.S (M⁻¹ • q0) q, S_inv_smul]
    linear_combination h1 q
  · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, sum_ind_mul]
    linear_combination h2 ℓ hT hneg hΓ - ell_out ℓ hΓ M

private theorem wordProp_mul_S_inv {M : SL(2, ℤ)} (hM : WordProp (Γ := Γ) M) :
    WordProp (Γ := Γ) (M * ModularGroup.S⁻¹) := by
  obtain ⟨a, n, h1, h2⟩ := wordProp_mul_S hM
  refine ⟨a, n, fun q => ?_, fun ℓ hT hneg hΓ => ?_⟩
  · have e : (M * ModularGroup.S⁻¹)⁻¹ • (q0 : Q) = (M * ModularGroup.S)⁻¹ • q0 := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul, S_inv_smul]
    rw [e]; exact h1 q
  · rw [← h2 ℓ hT hneg hΓ, show M * ModularGroup.S⁻¹ = -(M * ModularGroup.S) by
      rw [S_inv, mul_neg], hneg]

private theorem wordProp (M : SL(2, ℤ)) : WordProp (Γ := Γ) M := by
  have hM : M ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hM using Subgroup.closure_induction_right with
  | one => exact wordProp_one
  | mul_right x _ y hy ih =>
    rcases hy with rfl | rfl
    · exact wordProp_mul_S ih
    · exact wordProp_mul_T ih
  | mul_inv_cancel x _ y hy ih =>
    rcases hy with rfl | rfl
    · exact wordProp_mul_S_inv ih
    · exact wordProp_mul_T_inv ih

end Algebra
section Assembly

variable {Γ : Subgroup SL(2, ℤ)} [hn : Fact ((-1 : SL(2, ℤ)) ∈ Γ)]

local notation "Q" => SL(2, ℤ) ⧸ Γ

private theorem tendsto_T_zpow_smul (n : ℤ) :
    Tendsto (fun w : ℍ => (ModularGroup.T ^ n) • w) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have : UpperHalfPlane.im ∘ (fun w : ℍ => (ModularGroup.T ^ n) • w) = UpperHalfPlane.im := by
    funext w
    simp only [Function.comp_apply]
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
  rw [this]
  exact tendsto_comap

section LimitsAtCusps

variable {U : ℍ → ℂ} {L : SL(2, ℤ) → ℂ}
  (hL : ∀ σ : SL(2, ℤ), Tendsto (fun w : ℍ => U (σ • w)) atImInfty (𝓝 (L σ)))
include hL

private theorem lim_mul_T (X : SL(2, ℤ)) : L (X * ModularGroup.T) = L X := by
  refine tendsto_nhds_unique (hL _) ?_
  have : (fun w : ℍ => U ((X * ModularGroup.T) • w)) =
      (fun w : ℍ => U (X • w)) ∘ fun w : ℍ => (ModularGroup.T ^ (1 : ℤ)) • w := by
    funext w
    simp [mul_smul]
  rw [this]
  exact (hL X).comp (tendsto_T_zpow_smul 1)

private theorem lim_neg (X : SL(2, ℤ)) : L (-X) = L X := by
  refine tendsto_nhds_unique (hL _) ?_
  have : (fun w : ℍ => U ((-X) • w)) = fun w : ℍ => U (X • w) := by
    funext w
    rw [ModularGroup.SL_neg_smul]
  rw [this]
  exact hL X

end LimitsAtCusps

variable [Γ.FiniteIndex] (g : CuspForm Γ 2) {U : ℍ → ℂ}
  (hU : ModularCurve.HasEquivariantPrimitiveOf Γ g U)
include hU

omit hn in
private theorem lim_coe_mul {L : SL(2, ℤ) → ℂ}
    (hL : ∀ σ : SL(2, ℤ), Tendsto (fun w : ℍ => U (σ • w)) atImInfty (𝓝 (L σ)))
    (γ : Γ) (X : SL(2, ℤ)) :
    L ((γ : SL(2, ℤ)) * X) = L X + ModularCurve.periodOf Γ γ g := by
  refine tendsto_nhds_unique (hL _) ?_
  have : (fun w : ℍ => U (((γ : SL(2, ℤ)) * X) • w)) =
      fun w : ℍ => U (X • w) + ModularCurve.periodOf Γ γ g := by
    funext w
    rw [mul_smul, PoincareDualIntegrality.U_smul' g hU]
  rw [this]
  exact (hL X).add_const _

omit hn in
private theorem lim_mem_mul {L : SL(2, ℤ) → ℂ}
    (hL : ∀ σ : SL(2, ℤ), Tendsto (fun w : ℍ => U (σ • w)) atImInfty (𝓝 (L σ)))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (X : SL(2, ℤ)) :
    L (γ * X) = L X + ModularCurve.periodOf Γ ⟨γ, hγ⟩ g :=
  lim_coe_mul g hU hL ⟨γ, hγ⟩ X

omit hn in
private theorem lim_out_smul {L : SL(2, ℤ) → ℂ}
    (hL : ∀ σ : SL(2, ℤ), Tendsto (fun w : ℍ => U (σ • w)) atImInfty (𝓝 (L σ)))
    (M : SL(2, ℤ)) (q : Q) :
    L (Quotient.out (M • q))⁻¹ =
      L ((Quotient.out q)⁻¹ * M⁻¹) + ModularCurve.periodOf Γ (PoincareDualIntegrality.gam M q) g := by
  refine tendsto_nhds_unique (hL _) ?_
  have : (fun w : ℍ => U ((Quotient.out (M • q))⁻¹ • w)) =
      fun w : ℍ => U (((Quotient.out q)⁻¹ * M⁻¹) • w) + ModularCurve.periodOf Γ (PoincareDualIntegrality.gam M q) g := by
    funext w
    rw [PoincareDualIntegrality.U_out_inv_smul g hU M q w, mul_smul]
  rw [this]
  exact (hL _).add_const _

end Assembly
end PoincareDualSurjectivity

open PoincareDualSurjectivity in
/-- **Surjectivity of the Riemann bilinear pairing.** For a finite-index `Γ` containing `-1` and
any `δ ∈ Γ`, there is an integral parabolic homomorphism `φ` whose weighted edge pairing equals
the period at `δ` on every weight-two cusp form. -/
theorem exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    [Fintype (SL(2, ℤ) ⧸ Γ)]
    (γT γS : SL(2, ℤ) ⧸ Γ → Γ)
    (hT : ∀ q, ((γT q : Γ) : SL(2, ℤ)) =
      (Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q)
    (hS : ∀ q, ((γS q : Γ) : SL(2, ℤ)) =
      (Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q)
    (δ : Γ) :
    ∃ φ : Additive Γ →+ ℤ,
      ModularCurve.Period.IsParabolicHom Γ φ ∧
      ∀ (g : CuspForm Γ 2)
        (G : SL(2, ℤ) ⧸ Γ → ℂ → ℂ),
        (∀ q z, G q z = g ((Quotient.out q)⁻¹ • ofComplex z) /
          denom (((Quotient.out q)⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (ofComplex z) ^ 2) →
        Complex.I * ∑ q : SL(2, ℤ) ⧸ Γ,
              ((φ (Additive.ofMul (γT q)) : ℤ) : ℂ) *
                (∫ y in Set.Ioi (Real.sqrt 3 / 2), G q (-(1 / 2) + y * Complex.I)) +
            1 / 2 * ∑ q : SL(2, ℤ) ⧸ Γ,
              ((φ (Additive.ofMul (γS q)) : ℤ) : ℂ) *
                (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                  G q (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I))) =
          ModularCurve.periodOf Γ δ g := by
  classical
  have : Fact ((-1 : SL(2, ℤ)) ∈ Γ) := ⟨hneg⟩
  have hγT : ∀ q, γT q = PoincareDualIntegrality.gam ModularGroup.T q := fun q => Subtype.ext (hT q)
  have hγS : ∀ q, γS q = PoincareDualIntegrality.gam ModularGroup.S q := fun q => Subtype.ext (hS q)

  obtain ⟨a, n, hflux, hword⟩ := wordProp (Γ := Γ) (δ : SL(2, ℤ))
  have hδq0 : (δ : SL(2, ℤ))⁻¹ • (q0 : SL(2, ℤ) ⧸ Γ) = q0 :=
    smul_q0_of_mem (inv_mem δ.2)
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) ⧸ Γ → ℤ, ∀ q, c q = -a q :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : SL(2, ℤ) ⧸ Γ → ℤ, ∀ q, m q = -n q :=
    ⟨_, fun _ => rfl⟩
  have hfl : ∀ q, c (ModularGroup.S • q) - c q = m (ModularGroup.T • q) - m q := fun q => by
    have h := hflux q
    rw [hδq0, sub_self] at h
    rw [hc, hc, hm, hm]
    linear_combination -h

  obtain ⟨Z, hZ⟩ := exists_cocycle (Γ := Γ) c
  refine ⟨Z.hom, isParabolicHom_hom Z hZ hfl, fun g G hG => ?_⟩

  obtain ⟨U, hU⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ g
  choose L hL using hU.2.2.2
  have hGf : ∀ q, G q = slashC g (Quotient.out q)⁻¹ := fun q => funext fun z => hG q z

  obtain ⟨ray, hray⟩ : ∃ ray : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      ray q = ∫ y in Set.Ioi (Real.sqrt 3 / 2), G q (-(1 / 2) + y * Complex.I) := ⟨_, fun _ => rfl⟩
  obtain ⟨arc, harc⟩ : ∃ arc : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      arc q = ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
        G q (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      x q = U ((Quotient.out q)⁻¹ • PoincareDualIntegrality.rho) := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      y q = U ((Quotient.out q)⁻¹ • PoincareDualIntegrality.rho') := ⟨_, fun _ => rfl⟩
  obtain ⟨Lq, hLq⟩ : ∃ Lq : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      Lq q = L (Quotient.out q)⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨LS, hLS⟩ : ∃ LS : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      LS q = L ((Quotient.out q)⁻¹ * ModularGroup.S) := ⟨_, fun _ => rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      cc q = ((c q : ℤ) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      mm q = ((Z.em q : ℤ) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨PTi, hPTi⟩ : ∃ PTi : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      PTi q = ModularCurve.periodOf Γ (PoincareDualIntegrality.gam ModularGroup.T⁻¹ q) g := ⟨_, fun _ => rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ PS : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      PS q = ModularCurve.periodOf Γ (PoincareDualIntegrality.gam ModularGroup.S q) g := ⟨_, fun _ => rfl⟩
  obtain ⟨PU, hPU⟩ : ∃ PU : SL(2, ℤ) ⧸ Γ → ℂ, ∀ q,
      PU q = ModularCurve.periodOf Γ (PoincareDualIntegrality.gam (ModularGroup.S * ModularGroup.T)⁻¹ q) g :=
    ⟨_, fun _ => rfl⟩

  have haT : ∀ q, ((Z.hom (Additive.ofMul (PoincareDualIntegrality.gam ModularGroup.T q)) : ℤ) : ℂ) =
      cc q - cc ((ModularGroup.S * ModularGroup.T) • q) + mm (ModularGroup.T • q) - mm q := by
    intro q
    rw [Cocycle.hom_gam_T hZ, hcc, hcc, hmm, hmm]
    push_cast
    ring
  have haS : ∀ q, ((Z.hom (Additive.ofMul (PoincareDualIntegrality.gam ModularGroup.S q)) : ℤ) : ℂ) =
      mm (ModularGroup.S • q) - mm q := by
    intro q
    rw [Cocycle.hom_gam_S hZ, hmm, hmm]
    push_cast
    ring
  simp only [hγT, hγS, ← hray, ← harc, haT, haS]

  have hrayv : ∀ q, Complex.I * ray q = Lq q - x q := fun q => by
    rw [hray, hGf q, hLq, hx]
    exact PoincareDualIntegrality.I_mul_integral_ray' g _ hU.1 (hL _)
  have harcv : ∀ q, arc q = x q - y q := fun q => by
    rw [harc, hGf q, hx, hy]
    exact PoincareDualIntegrality.integral_arc' g _ hU.1

  have hR1 : ∀ q, Lq (ModularGroup.T⁻¹ • q) = Lq q + PTi q := fun q => by
    rw [hLq, hLq, hPTi, lim_out_smul g hU hL, inv_inv, lim_mul_T hL]
  have hx1 : ∀ q, x (ModularGroup.T⁻¹ • q) = y q + PTi q := fun q => by
    rw [hx, hy, hPTi, PoincareDualIntegrality.U_out_inv_smul g hU, inv_inv, PoincareDualIntegrality.T_smul_rho]
  have hx2 : ∀ q, x (ModularGroup.S • q) = y q + PS q := fun q => by
    rw [hx, hy, hPS, PoincareDualIntegrality.U_out_inv_smul g hU ModularGroup.S q PoincareDualIntegrality.rho,
      inv_smul_eq_iff.mpr PoincareDualIntegrality.S_smul_rho'.symm]
  have hy2 : ∀ q, y (ModularGroup.S • q) = x q + PS q := fun q => by
    rw [hy, hx, hPS, PoincareDualIntegrality.U_out_inv_smul g hU ModularGroup.S q PoincareDualIntegrality.rho',
      inv_smul_eq_iff.mpr PoincareDualIntegrality.S_smul_rho.symm]
  have hR3 : ∀ q, Lq ((ModularGroup.S * ModularGroup.T)⁻¹ • q) = LS q + PU q := fun q => by
    rw [hLq, hLS, hPU, lim_out_smul g hU hL, inv_inv, ← mul_assoc, lim_mul_T hL]
  have hx3 : ∀ q, x ((ModularGroup.S * ModularGroup.T)⁻¹ • q) = x q + PU q := fun q => by
    rw [hx, hx, hPU, PoincareDualIntegrality.U_out_inv_smul g hU, inv_inv, mul_smul, PoincareDualIntegrality.T_smul_rho, PoincareDualIntegrality.S_smul_rho']

  have E1 : Complex.I * ∑ q : SL(2, ℤ) ⧸ Γ,
        (cc q - cc ((ModularGroup.S * ModularGroup.T) • q) + mm (ModularGroup.T • q) - mm q) * ray q =
      ∑ q : SL(2, ℤ) ⧸ Γ, cc q * (Lq q - x q) -
        ∑ q : SL(2, ℤ) ⧸ Γ,
          cc ((ModularGroup.S * ModularGroup.T) • q) * (Lq q - x q) +
        ∑ q : SL(2, ℤ) ⧸ Γ, mm (ModularGroup.T • q) * (Lq q - x q) -
        ∑ q : SL(2, ℤ) ⧸ Γ, mm q * (Lq q - x q) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_left_comm, hrayv]
    ring
  have E2a : ∑ q : SL(2, ℤ) ⧸ Γ,
        cc ((ModularGroup.S * ModularGroup.T) • q) * (Lq q - x q) =
      ∑ q : SL(2, ℤ) ⧸ Γ, cc q * (LS q - x q) := by
    rw [← Equiv.sum_comp (MulAction.toPerm (ModularGroup.S * ModularGroup.T)⁻¹)
      (fun q => cc ((ModularGroup.S * ModularGroup.T) • q) * (Lq q - x q))]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [MulAction.toPerm_apply]
    rw [smul_inv_smul, hR3, hx3]
    ring
  have E2b : ∑ q : SL(2, ℤ) ⧸ Γ, mm (ModularGroup.T • q) * (Lq q - x q) =
      ∑ q : SL(2, ℤ) ⧸ Γ, mm q * (Lq q - y q) := by
    rw [← Equiv.sum_comp (MulAction.toPerm ModularGroup.T⁻¹)
      (fun q => mm (ModularGroup.T • q) * (Lq q - x q))]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [MulAction.toPerm_apply]
    rw [smul_inv_smul, hR1, hx1]
    ring
  have E3 : ∑ q : SL(2, ℤ) ⧸ Γ, (mm (ModularGroup.S • q) - mm q) * arc q =
      ∑ q : SL(2, ℤ) ⧸ Γ, mm (ModularGroup.S • q) * (x q - y q) -
        ∑ q : SL(2, ℤ) ⧸ Γ, mm q * (x q - y q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [harcv]
    ring
  have E3a : ∑ q : SL(2, ℤ) ⧸ Γ, mm (ModularGroup.S • q) * (x q - y q) =
      -∑ q : SL(2, ℤ) ⧸ Γ, mm q * (x q - y q) := by
    rw [← Equiv.sum_comp (MulAction.toPerm ModularGroup.S)
      (fun q => mm (ModularGroup.S • q) * (x q - y q)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [MulAction.toPerm_apply]
    rw [PoincareDualIntegrality.S_smul_S_smul, hx2, hy2]
    ring
  have E5 : ∑ q : SL(2, ℤ) ⧸ Γ, cc q * (Lq q - x q) -
        ∑ q : SL(2, ℤ) ⧸ Γ, cc q * (LS q - x q) =
      ∑ q : SL(2, ℤ) ⧸ Γ, (a q : ℂ) * (LS q - Lq q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hcc, hc]
    push_cast
    ring
  have E6 : ∑ q : SL(2, ℤ) ⧸ Γ, mm q * (Lq q - y q) -
        ∑ q : SL(2, ℤ) ⧸ Γ, mm q * (Lq q - x q) =
      ∑ q : SL(2, ℤ) ⧸ Γ, mm q * (x q - y q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring

  have hΓ : ∀ γ, γ ∈ Γ → ∀ X : SL(2, ℤ),
      L (γ * X * ModularGroup.S) - L (γ * X) = L (X * ModularGroup.S) - L X := by
    intro γ hγ X
    rw [mul_assoc, lim_mem_mul g hU hL hγ (X * ModularGroup.S), lim_mem_mul g hU hL hγ X]
    ring
  have Wd : L δ - L 1 =
      ∑ q : SL(2, ℤ) ⧸ Γ, (a q : ℂ) * (LS q - Lq q) := by
    rw [hword L (lim_mul_T hL) (lim_neg hL) hΓ]
    exact Finset.sum_congr rfl fun q _ => by rw [hLS, hLq]
  have E7 : ModularCurve.periodOf Γ δ g = L δ - L 1 := by
    have h := lim_coe_mul g hU hL δ 1
    rw [mul_one] at h
    linear_combination -h
  linear_combination E1 + (1 / 2 : ℂ) * E3 - E2a + E2b + (1 / 2 : ℂ) * E3a + E5 + E6 - Wd - E7

end ModularCurve

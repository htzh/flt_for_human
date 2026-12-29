/-
  Hecke/diamond double-coset arithmetic.

  The pure `SL₂(ℤ)` matrix calculations behind the diamond-lift engine and the
  Hecke-compositum cocycle:

  * `Gamma0_mul_le`, `neZero_mul`;
  * `exists_coprime_lift`: lift a residue class coprime to `M` to one coprime to
    `M * ℓ` while keeping its value modulo `M`;
  * `exists_gammas`: the pair `γ ∈ Γ₀(Mℓ)`, `γ' ∈ Γ₀(M)` agreeing modulo `M`
    and satisfying `diag(ℓ) γ = γ' diag(ℓ)`;
  * `cocycle`: the `Γ_H(M)`-level cocycle `γ₁` for
    `Γ_H(M) ⊓ Γ₀(Mℓ)` (`DiamondLift.XH.cocycle`'s old location);
  * `conj_hyp_top`: the conjugate of a `Γ' ≤ Γ₀(t)` element by the diagonal
    `diag(t, 1)` (the pin's `conj_hyp_top`).

  These declarations used to be private/inline in
  `ModularCurve/HeckeCompositum.lean`,
  `ModularCurve/XH/DiamondLiftPrelude.lean` and
  `ModularCurve/XH/DiamondLift.lean`; the old modules keep thin aliases where
  their public names are consumed.  This module imports no `ModularCurve` or
  `ModularForms` geometry; only the base `heckeDiagMatrix` definition is used.
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Tactic
public import FLTForHuman.NumberTheory.ModularForms.CongruenceSubgroupOrder
public import FLTForHuman.Modular.Algebra.CongruenceFactorization
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.Modular.Algebra.HeckeMatrix

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup
open Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace Modular.Algebra

namespace HeckeDoubleCosets

/-! ## Level inclusions -/

theorem Gamma0_mul_le (M ℓ : ℕ) : Gamma0 (M * ℓ) ≤ Gamma0 M := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  have := congrArg (ZMod.castHom (dvd_mul_right M ℓ) (ZMod M)) hA
  rwa [map_intCast, map_zero] at this

theorem neZero_mul (M ℓ : ℕ) [NeZero M] [NeZero ℓ] : NeZero (M * ℓ) :=
  ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ)⟩

/-! ## The diagonal Hecke matrix relation -/

private theorem mapGL_coe_eq (s : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ s : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      = (s : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ) := rfl

/-- The diagonal Hecke matrix `!![ℓ, 0; 0, 1]` intertwines `γ` and `γ₁` when their
entries differ by the `ℓ`-scaling of the cocycle. -/
theorem heckeDiagMatrix_mul_eq {ℓ : ℕ} (hℓ : ℓ ≠ 0) {γ γ₁ : SL(2, ℤ)}
    (h00 : γ₁ 0 0 = γ 0 0) (h01 : γ₁ 0 1 = (ℓ : ℤ) * γ 0 1)
    (h10 : (ℓ : ℤ) * γ₁ 1 0 = γ 1 0) (h11 : γ₁ 1 1 = γ 1 1) :
    heckeDiagMatrix ℓ * Matrix.SpecialLinearGroup.mapGL ℝ γ
      = Matrix.SpecialLinearGroup.mapGL ℝ γ₁ * heckeDiagMatrix ℓ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_coe_eq, mapGL_coe_eq, val_heckeDiagMatrix hℓ]
  have e10 : ((γ 1 0 : ℤ) : ℝ) = (ℓ : ℝ) * ((γ₁ 1 0 : ℤ) : ℝ) := by
    rw [← h10]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h11, e10, mul_comm]

/-! ## Coprime lifts and the Hecke diagonal pair -/

theorem exists_coprime_lift (M ℓ : ℕ) [NeZero M] [NeZero ℓ] {d : ℕ} (hd : d.Coprime M) :
    ∃ d' : ℕ, d'.Coprime (M * ℓ) ∧ (d' : ZMod M) = d := by
  have := neZero_mul M ℓ
  obtain ⟨u', hu'⟩ := ZMod.unitsMap_surjective (dvd_mul_right M ℓ) (ZMod.unitOfCoprime d hd)
  refine ⟨(u' : ZMod (M * ℓ)).val, ZMod.val_coe_unit_coprime u', ?_⟩
  rw [ZMod.natCast_val, ← ZMod.unitsMap_val (dvd_mul_right M ℓ), hu', ZMod.coe_unitOfCoprime]

/-- Choose `γ ∈ Γ₀(Mℓ)` and `γ' ∈ Γ₀(M)` with the same top-left entry modulo
`M` and satisfying `diag(ℓ) γ = γ' diag(ℓ)`. -/
theorem exists_gammas (M ℓ : ℕ) [NeZero M] [NeZero ℓ] {d : ℕ} (hd : d.Coprime M) :
    ∃ γ γ' : SL(2, ℤ), γ ∈ Gamma0 (M * ℓ) ∧ γ' ∈ Gamma0 M ∧
      ((γ 0 0 : ℤ) : ZMod M) = d ∧ ((γ' 0 0 : ℤ) : ZMod M) = d ∧
      heckeDiagMatrix ℓ * Matrix.SpecialLinearGroup.mapGL ℝ γ
        = Matrix.SpecialLinearGroup.mapGL ℝ γ' * heckeDiagMatrix ℓ := by
  obtain ⟨d', hd', hdd⟩ := exists_coprime_lift M ℓ hd
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hd'
  rw [Nat.cast_mul] at huv
  have hdet : Matrix.det !![(d' : ℤ), -v; (M : ℤ) * ℓ, u] = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination huv
  have hdet' : Matrix.det !![(d' : ℤ), -(v * ℓ); (M : ℤ), u] = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination huv
  let γ : SL(2, ℤ) := ⟨!![(d' : ℤ), -v; (M : ℤ) * ℓ, u], hdet⟩
  let γ' : SL(2, ℤ) := ⟨!![(d' : ℤ), -(v * ℓ); (M : ℤ), u], hdet'⟩
  have hγ : γ ∈ Gamma0 (M * ℓ) := by
    rw [Gamma0_mem]
    show ((((M : ℤ) * ℓ : ℤ)) : ZMod (M * ℓ)) = 0
    rw [← Nat.cast_mul, Int.cast_natCast, ZMod.natCast_self]
  have hγ' : γ' ∈ Gamma0 M := by
    rw [Gamma0_mem]
    show (((M : ℤ)) : ZMod M) = 0
    rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨γ, γ', hγ, hγ', ?_, ?_, ?_⟩
  · show (((d' : ℤ)) : ZMod M) = (d : ZMod M)
    rw [Int.cast_natCast, hdd]
  · show (((d' : ℤ)) : ZMod M) = (d : ZMod M)
    rw [Int.cast_natCast, hdd]
  · refine heckeDiagMatrix_mul_eq (NeZero.ne ℓ) rfl ?_ ?_ rfl
    · show -((v : ℤ) * ℓ) = (ℓ : ℤ) * (-v)
      ring
    · show (ℓ : ℤ) * (M : ℤ) = (M : ℤ) * ℓ
      ring

/-! ## The `Γ_H(M)` cocycle and the top-level conjugate -/

theorem cocycle (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    ∀ γ ∈ CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ), ∃ γ₁ ∈ CohCarrier.GammaH M H,
    γ₁ 0 0 = γ 0 0 ∧ γ₁ 0 1 = (ℓ : ℤ) * γ 0 1 ∧ (ℓ : ℤ) * γ₁ 1 0 = γ 1 0 ∧ γ₁ 1 1 = γ 1 1 := by
  intro γ hγ
  obtain ⟨hγH, hγ0⟩ := Subgroup.mem_inf.mp hγ
  obtain ⟨hγ0M, hunit⟩ := CohCarrier.mem_GammaH_iff.mp hγH
  have hdet : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [Matrix.det_fin_two] at this
  have hMℓc : ((M * ℓ : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ0)
  obtain ⟨c', hc'⟩ := hMℓc
  rw [Nat.cast_mul] at hc'
  have hdet' : Matrix.det !![(γ 0 0 : ℤ), (ℓ : ℤ) * γ 0 1; (M : ℤ) * c', γ 1 1] = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination hdet + (γ 0 1 : ℤ) * hc'
  let γ₁ : SL(2, ℤ) := ⟨!![(γ 0 0 : ℤ), (ℓ : ℤ) * γ 0 1; (M : ℤ) * c', γ 1 1], hdet'⟩
  have h0 : γ₁ ∈ Gamma0 M := by
    rw [Gamma0_mem]
    show (((M : ℤ) * c' : ℤ) : ZMod M) = 0
    push_cast; rw [ZMod.natCast_self, zero_mul]
  have h1 : γ₁ ∈ CohCarrier.GammaH M H := by
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨h0, ?_⟩
    have hu : CohCarrier.gamma0Units M ⟨γ₁, h0⟩ = CohCarrier.gamma0Units M ⟨γ, hγ0M⟩ := by
      refine Units.ext ?_
      simp only [CohCarrier.val_gamma0Units, MonoidHom.coe_mk, OneHom.coe_mk, Gamma0Map]
      simp [γ₁]
    rw [hu]
    exact hunit
  refine ⟨γ₁, h1, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · show (ℓ : ℤ) * ((M : ℤ) * c') = γ 1 0
    linear_combination -hc'
  · rfl

theorem conj_hyp_top {Γ' : Subgroup SL(2, ℤ)} (t : ℕ) [NeZero t] (h : Γ' ≤ Gamma0 t) :
    ∀ γ ∈ Γ', ∃ γ₁ ∈ (⊤ : Subgroup SL(2, ℤ)),
      γ₁ 0 0 = γ 0 0 ∧ γ₁ 0 1 = (t : ℤ) * γ 0 1 ∧ (t : ℤ) * γ₁ 1 0 = γ 1 0 ∧ γ₁ 1 1 = γ 1 1 := by
  intro γ hγ
  obtain ⟨k, hk⟩ := (mem_Gamma0_iff_dvd t γ).mp (h hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at this
    linarith
  refine ⟨⟨!![γ 0 0, (t : ℤ) * γ 0 1; k, γ 1 1], ?_⟩, Subgroup.mem_top _, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    rw [hk] at hdet
    linear_combination hdet
  all_goals simp [hk]

/-! ## Pushing a `Γ₀(N)` element through the diagonal Hecke matrix -/

private theorem det_eq (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

/-- Conjugate a `Γ₀(N)`-element along `diag(N, 1)`: `c = N e` gives
`!![a, N b; e, d]`. -/
def conjSL {p : ℕ} (g : SL(2, ℤ)) (e : ℤ) (he : g 1 0 = p * e) : SL(2, ℤ) :=
  ⟨!![g 0 0, p * g 0 1; e, g 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination det_eq g + g 0 1 * he⟩

private theorem mapGL_conjSL {p : ℕ} (g : SL(2, ℤ)) (e : ℤ) (he : g 1 0 = p * e) :
    ((mapGL ℝ (conjSL g e he) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(g 0 0 : ℝ), (p : ℝ) * (g 0 1 : ℝ); (e : ℝ), (g 1 1 : ℝ)] := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  change Matrix.map (conjSL g e he : Matrix (Fin 2) (Fin 2) ℤ) (Int.castRingHom ℝ) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, conjSL]

private theorem heckeDiagMatrix_mul_mapGL {p : ℕ} (hp : p ≠ 0) (g : SL(2, ℤ)) (e : ℤ)
    (he : g 1 0 = p * e) :
    heckeDiagMatrix p * mapGL ℝ g = mapGL ℝ (conjSL g e he) * heckeDiagMatrix p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    mapGL_conjSL g e he, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, hp]
  all_goals first
    | (have := congrArg (Int.cast : ℤ → ℝ) he; push_cast at this ⊢; linear_combination this)
    | (have := congrArg (Int.cast : ℤ → ℝ) he; push_cast at this ⊢; linear_combination -this)
    | ring1

private theorem conjSL_apply_one_zero {p : ℕ} (g : SL(2, ℤ)) (e : ℤ) (he : g 1 0 = p * e) :
    conjSL g e he 1 0 = e := rfl

private theorem conjSL_apply_one_one {p : ℕ} (g : SL(2, ℤ)) (e : ℤ) (he : g 1 0 = p * e) :
    conjSL g e he 1 1 = g 1 1 := rfl

/-- A `Γ₀(N)`-element can be pushed through `heckeDiagMatrix N`, with the
denominator matching. -/
theorem exists_sl2_heckeDiagMatrix_smul_eq (N : ℕ) [NeZero N]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    ∃ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (∀ τ : UpperHalfPlane,
        ModularForm.heckeDiagMatrix N • γ • τ
          = γ' • ModularForm.heckeDiagMatrix N • τ) ∧
      ∀ τ : UpperHalfPlane,
        UpperHalfPlane.denom (γ' : Matrix.GeneralLinearGroup (Fin 2) ℝ)
          (((ModularForm.heckeDiagMatrix N • τ : UpperHalfPlane)) : ℂ)
        = UpperHalfPlane.denom (γ : Matrix.GeneralLinearGroup (Fin 2) ℝ) (τ : ℂ) := by
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨e, he⟩ : (N : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  refine ⟨conjSL γ e he, fun τ => ?_, fun τ => ?_⟩
  · have h1 : ModularForm.heckeDiagMatrix N • γ • τ
        = (ModularForm.heckeDiagMatrix N * Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ := by
      rw [mul_smul]; rfl
    rw [h1, heckeDiagMatrix_mul_mapGL hN γ e he, mul_smul]; rfl
  · rw [ModularGroup.denom_apply, ModularGroup.denom_apply,
      ModularForm.coe_heckeDiagMatrix_smul hN]
    have heC := congrArg (Int.cast : ℤ → ℂ) he
    push_cast at heC
    rw [conjSL_apply_one_zero, conjSL_apply_one_one]
    linear_combination (-(τ : ℂ)) * heC

end HeckeDoubleCosets

end Modular.Algebra

end

/-
# The Abel fibre sum and its behaviour under inversion

For a function `F : ℍ → ℂ` and a value `t : ℂ`, the fibre sum `abelFibreSumOf Γ F t` is the
period sum over the fibre of `F` above `t`: the sum, over the `Γ`-orbits of `ℍ`, of the segment
functional `phiSeg Γ τ = ∫_I^τ`, weighted by the multiplicity of the value `t` at `τ` divided by
the orbifold index of `τ`.  The weight `valueMultiplicity F t τ` is the order of vanishing of
`F − t` at `τ`, read as a natural number and hence `0` away from a zero of positive order, and
`orbifoldIndexOf Γ τ` is half the order of the stabiliser of `τ` in `Γ ⊔ ⟨−1⟩`.

The rows below are the behaviour of that sum under inverting the function and the value:

* `meromorphicOrderAt_inv_sub_inv`: for `t ≠ 0`, a zero of `F − t` of order `n > 0` at `τ` is a
  zero of `F⁻¹ − t⁻¹` of the same order `n` at `τ`;
* `valueMultiplicity_inv`: the `ℕ`-level form,
  `valueMultiplicity F⁻¹ t⁻¹ τ = valueMultiplicity F t τ` for `t ≠ 0`, with no hypothesis on `F`
  and none on `τ`;
* `abelFibreSumOf_inv`: the fibre sum of `F⁻¹` above `t⁻¹` equals the fibre sum of `F` above `t`;
* `abelFibreSumOf_inv'`: the same equality with `t` and `t⁻¹` interchanged, i.e. with the inverse
  on the value of the left-hand side.

Nothing here is analytic: no meromorphy of `F`, no finiteness of its order, and no
`Γ`-invariance are assumed, because the multiplicity is `meromorphicOrderAt` truncated at `0` and
each identity is proved pointwise in `τ`.  The first row rests on the factorisation
`F⁻¹ − t⁻¹ = −(F − t) · (F · t)⁻¹` on a punctured neighbourhood of `τ` where `F` does not vanish.

  spec-pin: Definitions/Def_ModularCurve_AbelFibreSumOf.lean
  spec-pin: Definitions/Def_ModularCurve_AbelFibreSum.lean
  spec-pin: Theorems/Thm_ModularCurve_abelFibreSumOf_inv.lean
  spec-pin: P2M/Sol/S_ModularCurve_abelFibreSumOf_inv.lean
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups BigOperators Topology

namespace ModularCurve

namespace FibreSum

/-! ### The fibre-sum vocabulary -/

section

variable (Γ : Subgroup SL(2, ℤ))

/-- The segment period functional `∫_I^τ`, for an arbitrary `Γ ≤ SL(2, ℤ)`. -/
def phiSeg (τ : ℍ) : Module.Dual ℂ (CuspForm Γ 2) :=
  periodAlongOf Γ UpperHalfPlane.I τ

/-- The order of vanishing of `F − t` at `τ`, as a natural number: `0` where `F − t` does not
vanish or has a pole. -/
def valueMultiplicity (F : ℍ → ℂ) (t : ℂ) (τ : ℍ) : ℕ :=
  (meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ)).untop₀.toNat

/-- Half the order of the stabiliser of `τ` in `Γ ⊔ ⟨−1⟩`: the orbifold index of the point `τ` of
the modular curve of `Γ`. -/
def orbifoldIndexOf (τ : ℍ) : ℕ :=
  Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) / 2

/-- The orbifold index as half the order of the stabiliser. -/
theorem orbifoldIndexOf_def (τ : ℍ) :
    orbifoldIndexOf Γ τ =
      Nat.card (MulAction.stabilizer
        (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) / 2 :=
  rfl

/-- The period sum of `Φ` over the fibre of `F` above `t`, weighted by local multiplicity over
orbifold index: for an arbitrary `Γ ≤ SL(2, ℤ)`, the sum of `phiSeg Γ τ` over the `Γ`-orbits of
`ℍ`, with weight `valueMultiplicity F t τ / orbifoldIndexOf Γ τ`. -/
def abelFibreSumOf (F : ℍ → ℂ) (t : ℂ) :
    Module.Dual ℂ (CuspForm Γ 2) :=
  ∑ᶠ ξ : Quotient (MulAction.orbitRel Γ ℍ),
    ((valueMultiplicity F t ξ.out : ℂ) / (orbifoldIndexOf Γ ξ.out : ℂ)) • phiSeg Γ ξ.out

/-- `abelFibreSumOf` unfolded. -/
theorem abelFibreSumOf_def (F : ℍ → ℂ) (t : ℂ) :
    abelFibreSumOf Γ F t =
      ∑ᶠ ξ : Quotient (MulAction.orbitRel Γ ℍ),
        ((valueMultiplicity F t ξ.out : ℂ) / (orbifoldIndexOf Γ ξ.out : ℂ)) •
          periodAlongOf Γ UpperHalfPlane.I ξ.out :=
  rfl

/-! ### The value multiplicity -/

end

/-- `valueMultiplicity` unfolded. -/
theorem valueMultiplicity_def (F : ℍ → ℂ) (t : ℂ) (τ : ℍ) :
    valueMultiplicity F t τ =
      (meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ)).untop₀.toNat :=
  rfl

/-- A point where `F − t` vanishes identically in a punctured neighbourhood contributes `0`. -/
theorem valueMultiplicity_of_eq_top {F : ℍ → ℂ} {t : ℂ} {τ : ℍ}
    (h : meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) = ⊤) :
    valueMultiplicity F t τ = 0 := by
  simp [valueMultiplicity, h]

/-- A point where `F − t` has finite order `n` contributes `n`. -/
theorem valueMultiplicity_of_eq_coe {F : ℍ → ℂ} {t : ℂ} {τ : ℍ} {n : ℕ}
    (h : meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) = ((n : ℤ) : WithTop ℤ)) :
    valueMultiplicity F t τ = n := by
  simp [valueMultiplicity, h]

/-! ### Inversion of the function and of the value -/

/-- A zero of `F − t` of order `n > 0` at `τ` is a zero of `F⁻¹ − t⁻¹` of the same order, for
`t ≠ 0`: the two functions agree on a punctured neighbourhood of `τ` with
`−(F − t) · (F · t)⁻¹`, whose order is `n + (−(0 + 0)) = n`. -/
theorem meromorphicOrderAt_inv_sub_inv {F : ℍ → ℂ} {t : ℂ} (ht : t ≠ 0) {τ : ℍ} {n : ℤ}
    (hn : 0 < n)
    (h : meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) = n) :
    meromorphicOrderAt (fun z : ℂ => (F (ofComplex z))⁻¹ - t⁻¹) (τ : ℂ) = n := by
  classical
  have hGm : MeromorphicAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) := by
    by_contra hc
    have h0 : ((n : ℤ) : WithTop ℤ) = 0 := by
      rw [← h]
      exact meromorphicOrderAt_of_not_meromorphicAt hc
    have hn0 : n = 0 := by exact_mod_cast h0
    exact absurd hn0 hn.ne'
  have hct : meromorphicOrderAt (fun _ : ℂ => t) (τ : ℂ) = 0 := by
    simp [meromorphicOrderAt_const, ht]
  have hsmul : (fun z : ℂ => (F (ofComplex z) - t) + t) = fun z : ℂ => F (ofComplex z) :=
    funext fun z => by ring
  have hg0 : meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = 0 := by
    rw [← hsmul]
    refine (meromorphicOrderAt_add_eq_right_of_lt hGm ?_).trans hct
    rw [hct, h]
    exact_mod_cast hn
  have hgm : MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) := by
    rw [← hsmul]
    exact hGm.add (MeromorphicAt.const t _)
  have hgne : ∀ᶠ z in 𝓝[≠] (τ : ℂ), F (ofComplex z) ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hgm).1 (by rw [hg0]; exact WithTop.zero_ne_top)
  have heq : (fun z : ℂ => (F (ofComplex z))⁻¹ - t⁻¹) =ᶠ[𝓝[≠] (τ : ℂ)]
      (-(fun z : ℂ => F (ofComplex z) - t)) * (fun z : ℂ => F (ofComplex z) * t)⁻¹ := by
    filter_upwards [hgne] with z hz
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply]
    rw [inv_sub_inv hz ht, div_eq_mul_inv]
    ring
  have hgt : MeromorphicAt (fun z : ℂ => F (ofComplex z) * t) (τ : ℂ) :=
    hgm.mul (MeromorphicAt.const t _)
  have hgt0 : meromorphicOrderAt (fun z : ℂ => F (ofComplex z) * t) (τ : ℂ) = 0 := by
    have hmul := meromorphicOrderAt_mul (f := fun z : ℂ => F (ofComplex z))
      (g := fun _ : ℂ => t) hgm (MeromorphicAt.const t _)
    rw [hg0, hct, add_zero] at hmul
    exact hmul
  have hprod : meromorphicOrderAt
      ((-(fun z : ℂ => F (ofComplex z) - t)) * (fun z : ℂ => F (ofComplex z) * t)⁻¹)
      (τ : ℂ) = n := by
    rw [meromorphicOrderAt_mul hGm.neg hgt.inv, ← meromorphicOrderAt_neg, h,
      meromorphicOrderAt_inv, hgt0]
    simp
  rw [meromorphicOrderAt_congr heq]
  exact hprod

/-- `F⁻¹` has at every `τ` the same multiplicity above `t⁻¹` as `F` above `t`, for `t ≠ 0` and
with no hypothesis on `F`. -/
theorem valueMultiplicity_inv (F : ℍ → ℂ) {t : ℂ} (ht : t ≠ 0) (τ : ℍ) :
    valueMultiplicity (fun τ : ℍ => (F τ)⁻¹) t⁻¹ τ = valueMultiplicity F t τ := by
  have key : ∀ (F : ℍ → ℂ) (t : ℂ), t ≠ 0 → ∀ τ : ℍ, valueMultiplicity F t τ ≠ 0 →
      valueMultiplicity (fun τ : ℍ => (F τ)⁻¹) t⁻¹ τ = valueMultiplicity F t τ := by
    intro F t ht τ hm
    cases ho : meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) using
      WithTop.recTopCoe with
    | top => exact absurd (valueMultiplicity_of_eq_top ho) hm
    | coe k =>
      have hk : 0 < k := by
        by_contra hk
        push Not at hk
        apply hm
        rw [valueMultiplicity_def, ho]
        simp [Int.toNat_eq_zero.2 hk]
      have hk' : ((k.toNat : ℤ) : WithTop ℤ) = (k : WithTop ℤ) := by
        rw [Int.toNat_of_nonneg hk.le]
      have h1 : valueMultiplicity F t τ = k.toNat := valueMultiplicity_of_eq_coe (by rw [hk', ho])
      have h2 := meromorphicOrderAt_inv_sub_inv (F := F) ht hk ho
      have h3 : valueMultiplicity (fun τ : ℍ => (F τ)⁻¹) t⁻¹ τ = k.toNat :=
        valueMultiplicity_of_eq_coe (by rw [hk', h2])
      rw [h1, h3]
  by_cases hm : valueMultiplicity F t τ = 0
  · by_cases hm' : valueMultiplicity (fun τ : ℍ => (F τ)⁻¹) t⁻¹ τ = 0
    · rw [hm, hm']
    · have h : valueMultiplicity (fun τ : ℍ => ((F τ)⁻¹)⁻¹) t⁻¹⁻¹ τ =
          valueMultiplicity (fun τ : ℍ => (F τ)⁻¹) t⁻¹ τ :=
        key (fun τ : ℍ => (F τ)⁻¹) t⁻¹ (inv_ne_zero ht) τ hm'
      have h' : valueMultiplicity F t τ = valueMultiplicity (fun τ : ℍ => (F τ)⁻¹) t⁻¹ τ := by
        simpa only [inv_inv] using h
      rw [hm] at h'
      exact absurd h'.symm hm'
  · exact key F t ht τ hm

/-- The fibre sum of `F⁻¹` above `t⁻¹` is the fibre sum of `F` above `t`, for `t ≠ 0`: since
`valueMultiplicity_inv` is an identity at every point, the two sums over the orbit quotient agree
term by term and the orbifold weights cancel. -/
theorem abelFibreSumOf_inv (Γ : Subgroup SL(2, ℤ)) (F : ℍ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    abelFibreSumOf Γ (fun τ : ℍ => (F τ)⁻¹) t⁻¹ = abelFibreSumOf Γ F t := by
  simp only [abelFibreSumOf_def, valueMultiplicity_inv F ht]

/-- The inversion relation with `t` and `t⁻¹` interchanged, i.e. with the inverse on the value of
the left-hand side: `abelFibreSumOf_inv` after substituting `t ↦ t⁻¹`. -/
theorem abelFibreSumOf_inv' (Γ : Subgroup SL(2, ℤ)) (F : ℍ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    abelFibreSumOf Γ (fun τ : ℍ => (F τ)⁻¹) t = abelFibreSumOf Γ F t⁻¹ := by
  simpa using abelFibreSumOf_inv (Γ := Γ) (F := F) (t := t⁻¹) (inv_ne_zero ht)

end FibreSum

end ModularCurve

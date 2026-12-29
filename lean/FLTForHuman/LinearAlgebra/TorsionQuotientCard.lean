/-
# The torsion of a quotient by a `ℤ`-lattice

Let `V` be a vector space over a field of characteristic zero and `Λ ⊆ V` a finitely generated free
`ℤ`-submodule.  Then the `n`-torsion of `V ⧸ Λ` has `n ^ rank Λ` elements.

**The route.**  Division by `n` is available on `V` because `K` has characteristic zero, so the
quotient map `V → V ⧸ Λ` sends `Λ` into the `n`-torsion of `V ⧸ Λ`: the class of `x ∈ Λ` is killed
by `n` since `n • (x/n) = x ∈ Λ`.  That assignment is `ℤ`-linear, and it is onto — a class killed by
`n` is the class of an `x` with `n • x ∈ Λ`, so it is the image of `n • x`.  Its kernel is exactly
`nΛ`, so it induces an isomorphism `Λ ⧸ nΛ ≃ (V ⧸ Λ)[n]`, and `Λ ⧸ nΛ` has `n ^ rank Λ` elements
because `Λ` is free.  This is the quotient-lattice half of the count of the torsion of `Pic⁰`, with
no appeal to the uniformization.

Wire: `spec/check_port.py` diffs every public declaration of this module against the pin files
named by the `spec-pin:` lines below.

spec-pin: Theorems/Thm_Submodule_natCard_torsionBy_quotient_eq_pow_finrank.lean
spec-pin: P2M/Sol/S_Submodule_natCard_torsionBy_quotient_eq_pow_finrank.lean
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Submodule

universe u v

section

variable {K : Type u} [DivisionRing K] [CharZero K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Division by `n` on the ambient space, as an additive map: `v ↦ n⁻¹ • v`.  It exists because a
field of characteristic zero has `n ≠ 0` for `n ≠ 0`. -/
private def divN (n : ℕ) : V →+ V :=
  DistribSMul.toAddMonoidHom V ((n : K)⁻¹)

private theorem natCast_smul_divN {n : ℕ} (hn : n ≠ 0) (v : V) :
    (n : ℤ) • divN (K := K) n v = v := by
  have hK : (n : K) ≠ 0 := by exact_mod_cast hn
  simp only [divN, DistribSMul.toAddMonoidHom_apply]
  rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hK, one_smul]

private theorem divN_natCast_smul {n : ℕ} (hn : n ≠ 0) (v : V) :
    divN (K := K) n ((n : ℤ) • v) = v := by
  have hK : (n : K) ≠ 0 := by exact_mod_cast hn
  simp only [divN, DistribSMul.toAddMonoidHom_apply]
  rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hK, one_smul]

/-- Division by `n`, read in the quotient `V ⧸ Λ`: it lands in the `n`-torsion because the class of
`n • (x/n) = x` is zero for `x ∈ Λ`. -/
private def latticeDivQuot (L : Submodule ℤ V) {n : ℕ} (hn : n ≠ 0) :
    L →ₗ[ℤ] torsionBy ℤ (V ⧸ L) (n : ℤ) where
  toFun w := ⟨Submodule.Quotient.mk (divN (K := K) n (w : V)), by
    rw [mem_torsionBy_iff]
    change (Submodule.Quotient.mk ((n : ℤ) • divN (K := K) n (w : V)) : V ⧸ L) = 0
    rw [natCast_smul_divN (K := K) hn]
    exact (Submodule.Quotient.mk_eq_zero L).mpr w.2⟩
  map_add' a b := by
    apply Subtype.ext
    change (Submodule.Quotient.mk (divN (K := K) n ((a + b : L) : V)) : V ⧸ L) =
      Submodule.Quotient.mk (divN (K := K) n (a : V)) +
        Submodule.Quotient.mk (divN (K := K) n (b : V))
    rw [Submodule.coe_add, map_add, Submodule.Quotient.mk_add]
  map_smul' m a := by
    apply Subtype.ext
    change (Submodule.Quotient.mk (divN (K := K) n ((m • a : L) : V)) : V ⧸ L) =
      Submodule.Quotient.mk (m • divN (K := K) n (a : V))
    rw [Submodule.coe_smul, map_zsmul]

private theorem latticeDivQuot_surjective (L : Submodule ℤ V) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (latticeDivQuot (K := K) L hn) := by
  rintro ⟨x, hx⟩
  rw [mem_torsionBy_iff] at hx
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L x
  have hvL : (n : ℤ) • v ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact hx
  refine ⟨⟨(n : ℤ) • v, hvL⟩, Subtype.ext ?_⟩
  change (Submodule.Quotient.mk (divN (K := K) n ((n : ℤ) • v)) : V ⧸ L) =
    Submodule.Quotient.mk v
  rw [divN_natCast_smul (K := K) hn]

private theorem ker_latticeDivQuot (L : Submodule ℤ V) {n : ℕ} (hn : n ≠ 0) :
    LinearMap.ker (latticeDivQuot (K := K) L hn)
      = LinearMap.range (LinearMap.lsmul ℤ L (n : ℤ)) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hker
    have hcoe : ((latticeDivQuot (K := K) L hn w : torsionBy ℤ (V ⧸ L) (n : ℤ)) : V ⧸ L)
        = 0 := by
      rw [hker]; rfl
    change (Submodule.Quotient.mk (divN (K := K) n (w : V)) : V ⧸ L) = 0 at hcoe
    rw [Submodule.Quotient.mk_eq_zero] at hcoe
    refine ⟨⟨divN (K := K) n (w : V), hcoe⟩, ?_⟩
    apply Subtype.ext
    change (n : ℤ) • divN (K := K) n (w : V) = (w : V)
    exact natCast_smul_divN (K := K) hn (w : V)
  · rintro ⟨μ, rfl⟩
    apply Subtype.ext
    rw [LinearMap.lsmul_apply]
    change (Submodule.Quotient.mk (divN (K := K) n ((n : ℤ) • (μ : V))) : V ⧸ L) = 0
    rw [divN_natCast_smul (K := K) hn, Submodule.Quotient.mk_eq_zero]
    exact μ.2

/-- **The torsion of the quotient is the quotient of the lattice.** `Λ ⧸ nΛ ≃ (V ⧸ Λ)[n]`. -/
private noncomputable def latticeQuotTorsionEquiv (L : Submodule ℤ V) {n : ℕ} (hn : n ≠ 0) :
    ModN L n ≃ₗ[ℤ] torsionBy ℤ (V ⧸ L) (n : ℤ) :=
  (Submodule.quotEquivOfEq _ _ (ker_latticeDivQuot (K := K) L hn).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (latticeDivQuot_surjective (K := K) L hn))

end

/-- **The count of the torsion of a quotient by a lattice.** `#(V ⧸ Λ)[n] = n ^ rank Λ`. -/
theorem natCard_torsionBy_quotient_eq_pow_finrank
    {K : Type*} [DivisionRing K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (L : Submodule ℤ V) [Module.Free ℤ L] [Module.Finite ℤ L]
    (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ)) = n ^ Module.finrank ℤ L := by
  have : NeZero n := ⟨hn⟩
  rw [← Nat.card_congr
    (latticeQuotTorsionEquiv (K := K) L hn).toEquiv, ModN.natCard_eq]

end Submodule

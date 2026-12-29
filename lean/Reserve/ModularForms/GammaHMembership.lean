/-
  Deferred API for `CohCarrier.GammaH`: the membership criterion stated on the
  matrix entry, and the `Γ₀`-side round trip.

  `GammaH.lean` defines `Γ_H(M) = (H.comap (gamma0Units M)).map (Gamma0 M).subtype`,
  a verbatim transcription of the pin's `Definitions/Def_CohCarrier_Level.lean:111–154`.
  That definition is the right one for the *lattice* lemmas (`GammaH_top`,
  `GammaH_bot`, `GammaH_mono`, `GammaH_normal_in_Gamma0` are one-liners because
  `Subgroup.comap`/`Subgroup.map` discharge the closure obligations), but its
  membership statement — `mem_GammaH_iff` — still carries a dependent witness
  `⟨A, hA⟩ : ↥(Gamma0 M)`, because `gamma0Units M` is only defined on the subtype.

  The two lemmas below remove that witness and record the round trip. They are
  additive: no existing statement in `GammaH.lean` changes. They sit here rather
  than there while the arch question — keep the `comap`/`map` definition and bridge,
  or define `Γ_H` by a set-builder and carry the equation — is open;
  `GammaH'`/`GammaH'_eq` at the end are the measurement for that question.

  Verified against mathlib `v4.34.0`.
-/
module

public import FLTForHuman.Modular.Algebra.GammaH

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup

open scoped MatrixGroups ModularForm

namespace CohCarrier

variable {M : ℕ}

/-- Membership of `Γ_H(M)` read on the matrix entry: `A` is in `Γ₀(M)` and its
lower-right entry, read mod `M`, is the underlying element of some unit of `H`.

The `∃ u` is the price of `H : Subgroup (ZMod M)ˣ` versus the entry living in
`ZMod M`; it is not removable without changing `H`'s type, but it is not
dependent — unlike the `∃ hA : A ∈ Γ₀(M)` that `mem_GammaH_iff` carries. -/
theorem mem_GammaH_iff_entry {H : Subgroup (ZMod M)ˣ} {A : SL(2, ℤ)} :
    A ∈ GammaH M H ↔ A ∈ Gamma0 M ∧ ∃ u ∈ H, (u : ZMod M) = ((A 1 1 : ℤ) : ZMod M) := by
  rw [GammaH, Subgroup.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ.2, gamma0Units M γ, hγ, (val_gamma0Units M γ).trans rfl⟩
  · rintro ⟨hA0, u, huH, hu⟩
    refine ⟨⟨A, hA0⟩, ?_, rfl⟩
    have hd : gamma0Units M ⟨A, hA0⟩ = u := by
      refine Units.ext ?_
      rw [val_gamma0Units]
      exact hu.symm
    rw [Subgroup.mem_comap, hd]
    exact huH

/-- Inside `Γ₀(M)`, `Γ_H(M)` *is* the comap: the `map`/`subgroupOf` round trip.
So `Subgroup.map Γ₀.subtype` is a pure change of address for the purpose of the
operator layer, and the conjugated subgroup in `GammaH_normal_in_Gamma0` is
literally `H.comap (gamma0Units M)` — normal because `(ZMod M)ˣ` is abelian. -/
theorem GammaH_subgroupOf {H : Subgroup (ZMod M)ˣ} :
    (GammaH M H).subgroupOf (Gamma0 M) = H.comap (gamma0Units M) := by
  refine le_antisymm ?_ ?_
  · intro γ hγ
    rw [Subgroup.mem_subgroupOf] at hγ
    exact (mem_GammaH_iff.mp hγ).2
  · intro γ hγ
    rw [Subgroup.mem_subgroupOf]
    exact mem_GammaH_iff.mpr ⟨γ.2, Subgroup.mem_comap.mp hγ⟩

/-! ### The alternative definition, kept as a measurement

Not used by anything. `GammaH'` is `Γ_H` written as a set-builder, and `GammaH'_eq`
shows it agrees with the shipped definition — so the two are interchangeable and the
argument is only about which one carries the proof work. The set-builder costs the
three closure fields by hand: `mul_mem'` needs `Matrix.two_mul_expl` plus
`Gamma0_mem` to see that the entry is multiplicative on `Γ₀` (both lower-left entries
vanish), and `inv_mem'` needs `SL2_inv_expl` plus `Gamma0_d_mul_a` to identify the
inverse's entry with the upper-left one — note the `Units.inv_eq_of_mul_eq_one_right`
detour, since `ZMod M` has no `DivisionMonoid` and `inv_eq_of_mul_eq_one_right` is
unavailable there. -/

/-- The set-builder definition of `Γ_H(M)`. -/
def GammaH' (H : Subgroup (ZMod M)ˣ) : Subgroup SL(2, ℤ) where
  carrier := {A | A ∈ Gamma0 M ∧ ∃ u ∈ H, (u : ZMod M) = ((A 1 1 : ℤ) : ZMod M)}
  one_mem' := ⟨one_mem _, 1, one_mem H, by simp⟩
  mul_mem' := by
    rintro A B ⟨hA0, u, huH, hu⟩ ⟨hB0, v, hvH, hv⟩
    refine ⟨mul_mem hA0 hB0, u * v, mul_mem huH hvH, ?_⟩
    have hkey : (((A * B) 1 1 : ℤ) : ZMod M) =
        ((A 1 1 : ℤ) : ZMod M) * ((B 1 1 : ℤ) : ZMod M) := by
      have h := (Matrix.two_mul_expl A.1 B.1).2.2.2
      have hA' : ((A 1 0 : ℤ) : ZMod M) = 0 := Gamma0_mem.mp hA0
      have h2 := congrArg (fun x : ℤ => (x : ZMod M)) h
      push_cast at h2
      simpa only [coe_mul, hA', zero_mul, zero_add] using h2
    rw [hkey, Units.val_mul, ← hu, ← hv]
  inv_mem' := by
    rintro A ⟨hA0, u, huH, hu⟩
    refine ⟨inv_mem hA0, u⁻¹, inv_mem huH, ?_⟩
    have h11 : (((A⁻¹ : SL(2, ℤ)) 1 1 : ℤ)) = A 0 0 := by
      rw [SL2_inv_expl]; rfl
    have hmul : (u : ZMod M) * ((A 0 0 : ℤ) : ZMod M) = 1 := by
      simpa [← hu] using Gamma0_d_mul_a M ⟨A, hA0⟩
    rw [h11]
    simpa using Units.inv_eq_of_mul_eq_one_right hmul

/-- The two definitions agree — free, given `mem_GammaH_iff_entry`. -/
theorem GammaH'_eq (H : Subgroup (ZMod M)ˣ) : GammaH' H = GammaH M H :=
  Subgroup.ext fun _ => mem_GammaH_iff_entry.symm

end CohCarrier

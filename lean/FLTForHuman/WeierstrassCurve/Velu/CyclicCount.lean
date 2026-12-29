/-
The torsion transport and the cyclic-kernel enumeration (V1-SET-2).

The pure `ZMod`/cyclic-subgroup algebra — `isUnimodularRow_iff_addOrderOf_eq`,
`projectiveLineEquivCyclicAddSubgroup`, and the `ψ(N)` count of cyclic subgroups
of `(ZMod N)²` — lives in `FLTForHuman/Modular/Algebra/CyclicSubgroups.lean`.
This module keeps the `AddCommGroup` torsion transport and the Weierstrass-curve
cyclic-kernel enumeration:

* `AddCommGroup.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy`
  transports the `(ℤ/n)²` count along the torsion classification;
* `WeierstrassCurve.exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero`
  consumes `veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq`.

The statements are transcribed from the pinned wrappers

* `Theorems/Thm_AddCommGroup_natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy.lean`,
* `Theorems/Thm_WeierstrassCurve_exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero.lean`,

and their proofs from the matching `P2M/Sol/S_*.lean` bodies (adapted to mathlib
`v4.34.0`).  The module no longer imports anything from `ModularCurve/`.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AddCommGroup_natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy.lean>
-/
module

public import FLTForHuman.WeierstrassCurve.Velu.Discriminant
public import FLTForHuman.Algebra.ZModTorsion
public import FLTForHuman.Elliptic.TorsionZMod
public import FLTForHuman.Modular.Algebra.CyclicSubgroups
public import FLTForHuman.NumberTheory.DedekindPsi

@[expose] public section

set_option autoImplicit false

noncomputable section

open AddSubgroup

/-! ### `AddCommGroup.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy`

Transport along the torsion classification of `Algebra/ZModTorsion.lean`. -/



namespace Transport

open AddSubgroup

variable (N : ℕ) {E A : Type*} [AddCommGroup E] [AddCommGroup A]

private theorem isAddCyclic_map_and_card_of_injective (f : A →+ E) (hf : Function.Injective f)
    {K : AddSubgroup A} (h : IsAddCyclic K ∧ Nat.card K = N) :
    IsAddCyclic (K.map f) ∧ Nat.card (K.map f) = N ∧ K.map f ≤ f.range := by
  obtain ⟨h1, h2⟩ := h
  haveI : IsAddCyclic K := h1
  refine ⟨?_, ?_, AddSubgroup.map_le_range f K⟩
  · exact isAddCyclic_of_surjective (K.equivMapOfInjective f hf)
      (K.equivMapOfInjective f hf).surjective
  · rw [← Nat.card_congr (K.equivMapOfInjective f hf).toEquiv, h2]

private theorem isAddCyclic_comap_and_card_of_le_range (f : A →+ E) (hf : Function.Injective f)
    {H : AddSubgroup E} (hcyc : IsAddCyclic H) (hcard : Nat.card H = N) (hle : H ≤ f.range) :
    IsAddCyclic (H.comap f) ∧ Nat.card (H.comap f) = N := by
  have hKmap : (H.comap f).map f = H := AddSubgroup.map_comap_eq_self hle
  rw [← hKmap] at hcyc hcard
  haveI : IsAddCyclic ((H.comap f).map f) := hcyc
  constructor
  · exact isAddCyclic_of_surjective ((H.comap f).equivMapOfInjective f hf).symm
      ((H.comap f).equivMapOfInjective f hf).symm.surjective
  · exact (Nat.card_congr ((H.comap f).equivMapOfInjective f hf).toEquiv).trans hcard

private def cyclicAddSubgroupMapEquiv (f : A →+ E) (hf : Function.Injective f) :
    {C : AddSubgroup A // IsAddCyclic C ∧ Nat.card C = N} ≃
      {H : AddSubgroup E // IsAddCyclic H ∧ Nat.card H = N ∧ H ≤ f.range} where
  toFun C := ⟨C.1.map f, isAddCyclic_map_and_card_of_injective N f hf C.2⟩
  invFun H := ⟨H.1.comap f,
    isAddCyclic_comap_and_card_of_le_range N f hf H.2.1 H.2.2.1 H.2.2.2⟩
  left_inv C := Subtype.ext (by
    show (C.1.map f).comap f = C.1
    exact AddSubgroup.comap_map_eq_self_of_injective hf C.1)
  right_inv H := Subtype.ext (by
    show (H.1.comap f).map f = H.1
    exact AddSubgroup.map_comap_eq_self H.2.2.2)

private theorem le_of_card_eq_of_nsmul_mem {H T : AddSubgroup E} (hcard : Nat.card H = N)
    (hT : ∀ x : E, N • x = 0 → x ∈ T) : H ≤ T := by
  intro x hx
  refine hT x (addOrderOf_dvd_iff_nsmul_eq_zero.mp ?_)
  rw [← hcard]
  exact AddSubgroup.addOrderOf_dvd_natCard H hx

end Transport

namespace AddCommGroup

theorem natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy
    (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (e : ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ A n) :
    Nat.card {H : AddSubgroup A // IsAddCyclic H ∧ Nat.card H = n} = dedekindPsi n := by

  let ι : ZMod n × ZMod n →+ A :=
    ((Submodule.torsionBy ℤ A n).toAddSubgroup.subtype).comp e.toAddMonoidHom
  have hι : Function.Injective ι :=
    (Submodule.torsionBy ℤ A n).toAddSubgroup.subtype_injective.comp e.injective
  have hrange : ∀ x : A, n • x = 0 → x ∈ ι.range := by
    intro x hx
    have hx' : x ∈ Submodule.torsionBy ℤ A n := by
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; exact hx
    refine ⟨e.symm ⟨x, hx'⟩, ?_⟩
    simp [ι]

  rw [← ZMod.natCard_isAddCyclic_addSubgroup_prod_eq_dedekindPsi n,
    Nat.card_congr (Transport.cyclicAddSubgroupMapEquiv n ι hι)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Transport.le_of_card_eq_of_nsmul_mem n h2 hrange⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩

end AddCommGroup


/-! ### `exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero`

The `ℓ + 1` cyclic kernels of order `ℓ` on an elliptic curve over an
algebraically closed field, all with nonsingular Vélu quotient. -/



open WeierstrassCurve WeierstrassCurve.Affine

namespace WeierstrassCurve

theorem exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓK : (ℓ : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = ℓ + 1 ∧
      ∃ Q : ι → W.toAffine.Point, (∀ i, addOrderOf (Q i) = ℓ) ∧
        (Function.Injective fun i => AddSubgroup.zmultiples (Q i)) ∧
        ∀ i, (W.veluQuotient (W.oddOrderSummingSet (Q i) (ℓ / 2))).Δ ≠ 0 := by
  have hℓP : ℓ.Prime := Fact.out

  obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (F := K) (K := K) W (n := ℓ) hℓK
  have hb : W.baseChange K = W := by cases W; rfl
  have htrans : ∀ (V : WeierstrassCurve K), V = W →
      (ZMod ℓ × ZMod ℓ ≃+ Submodule.torsionBy ℤ V.toAffine.Point ℓ) →
      Nonempty (ZMod ℓ × ZMod ℓ ≃+ Submodule.torsionBy ℤ W.toAffine.Point ℓ) := by
    intro V h e'; subst h; exact ⟨e'⟩
  obtain ⟨e⟩ := htrans _ hb e

  have hcard :=
    AddCommGroup.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy ℓ e
  rw [dedekindPsi_prime hℓP] at hcard
  set ι := {H : AddSubgroup W.toAffine.Point // IsAddCyclic H ∧ Nat.card H = ℓ} with hιdef
  haveI : Finite ι := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  letI : Fintype ι := Fintype.ofFinite ι
  have hι : Fintype.card ι = ℓ + 1 := by rw [← Nat.card_eq_fintype_card, hcard]

  have hgen : ∀ H : ι, ∃ g : W.toAffine.Point,
      addOrderOf g = ℓ ∧ AddSubgroup.zmultiples g = H.1 := by
    rintro ⟨H, hcyc, hcardH⟩
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp hcyc
    refine ⟨g, ?_, hg⟩
    rw [← Nat.card_zmultiples g, hg]; exact hcardH
  choose Q hQord hQgen using hgen
  have hQinj : Function.Injective fun i => AddSubgroup.zmultiples (Q i) := by
    intro i i' h
    apply Subtype.ext
    simp only at h
    rw [← hQgen i, ← hQgen i', h]

  have hodd : ∀ i, addOrderOf (Q i) = 2 * (ℓ / 2) + 1 := by
    intro i
    rw [hQord i]
    rcases hℓP.eq_two_or_odd' with h | h
    · exact absurd h hℓ2
    · exact (Nat.two_mul_div_two_add_one_of_odd h).symm
  have hΔ : ∀ i, (W.veluQuotient (W.oddOrderSummingSet (Q i) (ℓ / 2))).Δ ≠ 0 := fun i =>
    WeierstrassCurve.veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq
      W (ℓ / 2) (Q i) (hodd i)

  let f : Fin (ℓ + 1) ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  exact ⟨Fin (ℓ + 1), inferInstance, Fintype.card_fin _, fun k => Q (f k), fun k => hQord _,
    fun k k' h => f.injective (hQinj h), fun k => hΔ _⟩

end WeierstrassCurve

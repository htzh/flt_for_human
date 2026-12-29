/-
  Shared prelude for the two `q`-expansion function field naturality rows:
  the embedding of `K⟮j⟯` into an algebraically closed extension, its counting
  bounds, the action of `Ω ≃ₐ[k] Ω` on `A →ₐ[K] Ω`, the orbit classification of
  torsion points of order `M`, the point action on the base-changed curve, and
  the small field-theoretic helpers for roots and affine coordinates.

  Transcribed from the pinned FLT `aa2d8b3` shared prelude of
  `P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean`.
  The two pin files copy the same prelude, written once here.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean>

  Already-public port lemmas are imported, not restated: the variable-change
  point equivalence, cardinality transport for torsion and the transcendental
  `j` helpers from `WeierstrassCurve/Monodromy/Prelude.lean`; the `ZMod M`-nsmul
  and sign-orbit helpers from `ModularForms/CohCarrier/TorsionOrbit.lean`; and the
  subgroup-membership split for `Γ ⊔ ⟨-1⟩` from
  `LinearAlgebra/Matrix/SpecialLinearGroupSign.lean`.

  spec-pin: P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean
-/
module

public import FLTForHuman.WeierstrassCurve.Monodromy.Prelude
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit
public import FLTForHuman.LinearAlgebra.Matrix.SpecialLinearGroupSign
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

namespace ModularCurve.QExpNaturality

universe u v w

theorem exists_algHom_apply_eq {K k F : Type*} [Field K] [Field k] [Field F] [Algebra K k]
    [Algebra K F] (t : k) (ht : Transcendental K t)
    (hgen : IntermediateField.adjoin K ({t} : Set k) = ⊤) (y : F) (hy : Transcendental K y) :
    ∃ ι : k →ₐ[K] F, ι t = y := by
  obtain ⟨e, he⟩ := WeierstrassCurve.Monodromy.exists_algEquiv_ratFunc K ht hgen
  obtain ⟨ψ, hψ⟩ := WeierstrassCurve.Monodromy.exists_algHom_ratFunc K hy
  refine ⟨ψ.comp (e.symm : k →ₐ[K] RatFunc K), ?_⟩
  change ψ (e.symm t) = y
  have h1 : e.symm t = algebraMap K[X] (RatFunc K) X := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact he.symm
  rw [h1, hψ]

theorem le_of_index_le {G : Type*} [Group G] {H K : Subgroup G} (hle : K ≤ H)
    (hidx : K.index ≤ H.index) (hK : K.index ≠ 0) : H ≤ K := by
  have hmul := Subgroup.relIndex_mul_index hle
  have hH : H.index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hK hmul.symm
  have hrel_le : K.relIndex H ≤ 1 := by
    have : K.relIndex H * H.index ≤ 1 * H.index := by rw [hmul, one_mul]; exact hidx
    exact Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero hH)
  have hrel_ne : K.relIndex H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hK hmul.symm
  have hrel : K.relIndex H = 1 := by omega
  exact Subgroup.relIndex_eq_one.1 hrel

section Count

variable {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra K Ω]

def eqLocus (ψ ψ₀ : F →ₐ[K] Ω) : IntermediateField K F where
  carrier := {y | ψ y = ψ₀ y}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, map_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    rw [AlgHom.commutes, AlgHom.commutes]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv₀, map_inv₀, ha]

theorem apply_eq_of_mem_adjoin {ψ ψ₀ : F →ₐ[K] Ω} {x : F} (hx : ψ x = ψ₀ x) {y : F}
    (hy : y ∈ IntermediateField.adjoin K ({x} : Set F)) : ψ y = ψ₀ y := by
  have hle : IntermediateField.adjoin K ({x} : Set F) ≤ eqLocus ψ ψ₀ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  exact hle hy

theorem finite_and_natCard_le_of_mk_le {X : Type*} {n : ℕ} (h : Cardinal.mk X ≤ n) :
    Finite X ∧ Nat.card X ≤ n := by
  have hfin : Cardinal.mk X < Cardinal.aleph0 := lt_of_le_of_lt h Cardinal.natCast_lt_aleph0
  have : Finite X := Cardinal.lt_aleph0_iff_finite.mp hfin
  refine ⟨this, ?_⟩
  have := Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0
  first | exact this | simpa [Nat.card] using this

theorem finite_and_natCard_algHom_le (L F Ω : Type*) [Field L] [Field F] [Field Ω] [Algebra L F]
    [Algebra L Ω] [FiniteDimensional L F] :
    Finite (F →ₐ[L] Ω) ∧ Nat.card (F →ₐ[L] Ω) ≤ Module.finrank L F := by
  have h := cardinalMk_algHom L F Ω
  rw [Module.finrank_linearMap_self L Ω F] at h
  exact finite_and_natCard_le_of_mk_le h

theorem finite_and_natCard_normalised_le (x : F) (c : Ω)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    Finite {ψ : F →ₐ[K] Ω // ψ x = c} ∧
      Nat.card {ψ : F →ₐ[K] Ω // ψ x = c} ≤
        Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F := by
  classical
  by_cases hne : Nonempty {ψ : F →ₐ[K] Ω // ψ x = c}
  swap
  · rw [not_nonempty_iff] at hne
    exact ⟨Finite.of_subsingleton, by simp⟩
  obtain ⟨⟨ψ₀, hψ₀⟩⟩ := hne
  set L := IntermediateField.adjoin K ({x} : Set F) with hL
  let : Algebra L Ω := ((ψ₀ : F →+* Ω).comp (algebraMap L F)).toAlgebra
  let ι : {ψ : F →ₐ[K] Ω // ψ x = c} → (F →ₐ[L] Ω) := fun ψ =>
    { (ψ.1 : F →+* Ω) with
      commutes' := fun r => by
        show ψ.1 (r : F) = ψ₀ (r : F)
        exact apply_eq_of_mem_adjoin (ψ.2.trans hψ₀.symm) r.2 }
  have hι : Function.Injective ι := by
    intro ψ ψ' h
    apply Subtype.ext
    apply AlgHom.ext
    intro y
    exact congrArg (fun φ : F →ₐ[L] Ω => φ y) h
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_algHom_le L F Ω
  have := hfin
  exact ⟨Finite.of_injective ι hι, (Nat.card_le_card_of_injective ι hι).trans hcard⟩

end Count

section EmbAction

variable (K k Ω A : Type*) [Field K] [Field k] [Field Ω] [Field A] [Algebra K k] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower K k Ω] [Algebra K A]

@[reducible] def embAction : MulAction (Ω ≃ₐ[k] Ω) (A →ₐ[K] Ω) where
  smul σ ψ := ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ
  one_smul ψ := by
    apply AlgHom.ext
    intro a
    rfl
  mul_smul σ τ ψ := by
    apply AlgHom.ext
    intro a
    rfl

variable {K k Ω A}

attribute [local instance] embAction

theorem emb_smul_def (σ : Ω ≃ₐ[k] Ω) (ψ : A →ₐ[K] Ω) :
    σ • ψ = ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ := rfl

theorem emb_smul_apply (σ : Ω ≃ₐ[k] Ω) (ψ : A →ₐ[K] Ω) (a : A) : (σ • ψ) a = σ (ψ a) := rfl

end EmbAction

section Cls

variable {G Pt : Type*} [Group G] [AddCommGroup Pt] [DistribMulAction G Pt] (M : ℕ) [NeZero M]

abbrev orbb (P : Pt) : Set Pt :=
  {T | ∃ u : (ZMod M)ˣ, u ∈ (⊥ : Subgroup (ZMod M)ˣ) ⊔ Subgroup.zpowers (-1) ∧
    T = (u : ZMod M).val • P}

abbrev Cls (Pt : Type*) [AddCommGroup Pt] (M : ℕ) : Type _ :=
  {s : Set Pt // ∃ P : Pt, addOrderOf P = M ∧ s = orbb M P}

theorem val_neg_one_nsmul {P : Pt} (hP : M • P = 0) : (-1 : ZMod M).val • P = -P := by
  rw [CohCarrier.TorsionOrbitCount.val_neg_nsmul (u := 1) hP,
    CohCarrier.TorsionOrbitCount.val_one_nsmul hP]

theorem mem_orbb_iff {P : Pt} (hP : M • P = 0) (T : Pt) : T ∈ orbb M P ↔ T = P ∨ T = -P := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [bot_sup_eq] at hu
    rcases CohCarrier.LevelTorsion.mem_zpowers_neg_one_units hu with rfl | rfl
    · exact Or.inl (by rw [Units.val_one, CohCarrier.TorsionOrbitCount.val_one_nsmul hP])
    · exact Or.inr (by rw [Units.val_neg, Units.val_one, val_neg_one_nsmul M hP])
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, by rw [Units.val_one,
        CohCarrier.TorsionOrbitCount.val_one_nsmul hP]⟩
    · exact ⟨-1, Subgroup.mem_sup_right (Subgroup.mem_zpowers _),
        by rw [Units.val_neg, Units.val_one, val_neg_one_nsmul M hP]⟩

theorem orbb_neg {P : Pt} (hP : M • P = 0) : orbb M (-P) = orbb M P := by
  ext T
  rw [mem_orbb_iff M hP, mem_orbb_iff M (by rw [smul_neg, hP, neg_zero]), neg_neg, or_comm]

theorem orbb_eq_orbb_iff {P Q : Pt} (hP : M • P = 0) (hQ : M • Q = 0) :
    orbb M Q = orbb M P ↔ Q = P ∨ Q = -P := by
  constructor
  · intro h
    have hQmem : Q ∈ orbb M Q := (mem_orbb_iff M hQ Q).2 (Or.inl rfl)
    rw [h] at hQmem
    exact (mem_orbb_iff M hP Q).1 hQmem
  · rintro (rfl | rfl)
    · rfl
    · exact orbb_neg M hP

omit [NeZero M] in
theorem image_orbb {B : Type*} [AddCommGroup B] (m : Pt →+ B) (P : Pt) :
    m '' orbb M P = orbb M (m P) := by
  ext W
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, by rw [map_nsmul]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u : ZMod M).val • P, ⟨u, hu, rfl⟩, by rw [map_nsmul]⟩

omit [NeZero M] in
theorem image_smul_orbb (g : G) (P : Pt) :
    (fun T : Pt => g • T) '' orbb M P = orbb M (g • P) :=
  image_orbb M (DistribSMul.toAddMonoidHom Pt g) P

omit [NeZero M] in
theorem addOrderOf_smul_eq (g : G) {P : Pt} (hP : addOrderOf P = M) : addOrderOf (g • P) = M := by
  have hinj : Function.Injective (DistribSMul.toAddMonoidHom Pt g) := fun a b h =>
    smul_left_cancel g h
  have := addOrderOf_injective (DistribSMul.toAddMonoidHom Pt g) hinj P
  rw [DistribSMul.toAddMonoidHom_apply] at this
  rw [this, hP]

variable (G Pt) in

@[reducible] def clsAction : MulAction G (Cls Pt M) where
  smul g s := ⟨(fun T : Pt => g • T) '' s.1, by
    obtain ⟨P, hP, hs⟩ := s.2
    exact ⟨g • P, addOrderOf_smul_eq M g hP, by rw [hs, image_smul_orbb]⟩⟩
  one_smul s := by
    apply Subtype.ext
    show (fun T : Pt => (1 : G) • T) '' s.1 = s.1
    have : (fun T : Pt => (1 : G) • T) = id := funext fun T => one_smul G T
    rw [this, Set.image_id]
  mul_smul g h s := by
    apply Subtype.ext
    show (fun T : Pt => (g * h) • T) '' s.1 = (fun T : Pt => g • T) '' ((fun T : Pt => h • T) '' s.1)
    rw [Set.image_image]
    exact Set.image_congr fun T _ => mul_smul g h T

attribute [local instance] clsAction

omit [NeZero M] in
theorem cls_smul_val (g : G) (s : Cls Pt M) : (g • s).1 = (fun T : Pt => g • T) '' s.1 := rfl

theorem smul_cls_eq_iff (g : G) (s : Cls Pt M) {P : Pt} (hP : addOrderOf P = M)
    (hs : s.1 = orbb M P) : g • s = s ↔ g • P = P ∨ g • P = -P := by
  have hP0 : M • P = 0 := CohCarrier.TorsionOrbitCount.nsmul_of_addOrderOf_eq hP
  have hgP0 : M • (g • P) = 0 := by rw [smul_comm, hP0, smul_zero]
  rw [← Subtype.coe_inj, cls_smul_val, hs, image_smul_orbb]
  exact orbb_eq_orbb_iff M hP0 hgP0

omit [NeZero M] in
theorem orbit_cls_eq_univ
    (htrans : ∀ P P' : Pt, addOrderOf P = M → addOrderOf P' = M → ∃ g : G, P' = g • P)
    (s : Cls Pt M) : MulAction.orbit G s = Set.univ := by
  apply Set.eq_univ_of_forall
  intro s'
  obtain ⟨P, hP, hs⟩ := s.2
  obtain ⟨P', hP', hs'⟩ := s'.2
  obtain ⟨g, rfl⟩ := htrans P P' hP hP'
  refine ⟨g, ?_⟩
  apply Subtype.ext
  show (fun T : Pt => g • T) '' s.1 = s'.1
  rw [hs, hs', image_smul_orbb]

omit [NeZero M] in
theorem index_stabilizer_cls
    (htrans : ∀ P P' : Pt, addOrderOf P = M → addOrderOf P' = M → ∃ g : G, P' = g • P)
    (s : Cls Pt M) : (MulAction.stabilizer G s).index = Nat.card (Cls Pt M) := by
  rw [MulAction.index_stabilizer, orbit_cls_eq_univ M htrans s, Set.ncard_univ]

end Cls

theorem mem_or_neg_mem_of_mem_sup (Γ : Subgroup SL(2, ℤ)) (σ : SL(2, ℤ))
    (h : σ ∈ Γ ⊔ Subgroup.zpowers (-1)) : σ ∈ Γ ∨ -σ ∈ Γ :=
  (Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff Γ σ).1 h

theorem mem_range_of_eval₂_eq_zero {R L : Type*} [Field R] [Field L] [IsAlgClosed R] (i : R →+* L)
    (q : Polynomial R) (hq : q ≠ 0) (z : L) (hz : q.eval₂ i z = 0) : z ∈ Set.range i := by
  classical
  have hmem : z ∈ (q.map i).roots := (Polynomial.mem_roots_map_of_injective i.injective hq).2 hz
  rw [(IsAlgClosed.splits q).roots_map i, Multiset.mem_map] at hmem
  obtain ⟨a, -, rfl⟩ := hmem
  exact ⟨a, rfl⟩

theorem exists_eq_some_of_ne_zero {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
    (P : W.Point) (h : P ≠ 0) : ∃ (a b : R) (hab : W.Nonsingular a b), P = .some a b hab := by
  cases P with
  | zero => exact absurd rfl h
  | some a b hab => exact ⟨a, b, hab, rfl⟩

section PtAction

variable (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra k Ω]
  (E : WeierstrassCurve k)

@[reducible] def ptAction :
    DistribMulAction (Ω ≃ₐ[k] Ω) (E.baseChange Ω).toAffine.Point where
  smul σ P := Point.map (σ : Ω →ₐ[k] Ω) P
  one_smul P := by
    show Point.map _ P = P
    cases P <;> rfl
  mul_smul σ τ P := by
    show Point.map _ P = Point.map _ (Point.map _ P)
    cases P <;> rfl
  smul_zero σ := by
    show Point.map _ 0 = 0
    rfl
  smul_add σ P Q := by
    show Point.map _ (P + Q) = Point.map _ P + Point.map _ Q
    exact map_add _ P Q

attribute [local instance] ptAction

theorem pt_smul_def (σ : Ω ≃ₐ[k] Ω) (P : (E.baseChange Ω).toAffine.Point) :
    σ • P = Point.map (σ : Ω →ₐ[k] Ω) P := rfl

end PtAction

end ModularCurve.QExpNaturality

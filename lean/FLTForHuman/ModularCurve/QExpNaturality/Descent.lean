/-
  Shared descent prelude for the two `q`-expansion naturality rows at level
  `Γ_H(M)`: the orbit of a torsion point of order `M` under `Γ_H(M) ⊔ ⟨-1⟩`,
  diagonal representatives of `(ZMod M)ˣ` in `Γ₀(M)`, the torsor argument for
  algebraic homomorphisms fixed by a finite group, and the descent from the
  `Γ_H(M, ⊥)` field to `Γ_H(M, H)` along a diamond-pullback system.

  Transcribed from the shared prelude of the pinned FLT `aa2d8b3`
  `P2M/Sol/S_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean>

  spec-pin: P2M/Sol/S_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.Prelude
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.ModularCurve.XH.DiamondPullbackBotCriterion
public import FLTForHuman.LinearAlgebra.Matrix.SpecialLinearGroupSign
public import Mathlib.FieldTheory.Fixed
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine ModularCurve AlgebraicCurve
open WeierstrassCurve.Monodromy
open CohCarrier.TorsionOrbitCount
open scoped MatrixGroups
open DiamondPullbackBotCriterion (Fb FH)

namespace ModularCurve.QExpNaturality

section Orb

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem nsmul_val_nsmul_eq_zero {P : A} (hP : M • P = 0) (u : ZMod M) : M • (u.val • P) = 0 := by
  rw [nsmul_left_comm, hP, nsmul_zero]

omit [NeZero M] in
theorem addOrderOf_units_smul {P : A} (hP : addOrderOf P = M) (u : (ZMod M)ˣ) :
    addOrderOf ((u : ZMod M).val • P) = M := by
  have hP0 := nsmul_of_addOrderOf_eq hP
  refine Nat.dvd_antisymm ?_ ?_
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact nsmul_val_nsmul_eq_zero hP0 _
  · have h1 : addOrderOf ((u : ZMod M).val • P) • ((u : ZMod M).val • P) = 0 :=
      addOrderOf_nsmul_eq_zero _
    have h2 : ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val • ((u : ZMod M).val • P) = P := by
      rw [← val_mul_nsmul hP0, ← Units.val_mul, inv_mul_cancel, Units.val_one, val_one_nsmul hP0]
    have := congrArg (fun T => ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val • T) h1
    simp only [nsmul_zero] at this
    rw [nsmul_left_comm, h2] at this
    have key : addOrderOf P ∣ addOrderOf ((u : ZMod M).val • P) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr this
    rwa [hP] at key

omit [NeZero M] in
theorem addOrderOf_map_eq {φ : A →+ B} (hφ : Function.Injective φ) {P : A}
    (hP : addOrderOf P = M) : addOrderOf (φ P) = M := by
  rw [addOrderOf_injective φ hφ, hP]

omit [NeZero M] in
theorem addOrderOf_neg_eq {P : A} (hP : addOrderOf P = M) : addOrderOf (-P) = M := by
  rw [addOrderOf_neg, hP]

variable (H : Subgroup (ZMod M)ˣ)

omit [NeZero M] in
theorem mem_Hpm_of_mem {u : (ZMod M)ˣ} (hu : u ∈ H) : u ∈ H ⊔ Subgroup.zpowers (-1) :=
  Subgroup.mem_sup_left hu

omit [NeZero M] in
theorem exists_of_mem_Hpm {u : (ZMod M)ˣ} (hu : u ∈ H ⊔ Subgroup.zpowers (-1)) :
    ∃ h ∈ H, u = h ∨ u = h * (-1) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hu
  rcases CohCarrier.LevelTorsion.mem_zpowers_neg_one_units hb with rfl | rfl
  · exact ⟨a, ha, Or.inl (mul_one a)⟩
  · exact ⟨a, ha, Or.inr rfl⟩

variable {H}

end Orb

section Groups

variable (M : ℕ) [NeZero M]

theorem exists_gamma0_diag (h : (ZMod M)ˣ) :
    ∃ γ : CongruenceSubgroup.Gamma0 M,
      (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod M) = (h : ZMod M) ∧
      (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = ((h⁻¹ : (ZMod M)ˣ) : ZMod M) := by
  set a : ℤ := ((h : ZMod M).val : ℤ) with ha
  set d : ℤ := (((h⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ) with hd
  have hcast_a : ((a : ℤ) : ZMod M) = (h : ZMod M) := by
    rw [ha, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcast_d : ((d : ℤ) : ZMod M) = ((h⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    rw [hd, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (M : ℤ) ∣ a * d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_mul, hcast_a, hcast_d, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Int.cast_one, sub_self]
  obtain ⟨b, hb⟩ := hdvd
  let γ : SL(2, ℤ) := ⟨!![a, b; (M : ℤ), d], by
    rw [Matrix.det_fin_two_of]
    linarith⟩
  refine ⟨⟨γ, ?_⟩, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ]
  · simpa [γ] using hcast_a
  · simpa [γ] using hcast_d

omit [NeZero M] in
theorem val_gamma0Units_inv (γ : CongruenceSubgroup.Gamma0 M) :
    (((CohCarrier.gamma0Units M γ)⁻¹ : (ZMod M)ˣ) : ZMod M) = (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod M) :=
  rfl

omit [NeZero M] in
theorem gamma0Units_mem_of_mem {H : Subgroup (ZMod M)ˣ} (γ : CongruenceSubgroup.Gamma0 M)
    (hγ : (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H) : CohCarrier.gamma0Units M γ ∈ H := by
  obtain ⟨hA, h⟩ := CohCarrier.mem_GammaH_iff.mp hγ
  exact h

omit [NeZero M] in
theorem mem_GammaH_of_gamma0Units_mem {H : Subgroup (ZMod M)ˣ} (γ : CongruenceSubgroup.Gamma0 M)
    (hγ : CohCarrier.gamma0Units M γ ∈ H) : (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H :=
  CohCarrier.mem_GammaH_iff.mpr ⟨γ.2, hγ⟩

omit [NeZero M] in
theorem gamma0Units_eq_of_entry (γ : CongruenceSubgroup.Gamma0 M) (u : (ZMod M)ˣ)
    (h : (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = (u : ZMod M)) : CohCarrier.gamma0Units M γ = u := by
  ext
  rw [CohCarrier.val_gamma0Units]
  exact h

end Groups

section Torsor

variable {G F Ω : Type*} [Group G] [Fintype G] [Field F] [Field Ω] [MulSemiringAction G F]
  [FaithfulSMul G F]

theorem exists_smul_of_forall_fixed (ψ ψ' : F →+* Ω)
    (h : ∀ y : F, (∀ g : G, g • y = y) → ψ' y = ψ y) :
    ∃ g : G, ∀ y : F, ψ' y = ψ (g • y) := by
  classical
  set L := FixedPoints.subfield G F with hL
  let : Algebra L Ω := (ψ.comp L.subtype).toAlgebra
  have hmemL : ∀ y : L, ∀ g : G, g • (y : F) = y := fun y g => y.2 g

  let toA : G → (F →ₐ[L] Ω) := fun g =>
    { (ψ.comp (MulSemiringAction.toRingHom G F g) : F →+* Ω) with
      commutes' := fun c => by
        show ψ (g • (c : F)) = ψ (c : F)
        rw [hmemL c g] }
  have htoA : ∀ g y, toA g y = ψ (g • y) := fun g y => rfl
  have hinj : Function.Injective toA := by
    intro g g' hgg'
    apply FaithfulSMul.eq_of_smul_eq_smul (α := F)
    intro y
    have := congrArg (fun φ : F →ₐ[L] Ω => φ y) hgg'
    simp only [htoA] at this
    exact ψ.injective this

  let ψ'A : F →ₐ[L] Ω :=
    { ψ' with
      commutes' := fun c => by
        show ψ' (c : F) = ψ (c : F)
        exact h c (hmemL c) }

  obtain ⟨hfin, hcard⟩ := ModularCurve.QExpNaturality.finite_and_natCard_algHom_le L F Ω
  have : Finite (F →ₐ[L] Ω) := hfin
  have hLF : Module.finrank L F = Fintype.card G := FixedPoints.finrank_eq_card G F
  have hle : Nat.card (F →ₐ[L] Ω) ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card (α := G), ← hLF]; exact hcard
  have hbij : Function.Bijective toA := hinj.bijective_of_nat_card_le hle
  obtain ⟨g, hg⟩ := hbij.2 ψ'A
  refine ⟨g, fun y => ?_⟩
  have := congrArg (fun φ : F →ₐ[L] Ω => φ y) hg
  simp only [htoA] at this
  exact this.symm

end Torsor

section Descent

variable {K : Type*} [Field K] {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)

def incl : FH K M H →ₐ[K] Fb K M :=
  IntermediateField.inclusion (DiamondPullbackBotCriterion.FH_le H)

omit [NeZero M] in
theorem coe_incl (y : FH K M H) : ((incl H y : Fb K M) : LaurentSeries K) = y :=
  IntermediateField.coe_inclusion (DiamondPullbackBotCriterion.FH_le H) y

def xb (x : FH K M H) : Fb K M :=
  ⟨(x : LaurentSeries K), DiamondPullbackBotCriterion.FH_le H x.2⟩

omit [NeZero M] in
theorem incl_x (x : FH K M H) : incl H x = xb H x := rfl

variable {Ω : Type*} [Field Ω] [Algebra K Ω] {Pt : Type*} [AddCommGroup Pt]
variable (x : FH K M H) (c : Ω)
variable (ρ : CongruenceSubgroup.Gamma0 M →* (Fb K M ≃ₐ[K] Fb K M))
variable (Ψ : {P : Pt // addOrderOf P = M} → {ψ : Fb K M →ₐ[K] Ω // ψ (xb H x) = c})

def res (ψ : Fb K M →ₐ[K] Ω) : FH K M H →ₐ[K] Ω := ψ.comp (incl H)

omit [NeZero M] in
theorem res_apply (ψ : Fb K M →ₐ[K] Ω) (y : FH K M H) : res H ψ y = ψ (incl H y) := rfl

def pt (s : XH Pt M H) : {P : Pt // addOrderOf P = M} := ⟨s.2.choose, s.2.choose_spec.1⟩

omit [NeZero M] in
theorem pt_spec (s : XH Pt M H) : s.1 = orb H (pt H s).1 := s.2.choose_spec.2

def PhiFun (s : XH Pt M H) : {φ : FH K M H →ₐ[K] Ω // φ x = c} :=
  ⟨res H (Ψ (pt H s)).1, by rw [res_apply, incl_x]; exact (Ψ (pt H s)).2⟩

omit [NeZero M] in
theorem PhiFun_val (s : XH Pt M H) : (PhiFun H x c Ψ s).1 = res H (Ψ (pt H s)).1 := rfl

variable (hρH : ∀ y : Fb K M, (y : LaurentSeries K) ∈ FH K M H ↔
  ∀ γ : CongruenceSubgroup.Gamma0 M, (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H → ρ γ y = y)
variable (hdia : ∀ (γ : CongruenceSubgroup.Gamma0 M) (P P' : {P : Pt // addOrderOf P = M}),
  P'.1 = ((((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod M).val) • P.1 →
    ((Ψ P').1 : Fb K M →ₐ[K] Ω) = ((Ψ P).1 : Fb K M →ₐ[K] Ω).comp (ρ γ : Fb K M →ₐ[K] Fb K M))
variable (hneg : ∀ P P' : {P : Pt // addOrderOf P = M}, P'.1 = -P.1 → Ψ P' = Ψ P)
variable (hfib : ∀ P P' : {P : Pt // addOrderOf P = M}, Ψ P' = Ψ P → P'.1 = P.1 ∨ P'.1 = -P.1)

include hρH in
omit [NeZero M] in
theorem rho_incl (γ : CongruenceSubgroup.Gamma0 M) (hγ : (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H)
    (y : FH K M H) : ρ γ (incl H y) = incl H y :=
  (hρH (incl H y)).mp (by rw [coe_incl]; exact y.2) γ hγ

include hρH hdia in
theorem res_eq_of_unit (h : (ZMod M)ˣ) (hh : h ∈ H) (P P' : {P : Pt // addOrderOf P = M})
    (hP' : P'.1 = ((h : ZMod M).val) • P.1) : res H (Ψ P').1 = res H (Ψ P).1 := by
  obtain ⟨γ, hγa, hγd⟩ := exists_gamma0_diag M h
  have hγH : (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H :=
    mem_GammaH_of_gamma0Units_mem M γ
      (by rw [gamma0Units_eq_of_entry M γ h⁻¹ hγd]; exact H.inv_mem hh)
  have key := hdia γ P P' (by rw [hP', hγa])
  apply AlgHom.ext
  intro y
  rw [res_apply, res_apply, key, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, rho_incl H ρ hρH γ hγH]

include hρH hdia hneg in
theorem res_eq_of_mem_orb (P P' : {P : Pt // addOrderOf P = M}) (hmem : P'.1 ∈ orb H P.1) :
    res H (Ψ P').1 = res H (Ψ P).1 := by
  obtain ⟨u, hu, hP'⟩ := hmem
  obtain ⟨h, hh, huh⟩ := exists_of_mem_Hpm H hu
  have hP0 := nsmul_of_addOrderOf_eq P.2
  rcases huh with rfl | rfl
  · exact res_eq_of_unit H x c ρ Ψ hρH hdia u hh P P' hP'
  · let Pm : {P : Pt // addOrderOf P = M} := ⟨-P.1, addOrderOf_neg_eq P.2⟩
    have hPm : P'.1 = ((h : ZMod M).val) • Pm.1 := by
      rw [hP', Units.val_mul, val_mul_nsmul hP0, Units.val_neg, Units.val_one, val_neg_one_nsmul M hP0]
    rw [res_eq_of_unit H x c ρ Ψ hρH hdia h hh Pm P' hPm, hneg P Pm rfl]

include hρH hdia hneg in
theorem PhiFun_spec (P : {P : Pt // addOrderOf P = M}) (s : XH Pt M H) (hs : s.1 = orb H P.1) :
    (PhiFun H x c Ψ s).1 = res H (Ψ P).1 := by
  rw [PhiFun_val]
  apply res_eq_of_mem_orb H x c ρ Ψ hρH hdia hneg
  have h1 : orb H (pt H s).1 = orb H P.1 := (pt_spec H s).symm.trans hs
  have h2 := mem_orb_self H (nsmul_of_addOrderOf_eq (pt H s).2)
  rwa [h1] at h2

include hρH hdia hneg in
theorem PhiFun_natural (m : Pt →+ Pt) (hm : Function.Injective m) (τ : Ω →ₐ[K] Ω)
    (hΨ : ∀ P P' : {P : Pt // addOrderOf P = M}, P'.1 = m P.1 →
      ((Ψ P').1 : Fb K M →ₐ[K] Ω) = τ.comp (Ψ P).1)
    (s s' : XH Pt M H) (hs : s'.1 = m '' s.1) :
    ((PhiFun H x c Ψ s').1 : FH K M H →ₐ[K] Ω) = τ.comp (PhiFun H x c Ψ s).1 := by
  set P := pt H s with hP
  let Pm : {P : Pt // addOrderOf P = M} := ⟨m P.1, addOrderOf_map_eq hm P.2⟩
  have hs' : s'.1 = orb H Pm.1 := by rw [hs, pt_spec H s, image_orb]
  rw [PhiFun_spec H x c ρ Ψ hρH hdia hneg Pm s' hs', hΨ P Pm rfl, PhiFun_val]
  rfl

def GH : Subgroup (Fb K M ≃ₐ[K] Fb K M) :=
  ((CohCarrier.GammaH M H).comap (CongruenceSubgroup.Gamma0 M).subtype).map ρ

omit [NeZero M] in
theorem mem_GH_iff (g : Fb K M ≃ₐ[K] Fb K M) :
    g ∈ GH H ρ ↔ ∃ γ : CongruenceSubgroup.Gamma0 M,
      (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H ∧ ρ γ = g := by
  simp only [GH, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]

variable (hρbot : ∀ γ : CongruenceSubgroup.Gamma0 M, (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M ⊥ → ρ γ = 1)

include hρbot in
theorem finite_range : Finite (ρ.range) := by
  let N : Subgroup (CongruenceSubgroup.Gamma0 M) :=
    (CohCarrier.GammaH M ⊥).subgroupOf (CongruenceSubgroup.Gamma0 M)
  have hG : (CohCarrier.GammaH M ⊥).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M ⊥)
  have hNfin : N.FiniteIndex := inferInstance
  have hN : N ≤ ρ.ker := by
    intro γ hγ
    rw [MonoidHom.mem_ker]
    exact hρbot γ (Subgroup.mem_subgroupOf.mp hγ)
  have hker : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hN
  have : Finite (CongruenceSubgroup.Gamma0 M ⧸ ρ.ker) := inferInstance
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv

include hρbot in
theorem finite_GH : Finite (GH H ρ) := by
  have : Finite (ρ.range) := finite_range ρ hρbot
  exact Finite.of_injective (Subgroup.inclusion (Subgroup.map_le_range ρ _))
    (Subgroup.inclusion_injective _)

omit [NeZero M] in
theorem actGH_smul (g : GH H ρ) (y : Fb K M) : g • y = (g : Fb K M ≃ₐ[K] Fb K M) y := rfl

include hρH in
omit [NeZero M] in
theorem forall_smul_eq_iff (y : Fb K M) :
    (∀ g : GH H ρ, g • y = y) ↔ (y : LaurentSeries K) ∈ FH K M H := by
  rw [hρH y]
  constructor
  · intro h γ hγ
    have := h ⟨ρ γ, (mem_GH_iff H ρ _).mpr ⟨γ, hγ, rfl⟩⟩
    rwa [actGH_smul] at this
  · intro h g
    obtain ⟨γ, hγ, hg⟩ := (mem_GH_iff H ρ _).mp g.2
    rw [actGH_smul, ← hg]
    exact h γ hγ

omit hneg in
include hρH hdia hfib hρbot in
theorem PhiFun_injective : Function.Injective (PhiFun H x c Ψ) := by
  intro s s' hss'
  have : Finite (GH H ρ) := finite_GH H ρ hρbot
  let : Fintype (GH H ρ) := Fintype.ofFinite _
  set P := pt H s with hP
  set P' := pt H s' with hP'
  have hres : res H (Ψ P').1 = res H (Ψ P).1 := by
    rw [← PhiFun_val, ← PhiFun_val, hss']

  have hagree : ∀ y : Fb K M, (∀ g : GH H ρ, g • y = y) →
      ((Ψ P').1 : Fb K M →+* Ω) y = ((Ψ P).1 : Fb K M →+* Ω) y := by
    intro y hy
    have hyH : (y : LaurentSeries K) ∈ FH K M H := (forall_smul_eq_iff H ρ hρH y).mp hy
    have hyy : incl H ⟨(y : LaurentSeries K), hyH⟩ = y :=
      Subtype.ext ((coe_incl H ⟨(y : LaurentSeries K), hyH⟩).trans
        (rfl : (((⟨(y : LaurentSeries K), hyH⟩ : FH K M H) : LaurentSeries K)) = (y : LaurentSeries K)))
    have := congrArg (fun φ : FH K M H →ₐ[K] Ω => φ ⟨(y : LaurentSeries K), hyH⟩) hres
    simp only [res_apply, hyy] at this
    exact this
  obtain ⟨g, hg⟩ := exists_smul_of_forall_fixed ((Ψ P).1 : Fb K M →+* Ω) ((Ψ P').1 : Fb K M →+* Ω) hagree
  obtain ⟨γ, hγH, hγg⟩ := (mem_GH_iff H ρ _).mp g.2

  set a : (ZMod M)ˣ := (CohCarrier.gamma0Units M γ)⁻¹ with ha
  have haH : a ∈ H := H.inv_mem (gamma0Units_mem_of_mem M γ hγH)
  let Pa : {P : Pt // addOrderOf P = M} := ⟨((a : ZMod M).val) • P.1, addOrderOf_units_smul P.2 a⟩
  have hPa : ((Ψ Pa).1 : Fb K M →ₐ[K] Ω) = ((Ψ P).1 : Fb K M →ₐ[K] Ω).comp (ρ γ : Fb K M →ₐ[K] Fb K M) :=
    hdia γ P Pa rfl
  have hP'a : ((Ψ P').1 : Fb K M →ₐ[K] Ω) = ((Ψ P).1 : Fb K M →ₐ[K] Ω).comp (ρ γ : Fb K M →ₐ[K] Fb K M) := by
    apply AlgHom.ext
    intro y
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hγg]
    exact hg y
  have hΨeq : Ψ P' = Ψ Pa := Subtype.ext (hP'a.trans hPa.symm)
  have hP0 := nsmul_of_addOrderOf_eq P.2
  have hmemA : Pa.1 ∈ orb H P.1 := ⟨a, mem_Hpm_of_mem H haH, rfl⟩
  have hmem : P'.1 ∈ orb H P.1 := by
    rcases hfib Pa P' hΨeq with h1 | h1
    · rw [h1]; exact hmemA
    · rw [h1]; exact neg_mem_orb H hP0 hmemA
  apply XH.ext'
  rw [pt_spec H s, pt_spec H s', ← hP, ← hP']
  exact (orb_eq_of_mem H hP0 hmem).symm

end Descent

end ModularCurve.QExpNaturality

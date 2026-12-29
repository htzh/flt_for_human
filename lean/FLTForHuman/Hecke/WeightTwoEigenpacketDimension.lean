/-
The weight-two minimal-level eigenpacket: from the complex good-Hecke eigenspace
of dimension one to the period-lattice eigenspace of dimension two.

This module is the WP2 assembly over the packaged complexification
`ModularCurve.Hecke.periodComplexEquiv` (`Hecke/WeightTwoPeriodComplexification.lean`)
and the base-change theorem `ModularCurve.Hecke.finrank_eigenspacePeriod_eq_two`
(`Hecke/WeightTwoEigenpacket.lean`).  Its headline is

`ModularCurve.Hecke.finrank_eigenspacePeriod_eq_two_of_S2`:

given a character `χ` of the complex good Hecke algebra `goodS2Alg M N hMN` on
`S₂(Γ_H(N, ⊥))` whose simultaneous eigenspace has complex dimension `1`, and a
character `m` of the rational good Hecke subalgebra `goodHeckeSubalgebra M N hMN`
whose values on the Hecke and diamond generators agree with `χ`, the `ℂ`-eigenspace
of `m` in the complexified period lattice `ℂ ⊗[ℤ] Λ_per(N)` has complex dimension

`2`.

The proof constructs the idempotent projector of `χ` in the reduced Artinian
`ℂ`-algebra `goodS2Alg`, transfers it through the Hecke/diamond-equivariant
complexification `G : ℂ ⊗[ℚ] (ℚ ⊗[ℤ] Λ_per(N)) ≃ Dual ℂ (S₂ × S₂)` (the diagonal
action on the two copies of `S₂`), and identifies the resulting eigenspace with
the `m`-eigenspace of the period lattice.

Supporting public statements:
* `mem_eigenspaceOf_iff`: the `eigenspaceOf` of a good character is the joint
  eigenspace of all elements of the algebra, not only of a chosen basis;
* `finrank_eigenspacePeriod_eq_eigenspaceOf`, `finrank_range_diagDualEnd_eq_two_mul`;
* `pullCharacter`, `pullCharacter_eq_m_of_agree`, `s2ImageA`, `G_s2ImageA`.

No pin row carries these exact statements; this is a new construction over the
ported period-lattice and Eichler--Shimura assets.
-/
module

public import FLTForHuman.Hecke.WeightTwoEigenpacket
public import FLTForHuman.Hecke.WeightTwoPeriodComplexification
public import FLTForHuman.Hecke.WeightTwoCohomology
public import FLTForHuman.Hecke.WeightTwoNebentypus
public import FLTForHuman.Hecke.WeightTwoSMO
public import FLTForHuman.Hecke.PeriodLatticeStability
public import FLTForHuman.Hecke.HeckeCommute
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.Period.PeriodMapHecke
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Maximal

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped TensorProduct MatrixGroups

namespace ModularCurve.Hecke


def goodS2Ops (M N : ℕ) [NeZero N] (hMN : N ∣ M) : Set (Module.End ℂ (S2 N)) :=
  { T | (∃ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
          T = CuspForm.heckeTLinH (H := ⊥) 2 hℓ
            (fun hℓN => hℓM (dvd_trans hℓN hMN))) ∨
        ∃ d : (ZMod N)ˣ, T = CuspForm.diamondLinH (H := ⊥) 2 d }

def goodS2Alg (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    Subalgebra ℂ (Module.End ℂ (S2 N)) :=
  Algebra.adjoin ℂ (goodS2Ops M N hMN)

theorem goodS2Ops_comm (M N : ℕ) [NeZero N] (hMN : N ∣ M)
    {T₁ T₂ : Module.End ℂ (S2 N)} (h₁ : T₁ ∈ goodS2Ops M N hMN)
    (h₂ : T₂ ∈ goodS2Ops M N hMN) : Commute T₁ T₂ := by
  rcases h₁ with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩
  · rcases h₂ with ⟨m, hm, hmM, rfl⟩ | ⟨e, rfl⟩
    · have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have : NeZero m := ⟨hm.ne_zero⟩
      rw [Commute]
      apply LinearMap.ext
      intro f
      simpa only [Module.End.mul_apply] using
        CuspForm.heckeTLinH_comm_heckeTLinH N ⊥ hℓ
          (fun h => hℓM (dvd_trans h hMN)) hm (fun h => hmM (dvd_trans h hMN)) f
    · have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      rw [Commute]
      apply LinearMap.ext
      intro f
      simpa only [Module.End.mul_apply] using
        CuspForm.heckeTLinH_comm_diamond N ⊥ 2 hℓ
          (fun h => hℓM (dvd_trans h hMN)) e f
  · rcases h₂ with ⟨m, hm, hmM, rfl⟩ | ⟨e, rfl⟩
    · have : NeZero m := ⟨hm.ne_zero⟩
      rw [Commute]
      apply LinearMap.ext
      intro f
      simpa only [Module.End.mul_apply] using
        (CuspForm.heckeTLinH_comm_diamond N ⊥ 2 hm
          (fun h => hmM (dvd_trans h hMN)) d f).symm
    · rw [Commute]
      apply LinearMap.ext
      intro f
      have h := CuspForm.diamondLinH_comm N ⊥ d e
      simpa only [Module.End.mul_apply, LinearMap.comp_apply] using
        congrArg (fun T => T f) h

theorem goodS2Alg_commute_mem (M N : ℕ) [NeZero N] (hMN : N ∣ M)
    {T₁ : Module.End ℂ (S2 N)} (h₁ : T₁ ∈ goodS2Alg M N hMN) :
    ∀ {T₂ : Module.End ℂ (S2 N)}, T₂ ∈ goodS2Alg M N hMN → Commute T₁ T₂ := by
  classical
  refine Algebra.adjoin_induction
    (p := fun x _ => ∀ {y : Module.End ℂ (S2 N)},
      y ∈ goodS2Alg M N hMN → Commute x y)
    ?_ ?_ ?_ ?_ h₁
  · intro x hx y hy
    refine Algebra.adjoin_induction
      (p := fun y _ => Commute x y) ?_ ?_ ?_ ?_ hy
    · intro z hz
      exact goodS2Ops_comm M N hMN hx hz
    · intro r
      exact Algebra.commute_algebraMap_right r x
    · intro z w _ _ hz hw
      exact hz.add_right hw
    · intro z w _ _ hz hw
      exact hz.mul_right hw
  · intro r y hy
    exact Algebra.commute_algebraMap_left r y
  · intro x y _ _ hx hy z hz
    exact (hx hz).add_left (hy hz)
  · intro x y _ _ hx hy z hz
    exact (hx hz).mul_left (hy hz)

theorem goodS2Alg_commute (M N : ℕ) [NeZero N] (hMN : N ∣ M)
    {T₁ T₂ : Module.End ℂ (S2 N)} (h₁ : T₁ ∈ goodS2Alg M N hMN)
    (h₂ : T₂ ∈ goodS2Alg M N hMN) : Commute T₁ T₂ :=
  goodS2Alg_commute_mem M N hMN h₁ h₂

instance isMulCommutative_goodS2Alg (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    IsMulCommutative (goodS2Alg M N hMN) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    intro x hx y hy _
    exact goodS2Ops_comm M N hMN hx hy)

open scoped IsMulCommutative in
instance goodS2AlgCommRing (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    CommRing (goodS2Alg M N hMN) := inferInstance


private theorem conjEnd_heckeT (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ
        (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN) =
      ModularCurve.Hecke.heckeTOpV (M := N) (H := ⊥) ℓ := by
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := (periodNormalizedEquiv N ⊥).surjective f
  rw [LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [ModularCurve.Hecke.diffEquiv_hecke_comm N ⊥ hℓ hℓN g]
  rfl

private theorem conjEnd_diamond (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ
        (CuspForm.diamondLinH (H := ⊥) 2 d) =
      ModularCurve.Hecke.diamondOpV (M := N) (H := ⊥) d := by
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := (periodNormalizedEquiv N ⊥).surjective f
  rw [LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  exact ModularCurve.diffEquiv_diamond N ⊥ d g

private theorem goodS2Alg_conj_le_goodHeckeAlgebra (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    ∀ T ∈ goodS2Alg M N hMN,
      (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ T ∈
        goodHeckeAlgebra (M := N) (H := ⊥) := by
  classical
  have hle : goodS2Alg M N hMN ≤
      (goodHeckeAlgebra (M := N) (H := ⊥)).comap
        ((periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ) := by
    rw [goodS2Alg, Algebra.adjoin_le_iff]
    rintro T (⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩)
    · have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      change (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ
        (CuspForm.heckeTLinH (H := ⊥) 2 hℓ (fun h => hℓM (dvd_trans h hMN))) ∈
          goodHeckeAlgebra (M := N) (H := ⊥)
      rw [conjEnd_heckeT N hℓ (fun h => hℓM (dvd_trans h hMN))]
      refine Algebra.subset_adjoin ⟨Sum.inl ⟨ℓ, ⟨hℓ, fun h => hℓM (dvd_trans h hMN)⟩⟩, ?_⟩
      rfl
    · change (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ
        (CuspForm.diamondLinH (H := ⊥) 2 d) ∈ goodHeckeAlgebra (M := N) (H := ⊥)
      rw [conjEnd_diamond N d]
      refine Algebra.subset_adjoin ⟨Sum.inr d, ?_⟩
      rfl
  intro T hT
  exact hle hT

theorem goodS2Alg_isReduced (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    IsReduced (goodS2Alg M N hMN) := by
  classical
  have : IsReduced (goodHeckeAlgebra (M := N) (H := ⊥)) :=
    goodHeckeAlgebra_isReduced (M := N) (H := ⊥)
  let φ : goodS2Alg M N hMN →ₐ[ℂ] goodHeckeAlgebra (M := N) (H := ⊥) :=
    { toFun := fun T =>
        ⟨(periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ (T : Module.End ℂ (S2 N)),
          goodS2Alg_conj_le_goodHeckeAlgebra M N hMN T T.2⟩
      map_one' := by
        apply Subtype.ext
        exact map_one ((periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ)
      map_zero' := by
        apply Subtype.ext
        exact map_zero ((periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ)
      map_mul' := fun x y => by
        apply Subtype.ext
        change (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ
          ((x : Module.End ℂ (S2 N)) * (y : Module.End ℂ (S2 N))) =
          (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ (x : Module.End ℂ (S2 N)) *
            (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ (y : Module.End ℂ (S2 N))
        exact map_mul _ _ _
      map_add' := fun x y => by
        apply Subtype.ext
        change (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ
          ((x : Module.End ℂ (S2 N)) + (y : Module.End ℂ (S2 N))) =
          (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ (x : Module.End ℂ (S2 N)) +
            (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ (y : Module.End ℂ (S2 N))
        exact map_add _ _ _
      commutes' := fun r => by
        apply Subtype.ext
        exact ((periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ).commutes r }
  have hinj : Function.Injective φ := by
    intro x y h
    have h' : (x : Module.End ℂ (S2 N)) = (y : Module.End ℂ (S2 N)) :=
      (periodNormalizedEquiv N ⊥).conjAlgEquiv ℂ |>.injective (congrArg Subtype.val h)
    exact Subtype.ext h'
  exact isReduced_of_injective φ hinj


private theorem S2_finiteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (S2 N) := by
  have : (CohCarrier.GammaH N ⊥).FiniteIndex := gamma_bot_finiteIndex N
  exact CuspForm.finiteDimensional_of_isArithmetic (CohCarrier.GammaH N ⊥) 2

private theorem goodS2Alg_finiteDimensional (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    FiniteDimensional ℂ (goodS2Alg M N hMN) := by
  have := S2_finiteDimensional N
  infer_instance

theorem goodS2Alg_isArtinian (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    IsArtinianRing (goodS2Alg M N hMN) := by
  have := goodS2Alg_finiteDimensional M N hMN
  exact IsArtinianRing.of_finite ℂ (goodS2Alg M N hMN)

theorem exists_eigenProjector {A : Type*} [CommRing A] [Algebra ℂ A]
    [IsArtinianRing A] [IsReduced A] (χ : A →ₐ[ℂ] ℂ) :
    ∃ e : A, e * e = e ∧ χ e = 1 ∧ ∀ a : A, a * e = χ a • e := by
  classical
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  let I : Ideal A := RingHom.ker χ.toRingHom
  have hsurj : Function.Surjective χ.toRingHom := by
    intro c
    refine ⟨algebraMap ℂ A c, ?_⟩
    exact χ.commutes c
  obtain ⟨g, hgid, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have hg2 : g * g = g := hgid.eq
  refine ⟨1 - g, ?_, ?_, ?_⟩
  · calc
      (1 - g) * (1 - g) = 1 - g - g + g * g := by ring
      _ = 1 - g := by rw [hg2]; ring
  · have hgI : g ∈ I := by rw [hI]; exact Ideal.subset_span (Set.mem_singleton g)
    have hχg : χ g = 0 := by
      have : χ.toRingHom g = 0 := hgI
      simpa using this
    rw [map_sub, map_one, hχg, sub_zero]
  · intro a
    have hmem : a - χ a • (1 : A) ∈ I := by
      change χ (a - χ a • (1 : A)) = 0
      simp
    rw [hI] at hmem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← sub_eq_zero]
    calc
      a * (1 - g) - χ a • (1 - g)
          = (a - χ a • (1 : A)) * (1 - g) := by
              rw [sub_mul, smul_mul_assoc, one_mul]
      _ = (b * g) * (1 - g) := by rw [hb]
      _ = b * (g * (1 - g)) := by rw [mul_assoc]
      _ = b * (g - g * g) := by rw [mul_sub, mul_one]
      _ = 0 := by rw [hg2, sub_self, mul_zero]

abbrev cancelLatticeBaseChange (N : ℕ) [NeZero N] :
    ℂ ⊗[ℚ] QPeriodLatticeOfBot N ≃ₗ[ℂ] ℂ ⊗[ℤ] PeriodLatticeOfBot N :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (PeriodLatticeOfBot N)

noncomputable def G (N : ℕ) [NeZero N] :
    ℂ ⊗[ℚ] QPeriodLatticeOfBot N ≃ₗ[ℂ] Module.Dual ℂ (S2 N × S2 N) :=
  (cancelLatticeBaseChange N).trans (periodComplexEquiv N)

theorem periodComplexEquiv_heckeTLambda_all (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (y : ℂ ⊗[ℤ] PeriodLatticeOfBot N) :
    periodComplexEquiv N (LinearMap.baseChange ℂ (heckeTLambda N hℓ hℓM) y) =
      diagDualEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) (periodComplexEquiv N y) := by
  induction y using TensorProduct.inductionOn with
  | tmul c lam =>
      rw [LinearMap.baseChange_tmul]
      exact periodComplexEquiv_heckeTLambda N hℓ hℓM c lam
  | add y z hy hz =>
      simp only [map_add, hy, hz]

theorem periodComplexEquiv_diamondLambda_all (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (y : ℂ ⊗[ℤ] PeriodLatticeOfBot N) :
    periodComplexEquiv N (LinearMap.baseChange ℂ (diamondLambda N d) y) =
      diagDualEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) (periodComplexEquiv N y) := by
  induction y using TensorProduct.inductionOn with
  | tmul c lam =>
      rw [LinearMap.baseChange_tmul]
      exact periodComplexEquiv_diamondLambda N d c lam
  | add y z hy hz =>
      simp only [map_add, hy, hz]

theorem G_heckeTLambda (N : ℕ) [NeZero N] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (LinearMap.baseChange ℂ (LinearMap.baseChange ℚ (heckeTLambda N hℓ hℓM)) x) =
      diagDualEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) (G N x) := by
  have hbb := LinearMap.baseChange_baseChange (R := ℤ) (A := ℚ) (B := ℂ)
    (f := heckeTLambda N hℓ hℓM)
  change periodComplexEquiv N
    (cancelLatticeBaseChange N (LinearMap.baseChange ℂ (LinearMap.baseChange ℚ (heckeTLambda N hℓ hℓM)) x)) = _
  rw [hbb]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply]
  exact periodComplexEquiv_heckeTLambda_all N hℓ hℓM (cancelLatticeBaseChange N x)

theorem G_diamondLambda (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (LinearMap.baseChange ℂ (LinearMap.baseChange ℚ (diamondLambda N d)) x) =
      diagDualEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) (G N x) := by
  have hbb := LinearMap.baseChange_baseChange (R := ℤ) (A := ℚ) (B := ℂ)
    (f := diamondLambda N d)
  change periodComplexEquiv N
    (cancelLatticeBaseChange N (LinearMap.baseChange ℂ (LinearMap.baseChange ℚ (diamondLambda N d)) x)) = _
  rw [hbb]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply]
  exact periodComplexEquiv_diamondLambda_all N d (cancelLatticeBaseChange N x)

theorem heckeTLambda_baseChange_mem_goodHeckeSubalgebra
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    LinearMap.baseChange ℚ (heckeTLambda N hℓ
        (fun hℓN => hℓM (dvd_trans hℓN hMN))) ∈
      goodHeckeSubalgebra M N hMN := by
  rw [goodHeckeSubalgebra]
  refine Algebra.subset_adjoin ?_
  left
  exact ⟨ℓ, hℓ, hℓM, rfl⟩

theorem diamondLambda_baseChange_mem_goodHeckeSubalgebra
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) (d : (ZMod N)ˣ) :
    LinearMap.baseChange ℚ (diamondLambda N d) ∈ goodHeckeSubalgebra M N hMN := by
  rw [goodHeckeSubalgebra]
  refine Algebra.subset_adjoin ?_
  right
  exact ⟨d, rfl⟩

theorem heckeTLinH_mem_goodS2Alg (M N : ℕ) [NeZero N] (hMN : N ∣ M) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    CuspForm.heckeTLinH (H := ⊥) 2 hℓ (fun hℓN => hℓM (dvd_trans hℓN hMN)) ∈
      goodS2Alg M N hMN := by
  rw [goodS2Alg]
  refine Algebra.subset_adjoin ?_
  left
  exact ⟨ℓ, hℓ, hℓM, rfl⟩

theorem diamondLinH_mem_goodS2Alg (M N : ℕ) [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) :
    CuspForm.diamondLinH (H := ⊥) 2 d ∈ goodS2Alg M N hMN := by
  rw [goodS2Alg]
  refine Algebra.subset_adjoin ?_
  right
  exact ⟨d, rfl⟩

noncomputable def heckeGenA (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) : goodHeckeSubalgebra M N hMN :=
  ⟨LinearMap.baseChange ℚ (heckeTLambda N hℓ (fun hℓN => hℓM (dvd_trans hℓN hMN))),
    heckeTLambda_baseChange_mem_goodHeckeSubalgebra M N hMN hℓ hℓM⟩

noncomputable def diamondGenA (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) : goodHeckeSubalgebra M N hMN :=
  ⟨LinearMap.baseChange ℚ (diamondLambda N d),
    diamondLambda_baseChange_mem_goodHeckeSubalgebra M N hMN d⟩

noncomputable def heckeGenS2 (M N : ℕ) [NeZero N] (hMN : N ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) : goodS2Alg M N hMN :=
  ⟨CuspForm.heckeTLinH (H := ⊥) 2 hℓ (fun hℓN => hℓM (dvd_trans hℓN hMN)),
    heckeTLinH_mem_goodS2Alg M N hMN hℓ hℓM⟩

noncomputable def diamondGenS2 (M N : ℕ) [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) : goodS2Alg M N hMN :=
  ⟨CuspForm.diamondLinH (H := ⊥) 2 d, diamondLinH_mem_goodS2Alg M N hMN d⟩

private theorem dualMap_mul_rev {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : Module.End ℂ V) :
    (f * g).dualMap = g.dualMap * f.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp only [Module.End.mul_apply, LinearMap.dualMap_apply]

private theorem dualMap_add' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : Module.End ℂ V) :
    (f + g).dualMap = f.dualMap + g.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [LinearMap.dualMap_apply]

private theorem dualMap_smul' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (f : Module.End ℂ V) :
    (c • f).dualMap = c • f.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [LinearMap.dualMap_apply]

private theorem diagDualEnd_zero (N : ℕ) [NeZero N] : diagDualEnd N 0 = 0 := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [diagDualEnd]

private theorem diagDualEnd_one (N : ℕ) [NeZero N] : diagDualEnd N 1 = 1 := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [diagDualEnd]

private theorem diagDualEnd_add (N : ℕ) [NeZero N] (T₁ T₂ : Module.End ℂ (S2 N)) :
    diagDualEnd N (T₁ + T₂) = diagDualEnd N T₁ + diagDualEnd N T₂ := by
  change (LinearMap.prodMap (T₁ + T₂) (T₁ + T₂)).dualMap =
    (LinearMap.prodMap T₁ T₁).dualMap + (LinearMap.prodMap T₂ T₂).dualMap
  rw [LinearMap.prodMap_add]
  exact dualMap_add' _ _

private theorem diagDualEnd_smul (N : ℕ) [NeZero N] (c : ℂ) (T : Module.End ℂ (S2 N)) :
    diagDualEnd N (c • T) = c • diagDualEnd N T := by
  change (LinearMap.prodMap (c • T) (c • T)).dualMap =
    c • (LinearMap.prodMap T T).dualMap
  rw [LinearMap.prodMap_smul]
  exact dualMap_smul' c _

private theorem diagDualEnd_sub (N : ℕ) [NeZero N] (T₁ T₂ : Module.End ℂ (S2 N)) :
    diagDualEnd N (T₁ - T₂) = diagDualEnd N T₁ - diagDualEnd N T₂ := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change φ ((T₁ - T₂) x, (T₁ - T₂) y) =
    φ (T₁ x, T₁ y) - φ (T₂ x, T₂ y)
  rw [show ((T₁ - T₂) x, (T₁ - T₂) y) = (T₁ x, T₁ y) - (T₂ x, T₂ y) by simp]
  exact map_sub φ _ _

private theorem diagDualEnd_mul_rev (N : ℕ) [NeZero N] (T₁ T₂ : Module.End ℂ (S2 N)) :
    diagDualEnd N (T₁ * T₂) = diagDualEnd N T₂ * diagDualEnd N T₁ := by
  change (LinearMap.prodMap (T₁ * T₂) (T₁ * T₂)).dualMap =
    (LinearMap.prodMap T₂ T₂).dualMap * (LinearMap.prodMap T₁ T₁).dualMap
  rw [← LinearMap.prodMap_mul]
  exact dualMap_mul_rev _ _

private theorem diagDualEnd_mul_comm (N : ℕ) [NeZero N] {T₁ T₂ : Module.End ℂ (S2 N)}
    (h : Commute T₁ T₂) :
    diagDualEnd N (T₁ * T₂) = diagDualEnd N T₁ * diagDualEnd N T₂ := by
  rw [diagDualEnd_mul_rev]
  have h2 : diagDualEnd N T₁ * diagDualEnd N T₂ = diagDualEnd N (T₂ * T₁) := by
    rw [diagDualEnd_mul_rev]
  rw [h2, ← h.eq, diagDualEnd_mul_rev]

private theorem diagDualEnd_injective (N : ℕ) [NeZero N] :
    Function.Injective (diagDualEnd N) := by
  classical
  intro T₁ T₂ h
  apply sub_eq_zero.mp
  have hD : diagDualEnd N (T₁ - T₂) = 0 := by
    rw [diagDualEnd_sub, h, sub_self]
  have hDv : ∀ v : S2 N, (T₁ - T₂) v = 0 := by
    intro v
    have hall : ∀ φ : Module.Dual ℂ (S2 N), φ ((T₁ - T₂) v) = 0 := by
      intro φ
      let φ' : Module.Dual ℂ (S2 N × S2 N) :=
        { toFun := fun z => φ z.1
          map_add' := by intro z w; simp
          map_smul' := by intro c z; simp }
      have hzero := congrArg (fun L : Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)) =>
        L φ' (v, 0)) hD
      simpa [diagDualEnd, LinearMap.dualMap_apply, LinearMap.prodMap_apply, φ'] using hzero
    exact (Module.forall_dual_apply_eq_zero_iff ℂ ((T₁ - T₂) v)).mp hall
  exact LinearMap.ext hDv

private theorem diagDualEnd_algebraMap (N : ℕ) [NeZero N] (c : ℂ) :
    diagDualEnd N (algebraMap ℂ (Module.End ℂ (S2 N)) c) =
      algebraMap ℂ (Module.End ℂ (Module.Dual ℂ (S2 N × S2 N))) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact diagDualEnd_smul N c 1

private theorem baseChange_end_algebraMap (N : ℕ) [NeZero N] (r : ℚ) :
    LinearMap.baseChange ℂ
        (algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r) =
      algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N)) (algebraMap ℚ ℂ r) := by
  rw [← IsScalarTower.algebraMap_apply ℚ ℂ
    (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N))]
  exact (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)).commutes r

private theorem baseChange_end_add (N : ℕ) [NeZero N]
    (x y : Module.End ℚ (QPeriodLatticeOfBot N)) :
    LinearMap.baseChange ℂ (x + y) =
      LinearMap.baseChange ℂ x + LinearMap.baseChange ℂ y := by
  exact map_add (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)) x y

private theorem baseChange_end_mul (N : ℕ) [NeZero N]
    (x y : Module.End ℚ (QPeriodLatticeOfBot N)) :
    LinearMap.baseChange ℂ (x * y) =
      LinearMap.baseChange ℂ x * LinearMap.baseChange ℂ y := by
  exact map_mul (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)) x y

theorem exists_diagDualEnd_of_mem_goodHeckeSubalgebra
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (ha : a ∈ goodHeckeSubalgebra M N hMN) :
    ∃ T : Module.End ℂ (S2 N), T ∈ goodS2Alg M N hMN ∧
      ∀ x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N,
        G N (LinearMap.baseChange ℂ a x) = diagDualEnd N T (G N x) := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
      rcases ha with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩
      · have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
        have : NeZero ℓ := ⟨hℓ.ne_zero⟩
        refine ⟨CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN,
          heckeTLinH_mem_goodS2Alg M N hMN hℓ hℓM, ?_⟩
        intro x
        exact G_heckeTLambda N hℓ hℓN x
      · refine ⟨CuspForm.diamondLinH (H := ⊥) 2 d,
          diamondLinH_mem_goodS2Alg M N hMN d, ?_⟩
        intro x
        exact G_diamondLambda N d x
  | algebraMap r =>
      refine ⟨algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r),
        (goodS2Alg M N hMN).algebraMap_mem _, ?_⟩
      intro z
      rw [baseChange_end_algebraMap N r]
      have h1 : ∀ y, (algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N))
          (algebraMap ℚ ℂ r)) y = (algebraMap ℚ ℂ r) • y := by
        intro y
        rw [Algebra.algebraMap_eq_smul_one]
        simp
      have h3 : ∀ y, (algebraMap ℂ (Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)))
          (algebraMap ℚ ℂ r)) y = (algebraMap ℚ ℂ r) • y := by
        intro y
        rw [Algebra.algebraMap_eq_smul_one]
        simp
      rw [h1, map_smul (G N), diagDualEnd_algebraMap, h3]
  | add x y hx hy ihx ihy =>
      rcases ihx with ⟨T₁, h₁, hT₁⟩
      rcases ihy with ⟨T₂, h₂, hT₂⟩
      refine ⟨T₁ + T₂, add_mem h₁ h₂, ?_⟩
      intro z
      rw [baseChange_end_add N x y, LinearMap.add_apply, map_add (G N), hT₁ z, hT₂ z,
        diagDualEnd_add]
      simp only [LinearMap.add_apply]
  | mul x y hx hy ihx ihy =>
      rcases ihx with ⟨T₁, h₁, hT₁⟩
      rcases ihy with ⟨T₂, h₂, hT₂⟩
      refine ⟨T₁ * T₂, mul_mem h₁ h₂, ?_⟩
      intro z
      rw [baseChange_end_mul N x y, Module.End.mul_apply]
      change G N (LinearMap.baseChange ℂ x (LinearMap.baseChange ℂ y z)) =
        diagDualEnd N (T₁ * T₂) (G N z)
      rw [hT₁ (LinearMap.baseChange ℂ y z), hT₂ z]
      rw [diagDualEnd_mul_comm N (goodS2Alg_commute M N hMN h₁ h₂)]
      simp only [Module.End.mul_apply]

noncomputable def s2Image (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (ha : a ∈ goodHeckeSubalgebra M N hMN) : Module.End ℂ (S2 N) :=
  Classical.choose (exists_diagDualEnd_of_mem_goodHeckeSubalgebra M N hMN a ha)

theorem s2Image_mem (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (ha : a ∈ goodHeckeSubalgebra M N hMN) :
    s2Image M N hMN a ha ∈ goodS2Alg M N hMN :=
  (Classical.choose_spec (exists_diagDualEnd_of_mem_goodHeckeSubalgebra M N hMN a ha)).1

private theorem G_s2Image (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (ha : a ∈ goodHeckeSubalgebra M N hMN)
    (x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (LinearMap.baseChange ℂ a x) =
      diagDualEnd N (s2Image M N hMN a ha) (G N x) :=
  (Classical.choose_spec (exists_diagDualEnd_of_mem_goodHeckeSubalgebra M N hMN a ha)).2 x

private theorem s2Image_unique (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (ha : a ∈ goodHeckeSubalgebra M N hMN) {T : Module.End ℂ (S2 N)}
    (_hT : T ∈ goodS2Alg M N hMN)
    (h : ∀ x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N,
      G N (LinearMap.baseChange ℂ a x) = diagDualEnd N T (G N x)) :
    T = s2Image M N hMN a ha := by
  apply diagDualEnd_injective
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (G N).surjective y
  rw [← h x, G_s2Image M N hMN a ha x]

private theorem G_algebraMap (N : ℕ) [NeZero N] (r : ℚ)
    (z : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (LinearMap.baseChange ℂ (algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r) z) =
      diagDualEnd N (algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r)) (G N z) := by
  have h1 : LinearMap.baseChange ℂ
      (algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r) =
      algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N)) (algebraMap ℚ ℂ r) :=
    baseChange_end_algebraMap N r
  have h3 : ∀ y, (algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N))
      (algebraMap ℚ ℂ r)) y = (algebraMap ℚ ℂ r) • y := by
    intro y
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  have h4 : ∀ y, (algebraMap ℂ (Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)))
      (algebraMap ℚ ℂ r)) y = (algebraMap ℚ ℂ r) • y := by
    intro y
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  rw [h1, h3, map_smul (G N), diagDualEnd_algebraMap, h4]

noncomputable def s2ImageA (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : goodHeckeSubalgebra M N hMN) : goodS2Alg M N hMN :=
  ⟨s2Image M N hMN (a : Module.End ℚ (QPeriodLatticeOfBot N)) a.2,
    s2Image_mem M N hMN (a : Module.End ℚ (QPeriodLatticeOfBot N)) a.2⟩

private theorem s2ImageA_unique (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : goodHeckeSubalgebra M N hMN) {T : Module.End ℂ (S2 N)}
    (hT : T ∈ goodS2Alg M N hMN)
    (h : ∀ x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N,
      G N (LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N)) x) =
        diagDualEnd N T (G N x)) :
    T = s2ImageA M N hMN a :=
  s2Image_unique M N hMN _ a.2 hT h

private theorem s2ImageA_zero (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    (s2ImageA M N hMN 0 : Module.End ℂ (S2 N)) = 0 := by
  symm
  refine s2ImageA_unique M N hMN 0 (goodS2Alg M N hMN).zero_mem
    (T := 0) ?_
  intro z
  rw [show ((0 : goodHeckeSubalgebra M N hMN) :
    Module.End ℚ (QPeriodLatticeOfBot N)) = 0 from rfl]
  rw [show LinearMap.baseChange ℂ (0 : Module.End ℚ (QPeriodLatticeOfBot N)) = 0 from
    map_zero (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N))]
  simp [diagDualEnd_zero]

private theorem s2ImageA_one (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    (s2ImageA M N hMN 1 : Module.End ℂ (S2 N)) = 1 := by
  symm
  refine s2ImageA_unique M N hMN 1 (goodS2Alg M N hMN).one_mem
    (T := 1) ?_
  intro z
  rw [show ((1 : goodHeckeSubalgebra M N hMN) :
    Module.End ℚ (QPeriodLatticeOfBot N)) = 1 from rfl]
  rw [show LinearMap.baseChange ℂ (1 : Module.End ℚ (QPeriodLatticeOfBot N)) = 1 from
    map_one (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N))]
  simp [diagDualEnd_one]

private theorem s2ImageA_add (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a b : goodHeckeSubalgebra M N hMN) :
    (s2ImageA M N hMN (a + b) : Module.End ℂ (S2 N)) =
      s2ImageA M N hMN a + s2ImageA M N hMN b := by
  symm
  refine s2ImageA_unique M N hMN (a + b)
    (add_mem (s2ImageA M N hMN a).2 (s2ImageA M N hMN b).2) (T := _) ?_
  intro z
  change G N (LinearMap.baseChange ℂ
    ((a : Module.End ℚ (QPeriodLatticeOfBot N)) +
      (b : Module.End ℚ (QPeriodLatticeOfBot N))) z) =
    diagDualEnd N ((s2ImageA M N hMN a : Module.End ℂ (S2 N)) +
      (s2ImageA M N hMN b : Module.End ℂ (S2 N))) (G N z)
  rw [baseChange_end_add N (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (b : Module.End ℚ (QPeriodLatticeOfBot N)), LinearMap.add_apply, map_add (G N),
    G_s2Image M N hMN _ a.2 z, G_s2Image M N hMN _ b.2 z, diagDualEnd_add]
  simp only [LinearMap.add_apply, s2ImageA]

private theorem s2ImageA_mul (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a b : goodHeckeSubalgebra M N hMN) :
    (s2ImageA M N hMN (a * b) : Module.End ℂ (S2 N)) =
      s2ImageA M N hMN a * s2ImageA M N hMN b := by
  symm
  refine s2ImageA_unique M N hMN (a * b)
    (mul_mem (s2ImageA M N hMN a).2 (s2ImageA M N hMN b).2) (T := _) ?_
  intro z
  change G N (LinearMap.baseChange ℂ
    ((a : Module.End ℚ (QPeriodLatticeOfBot N)) *
      (b : Module.End ℚ (QPeriodLatticeOfBot N))) z) =
    diagDualEnd N ((s2ImageA M N hMN a : Module.End ℂ (S2 N)) *
      (s2ImageA M N hMN b : Module.End ℂ (S2 N))) (G N z)
  rw [baseChange_end_mul N (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (b : Module.End ℚ (QPeriodLatticeOfBot N)), Module.End.mul_apply]
  change G N (LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (LinearMap.baseChange ℂ (b : Module.End ℚ (QPeriodLatticeOfBot N)) z)) = _
  rw [G_s2Image M N hMN _ a.2 (LinearMap.baseChange ℂ
      (b : Module.End ℚ (QPeriodLatticeOfBot N)) z),
    G_s2Image M N hMN _ b.2 z,
    diagDualEnd_mul_comm N (goodS2Alg_commute M N hMN
      (s2ImageA M N hMN a).2 (s2ImageA M N hMN b).2)]
  simp only [Module.End.mul_apply, s2ImageA]

private theorem s2ImageA_algebraMap (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (r : ℚ) :
    (s2ImageA M N hMN (algebraMap ℚ (goodHeckeSubalgebra M N hMN) r) :
        Module.End ℂ (S2 N)) =
      algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r) := by
  symm
  have hmem : algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r) ∈
      goodS2Alg M N hMN := (goodS2Alg M N hMN).algebraMap_mem (algebraMap ℚ ℂ r)
  refine s2ImageA_unique M N hMN (algebraMap ℚ (goodHeckeSubalgebra M N hMN) r) hmem
    (T := algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r)) ?_
  intro z
  have hcoeeq : ((algebraMap ℚ (goodHeckeSubalgebra M N hMN) r :
      goodHeckeSubalgebra M N hMN) : Module.End ℚ (QPeriodLatticeOfBot N)) =
      algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r := rfl
  rw [hcoeeq]
  exact G_algebraMap N r z

private theorem s2ImageA_heckeGen (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) : Module.End ℂ (S2 N)) =
      (heckeGenS2 M N hMN hℓ hℓM : Module.End ℂ (S2 N)) := by
  symm
  refine s2ImageA_unique M N hMN (heckeGenA M N hMN hℓ hℓM)
    (heckeGenS2 M N hMN hℓ hℓM).2 (T := _) ?_
  intro x
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  exact G_heckeTLambda N hℓ (fun hℓN => hℓM (dvd_trans hℓN hMN)) x

private theorem s2ImageA_diamondGen (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) :
    (s2ImageA M N hMN (diamondGenA M N hMN d) : Module.End ℂ (S2 N)) =
      (diamondGenS2 M N hMN d : Module.End ℂ (S2 N)) := by
  symm
  refine s2ImageA_unique M N hMN (diamondGenA M N hMN d)
    (diamondGenS2 M N hMN d).2 (T := _) ?_
  intro x
  exact G_diamondLambda N d x

theorem mem_eigenspaceOf_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : Subalgebra ℚ (Module.End ℚ V)) [Module.Finite ℚ A]
    {L : Type*} [Field L] [Algebra ℚ L] (m : A →ₐ[ℚ] L) (x : L ⊗[ℚ] V) :
    x ∈ eigenspaceOf V A L m ↔
      ∀ a : A, LinearMap.baseChange L (a : Module.End ℚ V) x = m a • x := by
  rw [eigenspaceOf]
  let : Module.Free ℚ A := Module.Free.of_divisionRing ℚ A
  change x ∈ (⨅ i : Fin (Module.finrank ℚ A),
    LinearMap.ker (LinearMap.baseChange L
      (((Module.finBasis ℚ A) i : A) : Module.End ℚ V) -
        m ((Module.finBasis ℚ A) i) • 1)) ↔ _
  rw [Submodule.mem_iInf]
  let b := Module.finBasis ℚ A
  have hzero : LinearMap.baseChange L (0 : Module.End ℚ V) = 0 :=
    map_zero (Module.End.baseChangeHom ℚ L V)
  have hsum : ∀ (s : Finset (Fin (Module.finrank ℚ A)))
      (f : Fin (Module.finrank ℚ A) → Module.End ℚ V),
      LinearMap.baseChange L (∑ i ∈ s, f i) =
        ∑ i ∈ s, LinearMap.baseChange L (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.baseChange_add, ih]
  have hsmul : ∀ (r : ℚ) (f : Module.End ℚ V),
      LinearMap.baseChange L (r • f) =
        (algebraMap ℚ L r) • LinearMap.baseChange L f := by
    intro r f
    rw [LinearMap.baseChange_smul]
    exact (algebraMap_smul L r (LinearMap.baseChange L f)).symm
  constructor
  · intro hx a
    have hx' : ∀ i, LinearMap.baseChange L ((b i : A) : Module.End ℚ V) x = m (b i) • x := by
      intro i
      have hi := hx i
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hi
      exact hi
    have ha : (a : Module.End ℚ V) =
        ∑ i, (b.repr a i : ℚ) • ((b i : A) : Module.End ℚ V) := by
      have h := b.sum_repr a
      rw [show (a : Module.End ℚ V) =
          ((∑ i, b.repr a i • b i : A) : Module.End ℚ V) from congrArg _ h.symm]
      change Subalgebra.val A (∑ i, b.repr a i • b i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
    have hbase : LinearMap.baseChange L (a : Module.End ℚ V) =
        ∑ i, (algebraMap ℚ L (b.repr a i)) •
          LinearMap.baseChange L ((b i : A) : Module.End ℚ V) := by
      rw [ha]
      rw [hsum Finset.univ (fun i => (b.repr a i : ℚ) • ((b i : A) : Module.End ℚ V))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hsmul (b.repr a i) _
    calc
      LinearMap.baseChange L (a : Module.End ℚ V) x
          = (∑ i, (algebraMap ℚ L (b.repr a i)) •
              LinearMap.baseChange L ((b i : A) : Module.End ℚ V)) x := by rw [hbase]
      _ = ∑ i, (algebraMap ℚ L (b.repr a i)) •
              (LinearMap.baseChange L ((b i : A) : Module.End ℚ V) x) := by
            simp [LinearMap.sum_apply, LinearMap.smul_apply]
      _ = ∑ i, (algebraMap ℚ L (b.repr a i)) • (m (b i) • x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hx' i]
      _ = (∑ i, (algebraMap ℚ L (b.repr a i)) * m (b i)) • x := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]
      _ = m a • x := by
            congr 1
            have h := b.sum_repr a
            have h2 : m a = ∑ i, (algebraMap ℚ L (b.repr a i)) * m (b i) := by
              have hh := congrArg m h.symm
              rw [map_sum] at hh
              simp only [map_smul] at hh
              rw [hh]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Algebra.algebraMap_eq_smul_one]
              rw [smul_mul_assoc, one_mul]
            rw [h2]
  · intro h i
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact h (b i)

private theorem eigenspacePeriod_eq_map (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ) :
    eigenspacePeriod M N hMN ℂ m =
      (eigenspaceOf (QPeriodLatticeOfBot N) (goodHeckeSubalgebra M N hMN) ℂ m).map
        (cancelLatticeBaseChange N).toLinearMap := by
  rfl

theorem finrank_eigenspacePeriod_eq_eigenspaceOf
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ) :
    Module.finrank ℂ ↥(eigenspacePeriod M N hMN ℂ m) =
      Module.finrank ℂ ↥(eigenspaceOf (QPeriodLatticeOfBot N)
        (goodHeckeSubalgebra M N hMN) ℂ m) := by
  rw [eigenspacePeriod_eq_map M N hMN m]
  exact ((cancelLatticeBaseChange N).submoduleMap _).finrank_eq.symm

private noncomputable def prodSubmoduleEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p q : Submodule ℂ V) : ↥(p.prod q) ≃ₗ[ℂ] ↥p × ↥q where
  toFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  invFun z := ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
  map_add' z w := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' c z := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem finrank_range_diagDualEnd_eq_two_mul (N : ℕ) [NeZero N]
    (e : Module.End ℂ (S2 N)) :
    Module.finrank ℂ ↥(LinearMap.range (diagDualEnd N e)) =
      2 * Module.finrank ℂ ↥(LinearMap.range e) := by
  have : FiniteDimensional ℂ (S2 N) := S2_finiteDimensional N
  change Module.finrank ℂ ↥(LinearMap.range
    (LinearMap.prodMap e e).dualMap) = _
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, LinearMap.range_prodMap]
  rw [(prodSubmoduleEquiv e.range e.range).finrank_eq]
  rw [Module.finrank_prod]
  omega

theorem G_s2ImageA (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : goodHeckeSubalgebra M N hMN) (x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (LinearMap.baseChange ℂ
        (a : Module.End ℚ (QPeriodLatticeOfBot N)) x) =
      diagDualEnd N (s2ImageA M N hMN a) (G N x) :=
  G_s2Image M N hMN (a : Module.End ℚ (QPeriodLatticeOfBot N)) a.2 x

noncomputable def pullCharacter (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) :
    goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ where
  toFun a := χ (s2ImageA M N hMN a)
  map_one' := by
    rw [show s2ImageA M N hMN 1 = 1 from Subtype.ext (s2ImageA_one M N hMN)]
    exact χ.map_one
  map_zero' := by
    rw [show s2ImageA M N hMN 0 = 0 from Subtype.ext (s2ImageA_zero M N hMN)]
    exact χ.map_zero
  map_add' := fun a b => by
    rw [show s2ImageA M N hMN (a + b) =
        s2ImageA M N hMN a + s2ImageA M N hMN b from Subtype.ext (s2ImageA_add M N hMN a b)]
    exact χ.map_add _ _
  map_mul' := fun a b => by
    rw [show s2ImageA M N hMN (a * b) =
        s2ImageA M N hMN a * s2ImageA M N hMN b from Subtype.ext (s2ImageA_mul M N hMN a b)]
    exact χ.map_mul _ _
  commutes' := fun r => by
    rw [show s2ImageA M N hMN (algebraMap ℚ (goodHeckeSubalgebra M N hMN) r) =
        algebraMap ℂ (goodS2Alg M N hMN) (algebraMap ℚ ℂ r) from by
      apply Subtype.ext
      rw [s2ImageA_algebraMap M N hMN r]
      rfl]
    exact χ.commutes (algebraMap ℚ ℂ r)

theorem pullCharacter_eq_m_of_agree
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ)
    (hmT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m (heckeGenA M N hMN hℓ hℓM) = χ (heckeGenS2 M N hMN hℓ hℓM))
    (hmD : ∀ d : (ZMod N)ˣ,
      m (diamondGenA M N hMN d) = χ (diamondGenS2 M N hMN d)) :
    pullCharacter M N hMN χ = m := by
  classical
  apply AlgHom.adjoin_ext (s := goodOps M N hMN)
  intro x hx
  rcases hx with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩
  · have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    change χ (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM)) =
      m (heckeGenA M N hMN hℓ hℓM)
    rw [show s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) =
        heckeGenS2 M N hMN hℓ hℓM from Subtype.ext (s2ImageA_heckeGen M N hMN hℓ hℓM)]
    exact (hmT ℓ hℓ hℓM).symm
  · change χ (s2ImageA M N hMN (diamondGenA M N hMN d)) =
      m (diamondGenA M N hMN d)
    rw [show s2ImageA M N hMN (diamondGenA M N hMN d) =
        diamondGenS2 M N hMN d from Subtype.ext (s2ImageA_diamondGen M N hMN d)]
    exact (hmD d).symm

private theorem mem_range_eB_iff (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    {eC : goodS2Alg M N hMN}
    (hχeC : χ eC = 1)
    (heCproj : ∀ a : goodS2Alg M N hMN, a * eC = χ a • eC)
    (y : Module.Dual ℂ (S2 N × S2 N)) :
    y ∈ LinearMap.range (diagDualEnd N (eC : Module.End ℂ (S2 N))) ↔
      ∀ T : goodS2Alg M N hMN,
        diagDualEnd N (T : Module.End ℂ (S2 N)) y = χ T • y := by
  constructor
  · intro hy T
    rw [LinearMap.mem_range] at hy
    obtain ⟨z, rfl⟩ := hy
    have hTe : (T : Module.End ℂ (S2 N)) * (eC : Module.End ℂ (S2 N)) =
        χ T • (eC : Module.End ℂ (S2 N)) := by
      have h := heCproj T
      exact congrArg (fun a : goodS2Alg M N hMN => (a : Module.End ℂ (S2 N))) h
    have hcomm : Commute (T : Module.End ℂ (S2 N)) (eC : Module.End ℂ (S2 N)) :=
      goodS2Alg_commute M N hMN T.2 eC.2
    have hmul := diagDualEnd_mul_comm N hcomm
    calc
      diagDualEnd N (T : Module.End ℂ (S2 N))
          (diagDualEnd N (eC : Module.End ℂ (S2 N)) z)
          = (diagDualEnd N (T : Module.End ℂ (S2 N)) *
              diagDualEnd N (eC : Module.End ℂ (S2 N))) z := rfl
      _ = diagDualEnd N ((T : Module.End ℂ (S2 N)) *
            (eC : Module.End ℂ (S2 N))) z := by rw [hmul]
      _ = diagDualEnd N (χ T • (eC : Module.End ℂ (S2 N))) z := by rw [hTe]
      _ = (χ T • diagDualEnd N (eC : Module.End ℂ (S2 N))) z := by
            rw [diagDualEnd_smul]
      _ = χ T • diagDualEnd N (eC : Module.End ℂ (S2 N)) z := rfl
  · intro h
    rw [LinearMap.mem_range]
    refine ⟨y, ?_⟩
    have hC := h eC
    simpa [hχeC] using hC

private theorem diagDualEnd_eigen_of_mem_goodS2Ops
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ)
    (hm_eq : pullCharacter M N hMN χ = m)
    {z : ℂ ⊗[ℚ] QPeriodLatticeOfBot N}
    (hzA : ∀ a : goodHeckeSubalgebra M N hMN,
      LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N)) z = m a • z)
    {T : Module.End ℂ (S2 N)} (hT : T ∈ goodS2Ops M N hMN) :
    diagDualEnd N T (G N z) =
      χ (⟨T, Algebra.subset_adjoin (s := goodS2Ops M N hMN) hT⟩ :
        goodS2Alg M N hMN) • G N z := by
  classical
  rcases hT with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩
  · have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
    have hmem2 : CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN ∈ goodS2Ops M N hMN :=
      Or.inl ⟨ℓ, hℓ, hℓM, rfl⟩
    change diagDualEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN) (G N z) =
      χ (⟨CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) hmem2⟩ :
        goodS2Alg M N hMN) • G N z
    have hG := G_s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) z
    have hbase := hzA (heckeGenA M N hMN hℓ hℓM)
    have hEqEnd : CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN =
        (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) : Module.End ℂ (S2 N)) :=
      (s2ImageA_heckeGen M N hMN hℓ hℓM).symm
    have hEqSub2 : (⟨CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) hmem2⟩ :
        goodS2Alg M N hMN) = s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) := by
      apply Subtype.ext
      exact (s2ImageA_heckeGen M N hMN hℓ hℓM).symm
    have hdiag : diagDualEnd N
        (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) : Module.End ℂ (S2 N))
        (G N z) = χ (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM)) • G N z := by
      rw [← hG, hbase, map_smul (G N)]
      have hmA : m (heckeGenA M N hMN hℓ hℓM) =
          χ (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM)) := by
        rw [← hm_eq]; rfl
      rw [hmA]
    have h1 : diagDualEnd N (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN) (G N z) =
        diagDualEnd N (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) :
          Module.End ℂ (S2 N)) (G N z) :=
      congrArg (fun f => diagDualEnd N f (G N z)) hEqEnd
    have h2 : χ (⟨CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓN,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) hmem2⟩ :
        goodS2Alg M N hMN) • G N z =
        χ (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM)) • G N z :=
      congrArg (fun a => χ a • G N z) hEqSub2
    rw [h1, h2]
    exact hdiag
  · have hmem2 : CuspForm.diamondLinH (H := ⊥) 2 d ∈ goodS2Ops M N hMN :=
      Or.inr ⟨d, rfl⟩
    change diagDualEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) (G N z) =
      χ (⟨CuspForm.diamondLinH (H := ⊥) 2 d,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) hmem2⟩ :
        goodS2Alg M N hMN) • G N z
    have hG := G_s2ImageA M N hMN (diamondGenA M N hMN d) z
    have hbase := hzA (diamondGenA M N hMN d)
    have hEqEnd : CuspForm.diamondLinH (H := ⊥) 2 d =
        (s2ImageA M N hMN (diamondGenA M N hMN d) : Module.End ℂ (S2 N)) :=
      (s2ImageA_diamondGen M N hMN d).symm
    have hEqSub2 : (⟨CuspForm.diamondLinH (H := ⊥) 2 d,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) hmem2⟩ :
        goodS2Alg M N hMN) = s2ImageA M N hMN (diamondGenA M N hMN d) := by
      apply Subtype.ext
      exact (s2ImageA_diamondGen M N hMN d).symm
    have hdiag : diagDualEnd N
        (s2ImageA M N hMN (diamondGenA M N hMN d) : Module.End ℂ (S2 N))
        (G N z) = χ (s2ImageA M N hMN (diamondGenA M N hMN d)) • G N z := by
      rw [← hG, hbase, map_smul (G N)]
      have hmA : m (diamondGenA M N hMN d) =
          χ (s2ImageA M N hMN (diamondGenA M N hMN d)) := by
        rw [← hm_eq]; rfl
      rw [hmA]
    have h1 : diagDualEnd N (CuspForm.diamondLinH (H := ⊥) 2 d) (G N z) =
        diagDualEnd N (s2ImageA M N hMN (diamondGenA M N hMN d) :
          Module.End ℂ (S2 N)) (G N z) :=
      congrArg (fun f => diagDualEnd N f (G N z)) hEqEnd
    have h2 : χ (⟨CuspForm.diamondLinH (H := ⊥) 2 d,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) hmem2⟩ :
        goodS2Alg M N hMN) • G N z =
        χ (s2ImageA M N hMN (diamondGenA M N hMN d)) • G N z :=
      congrArg (fun a => χ a • G N z) hEqSub2
    rw [h1, h2]
    exact hdiag

private theorem diagDualEnd_eigen_of_values
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ)
    (hm_eq : pullCharacter M N hMN χ = m)
    {z : ℂ ⊗[ℚ] QPeriodLatticeOfBot N}
    (hzA : ∀ a : goodHeckeSubalgebra M N hMN,
      LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N)) z = m a • z)
    (T : goodS2Alg M N hMN) :
    diagDualEnd N (T : Module.End ℂ (S2 N)) (G N z) = χ T • G N z := by
  classical
  obtain ⟨t, ht⟩ := T
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
      exact diagDualEnd_eigen_of_mem_goodS2Ops M N hMN χ m hm_eq hzA hx
  | algebraMap r =>
      have hmem : algebraMap ℂ (Module.End ℂ (S2 N)) r ∈ goodS2Alg M N hMN :=
        Subalgebra.algebraMap_mem (goodS2Alg M N hMN) r
      have hsub : (⟨algebraMap ℂ (Module.End ℂ (S2 N)) r, hmem⟩ :
          goodS2Alg M N hMN) = algebraMap ℂ (goodS2Alg M N hMN) r := by
        apply Subtype.ext; rfl
      change diagDualEnd N (algebraMap ℂ (Module.End ℂ (S2 N)) r) (G N z) =
        χ ⟨algebraMap ℂ (Module.End ℂ (S2 N)) r, hmem⟩ • G N z
      rw [hsub, diagDualEnd_algebraMap]
      have hy : χ (algebraMap ℂ (goodS2Alg M N hMN) r) = r := χ.commutes r
      rw [hy, Algebra.algebraMap_eq_smul_one]
      simp
  | add x y hx hy ihx ihy =>
      have hχadd : χ (⟨x + y, add_mem hx hy⟩ : goodS2Alg M N hMN) =
          χ (⟨x, hx⟩ : goodS2Alg M N hMN) + χ (⟨y, hy⟩ : goodS2Alg M N hMN) := by
        have hsub : (⟨x + y, add_mem hx hy⟩ : goodS2Alg M N hMN) =
            (⟨x, hx⟩ : goodS2Alg M N hMN) + ⟨y, hy⟩ := Subtype.ext rfl
        rw [hsub]
        exact χ.map_add _ _
      have hDadd : diagDualEnd N (x + y) =
          diagDualEnd N x + diagDualEnd N y := diagDualEnd_add N x y
      calc
        diagDualEnd N (x + y) (G N z)
            = (diagDualEnd N x + diagDualEnd N y) (G N z) :=
              congrArg (fun L => L (G N z)) hDadd
        _ = diagDualEnd N x (G N z) + diagDualEnd N y (G N z) := rfl
        _ = χ (⟨x, hx⟩ : goodS2Alg M N hMN) • G N z +
              χ (⟨y, hy⟩ : goodS2Alg M N hMN) • G N z := by
              rw [ihx, ihy]
        _ = (χ (⟨x, hx⟩ : goodS2Alg M N hMN) +
              χ (⟨y, hy⟩ : goodS2Alg M N hMN)) • G N z := by rw [add_smul]
        _ = χ (⟨x + y, add_mem hx hy⟩ : goodS2Alg M N hMN) • G N z :=
              congrArg (fun c => c • G N z) hχadd.symm
  | mul x y hx hy ihx ihy =>
      have hχmul : χ (⟨x * y, mul_mem hx hy⟩ : goodS2Alg M N hMN) =
          χ (⟨x, hx⟩ : goodS2Alg M N hMN) * χ (⟨y, hy⟩ : goodS2Alg M N hMN) := by
        have hsub : (⟨x * y, mul_mem hx hy⟩ : goodS2Alg M N hMN) =
            (⟨x, hx⟩ : goodS2Alg M N hMN) * ⟨y, hy⟩ := Subtype.ext rfl
        rw [hsub]
        exact χ.map_mul _ _
      have hDmul : diagDualEnd N (x * y) =
          diagDualEnd N x * diagDualEnd N y := by
        have hcomm : Commute x y := goodS2Alg_commute M N hMN hx hy
        exact diagDualEnd_mul_comm N hcomm
      calc
        diagDualEnd N (x * y) (G N z)
            = (diagDualEnd N x * diagDualEnd N y) (G N z) :=
              congrArg (fun L => L (G N z)) hDmul
        _ = diagDualEnd N x (diagDualEnd N y (G N z)) := rfl
        _ = diagDualEnd N x (χ (⟨y, hy⟩ : goodS2Alg M N hMN) • G N z) := by
              rw [ihy]
        _ = (χ (⟨x, hx⟩ : goodS2Alg M N hMN) *
              χ (⟨y, hy⟩ : goodS2Alg M N hMN)) • G N z := by
              rw [map_smul, ihx, smul_smul, mul_comm]
        _ = χ (⟨x * y, mul_mem hx hy⟩ : goodS2Alg M N hMN) • G N z :=
              congrArg (fun c => c • G N z) hχmul.symm

private theorem mem_eigenspaceOf_of_mem_range_eB
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ)
    (hm_eq : pullCharacter M N hMN χ = m)
    {eC : goodS2Alg M N hMN}
    (hχeC : χ eC = 1)
    (heCproj : ∀ a : goodS2Alg M N hMN, a * eC = χ a • eC)
    {z : ℂ ⊗[ℚ] QPeriodLatticeOfBot N}
    (hy : G N z ∈ LinearMap.range (diagDualEnd N (eC : Module.End ℂ (S2 N)))) :
    z ∈ eigenspaceOf (QPeriodLatticeOfBot N) (goodHeckeSubalgebra M N hMN) ℂ m := by
  classical
  have hyT := (mem_range_eB_iff M N hMN χ hχeC heCproj (G N z)).mp hy
  apply (mem_eigenspaceOf_iff (goodHeckeSubalgebra M N hMN) (L := ℂ) m z).mpr
  intro a
  apply (G N).injective
  rw [G_s2ImageA M N hMN a z, hyT (s2ImageA M N hMN a), map_smul (G N)]
  have hχa : χ (s2ImageA M N hMN a) = m a :=
    congrArg (fun f : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ =>
      (f : goodHeckeSubalgebra M N hMN → ℂ) a) hm_eq
  exact congrArg (fun c : ℂ => c • G N z) hχa

theorem finrank_eigenspacePeriod_eq_two_of_S2
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (hχ : Module.finrank ℂ ↥(⨅ T : goodS2Alg M N hMN,
        Module.End.eigenspace (T : Module.End ℂ (S2 N)) (χ T)) = 1)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ)
    (hmT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m (heckeGenA M N hMN hℓ hℓM) = χ (heckeGenS2 M N hMN hℓ hℓM))
    (hmD : ∀ d : (ZMod N)ˣ,
      m (diamondGenA M N hMN d) = χ (diamondGenS2 M N hMN d)) :
    Module.finrank ℂ ↥(eigenspacePeriod M N hMN ℂ m) = 2 := by
  classical
  have : FiniteDimensional ℂ (S2 N) := S2_finiteDimensional N
  have : IsReduced (goodS2Alg M N hMN) := goodS2Alg_isReduced M N hMN
  have : IsArtinianRing (goodS2Alg M N hMN) := goodS2Alg_isArtinian M N hMN
  obtain ⟨eC, heCidem, hχeC, heCproj⟩ := exists_eigenProjector χ
  have hm_eq : pullCharacter M N hMN χ = m :=
    pullCharacter_eq_m_of_agree M N hMN χ m hmT hmD
  -- eigenspace of χ on S2 is the range of eC
  have heCrange : LinearMap.range (eC : Module.End ℂ (S2 N)) =
      ⨅ T : goodS2Alg M N hMN,
        Module.End.eigenspace (T : Module.End ℂ (S2 N)) (χ T) := by
    apply Submodule.ext
    intro v
    constructor
    · intro hv
      rw [LinearMap.mem_range] at hv
      obtain ⟨w, rfl⟩ := hv
      rw [Submodule.mem_iInf]
      intro T
      rw [Module.End.mem_eigenspace_iff]
      have hTe : (T : Module.End ℂ (S2 N)) * (eC : Module.End ℂ (S2 N)) =
          χ T • (eC : Module.End ℂ (S2 N)) :=
        congrArg (fun a : goodS2Alg M N hMN => (a : Module.End ℂ (S2 N)))
          (heCproj T)
      calc
        (T : Module.End ℂ (S2 N)) ((eC : Module.End ℂ (S2 N)) w)
            = ((T : Module.End ℂ (S2 N)) * (eC : Module.End ℂ (S2 N))) w := rfl
        _ = (χ T • (eC : Module.End ℂ (S2 N))) w := by rw [hTe]
        _ = χ T • (eC : Module.End ℂ (S2 N)) w := rfl
    · intro hv
      rw [LinearMap.mem_range]
      refine ⟨v, ?_⟩
      have hv' := hv
      rw [Submodule.mem_iInf] at hv'
      have hmem := hv' eC
      rw [Module.End.mem_eigenspace_iff] at hmem
      simpa [hχeC] using hmem
  have hrankC : Module.finrank ℂ ↥(LinearMap.range (eC : Module.End ℂ (S2 N))) = 1 := by
    rw [heCrange]
    exact hχ
  -- the G-transferred action on Dual has the same eigenspace
  let eB : Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)) :=
    diagDualEnd N (eC : Module.End ℂ (S2 N))
  have hmap : (eigenspaceOf (QPeriodLatticeOfBot N) (goodHeckeSubalgebra M N hMN) ℂ m).map
      (G N).toLinearMap = LinearMap.range eB := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      apply (mem_range_eB_iff M N hMN χ hχeC heCproj (G N z)).mpr
      intro T
      exact diagDualEnd_eigen_of_values M N hMN χ m hm_eq
        (fun a => (mem_eigenspaceOf_iff (goodHeckeSubalgebra M N hMN) (L := ℂ) m z).mp hz a)
        T
    · intro hy
      obtain ⟨z, rfl⟩ := (G N).surjective y
      refine ⟨z, ?_, rfl⟩
      exact mem_eigenspaceOf_of_mem_range_eB M N hMN χ m hm_eq hχeC heCproj hy
  have hrankEig : Module.finrank ℂ ↥(eigenspaceOf (QPeriodLatticeOfBot N)
      (goodHeckeSubalgebra M N hMN) ℂ m) =
      Module.finrank ℂ ↥(LinearMap.range eB) := by
    rw [← hmap]
    exact ((G N).submoduleMap _).finrank_eq
  rw [finrank_eigenspacePeriod_eq_eigenspaceOf M N hMN m]
  have hrankB : Module.finrank ℂ ↥(LinearMap.range eB) = 2 := by
    have h := finrank_range_diagDualEnd_eq_two_mul N (eC : Module.End ℂ (S2 N))
    rw [h, hrankC]
  rw [hrankEig, hrankB]

end ModularCurve.Hecke

/-
The good rational Hecke character attached to a `ℚ_[p]`-valued character of the
rational Hecke algebra on `J₁(M)`.

Given `O`, `K`, `i₀ : ℤ_[p] →+* O`, and a ring homomorphism
`Λ : rationalHeckeAlgebraOne p (JOne M) →+* K` compatible with constants on
`ℤ_[p]`, this module pulls `Λ` back along the `p`-adic period-lattice
dictionary `ModularCurve.PeriodDictionary.periodTateEquiv`
(`ModularCurve/X1/JOnePeriodDictionary.lean`) to a `ℚ`-algebra character of
`goodHeckeSubalgebra M M dvd_rfl`.

The two main declarations are `goodCharOfΛ` and its values on the good Hecke and
diamond generators:
`goodCharOfΛ_heckeGenA` and `goodCharOfΛ_diamondGenA`.

This is a new construction module over the ported period-lattice dictionary;
no single pin row carries these exact statements.
-/
module

public import FLTForHuman.ModularCurve.X1.JOnePeriodDictionary
public import FLTForHuman.Hecke.WeightTwoEigenpacketDimension
public import FLTForHuman.Hecke.WeightTwoPeriodComplexification
public import FLTForHuman.ModularCurve.X1.HeckeModule
public import FLTForHuman.ModularCurve.HeckeDiamondCommute

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace ModularCurve
namespace Hecke

attribute [local instance] ModularCurve.heckeModuleOneBar

/-- The rational Hecke algebra is commutative, being the image of the commutative
polynomial Hecke algebra `HeckeAlgOne`. -/
instance isMulCommutative_rationalHeckeAlgebraOne (p : ℕ) [Fact p.Prime] (J : Type)
    [AddCommGroup J] [Module HeckeAlgOne J] :
    IsMulCommutative (rationalHeckeAlgebraOne p J) :=
  Algebra.isMulCommutative_adjoin ℚ_[p] (by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    show rationalHeckeRepOne p J s * rationalHeckeRepOne p J t =
      rationalHeckeRepOne p J t * rationalHeckeRepOne p J s
    calc rationalHeckeRepOne p J s * rationalHeckeRepOne p J t
        = rationalHeckeRepOne p J (s * t) := (map_mul _ _ _).symm
      _ = rationalHeckeRepOne p J (t * s) := by rw [mul_comm]
      _ = rationalHeckeRepOne p J t * rationalHeckeRepOne p J s := map_mul _ _ _)

open scoped IsMulCommutative in
instance commRing_rationalHeckeAlgebraOne (p : ℕ) [Fact p.Prime] (J : Type)
    [AddCommGroup J] [Module HeckeAlgOne J] :
    CommRing (rationalHeckeAlgebraOne p J) := inferInstance

/-- The `ℚ`-algebra homomorphism from all rational period-lattice endomorphisms to
the rational Tate-module endomorphisms, obtained by base change to `ℚ_[p]` and
conjugation by the period-lattice dictionary `periodTateEquiv`. -/
noncomputable def goodPsiAlg (M p : ℕ) [NeZero M] [Fact p.Prime] :
    Module.End ℚ (QPeriodLatticeOfBot M) →ₐ[ℚ]
      Module.End ℚ_[p] (RationalTateModule p (JOne M)) :=
  ((PeriodDictionary.periodTateEquiv M p).symm.conjAlgEquiv ℚ).toAlgHom.comp
    (Module.End.baseChangeHom ℚ ℚ_[p] (QPeriodLatticeOfBot M))

theorem goodPsiAlg_heckeTLambda (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    goodPsiAlg M p (LinearMap.baseChange ℚ (heckeTLambda M hℓ hℓM)) =
      rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) := by
  apply LinearMap.ext
  intro x
  apply (PeriodDictionary.periodTateEquiv M p).injective
  change (PeriodDictionary.periodTateEquiv M p)
      ((PeriodDictionary.periodTateEquiv M p).symm
        ((LinearMap.baseChange ℚ_[p] (LinearMap.baseChange ℚ
          (heckeTLambda M hℓ hℓM))) (PeriodDictionary.periodTateEquiv M p x))) =
    (PeriodDictionary.periodTateEquiv M p)
      (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x)
  rw [LinearEquiv.apply_symm_apply]
  exact (PeriodDictionary.periodTateEquiv_rationalHeckeOne M p hcomm hℓ hℓM x).symm

theorem goodPsiAlg_diamondLambda (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M) (u : (ZMod M)ˣ) :
    goodPsiAlg M p (LinearMap.baseChange ℚ (diamondLambda M u)) =
      rationalHeckeRepOne p (JOne M) (diamondGen ((u : ZMod M).val)) := by
  apply LinearMap.ext
  intro x
  apply (PeriodDictionary.periodTateEquiv M p).injective
  change (PeriodDictionary.periodTateEquiv M p)
      ((PeriodDictionary.periodTateEquiv M p).symm
        ((LinearMap.baseChange ℚ_[p] (LinearMap.baseChange ℚ
          (diamondLambda M u))) (PeriodDictionary.periodTateEquiv M p x))) =
    (PeriodDictionary.periodTateEquiv M p)
      (rationalHeckeRepOne p (JOne M) (diamondGen ((u : ZMod M).val)) x)
  rw [LinearEquiv.apply_symm_apply]
  have hval := ModularCurve.zmod_unitOfCoprime_val (M := M) u
  have hd := ZMod.val_coe_unit_coprime u
  have h := PeriodDictionary.periodTateEquiv_diamondGen M p hcomm
    ((u : ZMod M).val) hd x
  rw [hval] at h
  exact h.symm

/-- The good rational endomorphism algebra maps into the rational Hecke algebra. -/
theorem goodPsiAlg_mem_rationalHeckeAlgebraOne (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {a : Module.End ℚ (QPeriodLatticeOfBot M)}
    (ha : a ∈ goodHeckeSubalgebra M M dvd_rfl) :
    goodPsiAlg M p a ∈ rationalHeckeAlgebraOne p (JOne M) := by
  classical
  refine Algebra.adjoin_induction
    (p := fun x _ => goodPsiAlg M p x ∈ rationalHeckeAlgebraOne p (JOne M))
    ?_ ?_ ?_ ?_ ha
  · intro x hx
    rcases hx with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨u, rfl⟩
    · change goodPsiAlg M p
        (LinearMap.baseChange ℚ (ModularCurve.Hecke.heckeTLambda M hℓ hℓM)) ∈
          rationalHeckeAlgebraOne p (JOne M)
      rw [goodPsiAlg_heckeTLambda M p hcomm hℓ hℓM]
      exact rationalHeckeRepOne_mem_rationalHeckeAlgebraOne p (JOne M) _
    · change goodPsiAlg M p
        (LinearMap.baseChange ℚ (ModularCurve.Hecke.diamondLambda M u)) ∈
          rationalHeckeAlgebraOne p (JOne M)
      rw [goodPsiAlg_diamondLambda M p hcomm u]
      exact rationalHeckeRepOne_mem_rationalHeckeAlgebraOne p (JOne M) _
  · intro r
    rw [(goodPsiAlg M p).commutes r]
    exact (rationalHeckeAlgebraOne p (JOne M)).algebraMap_mem r
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

/-- The ring homomorphism `goodHeckeSubalgebra M M dvd_rfl →+* rationalHeckeAlgebraOne`
induced by the period-lattice dictionary. -/
noncomputable def goodPsiOnSub (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M) :
    goodHeckeSubalgebra M M dvd_rfl →+* rationalHeckeAlgebraOne p (JOne M) :=
  RingHom.codRestrict
    ((goodPsiAlg M p).toRingHom.comp
      (Subalgebra.val (goodHeckeSubalgebra M M dvd_rfl)))
    (rationalHeckeAlgebraOne p (JOne M))
    (fun a => goodPsiAlg_mem_rationalHeckeAlgebraOne M p hcomm a.2)

theorem coe_goodPsiOnSub (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (a : goodHeckeSubalgebra M M dvd_rfl) :
    ((goodPsiOnSub M p hcomm a : rationalHeckeAlgebraOne p (JOne M)) :
        Module.End ℚ_[p] (RationalTateModule p (JOne M))) =
      goodPsiAlg M p (a : Module.End ℚ (QPeriodLatticeOfBot M)) :=
  rfl

theorem goodPsiOnSub_heckeGenA (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    goodPsiOnSub M p hcomm (heckeGenA M M dvd_rfl hℓ hℓM) =
      rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩ := by
  apply Subtype.ext
  rw [coe_goodPsiOnSub]
  have hcoeeq : ((heckeGenA M M dvd_rfl hℓ hℓM :
      goodHeckeSubalgebra M M dvd_rfl) : Module.End ℚ (QPeriodLatticeOfBot M)) =
      LinearMap.baseChange ℚ (heckeTLambda M hℓ hℓM) := rfl
  rw [hcoeeq, goodPsiAlg_heckeTLambda M p hcomm hℓ hℓM]
  rfl

theorem goodPsiOnSub_diamondGenA (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M) (u : (ZMod M)ˣ) :
    goodPsiOnSub M p hcomm (diamondGenA M M dvd_rfl u) =
      rationalDiamondOne p (JOne M) ((u : ZMod M).val) := by
  apply Subtype.ext
  rw [coe_goodPsiOnSub]
  have hcoeeq : ((diamondGenA M M dvd_rfl u :
      goodHeckeSubalgebra M M dvd_rfl) : Module.End ℚ (QPeriodLatticeOfBot M)) =
      LinearMap.baseChange ℚ (diamondLambda M u) := rfl
  rw [hcoeeq, goodPsiAlg_diamondLambda M p hcomm u]
  rfl

theorem injective_const_map_of_compatible (p : ℕ) [Fact p.Prime] {O K R : Type}
    [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [CommRing R] [Algebra ℚ_[p] R]
    (i₀ : ℤ_[p] →+* O) (Λ : R →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] R (c : ℚ_[p])) = algebraMap O K (i₀ c)) :
    Function.Injective ((algebraMap O K).comp i₀) := by
  classical
  let g : ℤ_[p] →+* K := (algebraMap O K).comp i₀
  have hker : ∀ x : ℤ_[p], g x = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    have hxq : (x : ℚ_[p]) ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective ℤ_[p] ℚ_[p] (by simpa using h))
    have hinv : (algebraMap ℚ_[p] R (x : ℚ_[p])) *
        (algebraMap ℚ_[p] R ((x : ℚ_[p])⁻¹)) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hxq, map_one]
    have hprod := congrArg Λ hinv
    rw [map_mul, map_one] at hprod
    have hval : Λ (algebraMap ℚ_[p] R (x : ℚ_[p])) = g x := by
      simpa [g] using hΛ x
    rw [hval, hx, zero_mul] at hprod
    exact absurd hprod.symm one_ne_zero
  intro x y hxy
  exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))

theorem fraction_lift_agrees {O K R : Type}
    [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    (p : ℕ) [Fact p.Prime] [CommRing R] [Algebra ℚ_[p] R]
    (i₀ : ℤ_[p] →+* O) (Λ : R →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] R (c : ℚ_[p])) = algebraMap O K (i₀ c))
    {hRK : ℚ_[p] →+* K}
    (hRK_eq : hRK = IsFractionRing.lift
      (g := (algebraMap O K).comp i₀)
      (injective_const_map_of_compatible p i₀ Λ hΛ)) :
    ∀ c : ℚ_[p], Λ (algebraMap ℚ_[p] R c) = hRK c := by
  subst hRK_eq
  let f : ℚ_[p] →+* K := Λ.comp (algebraMap ℚ_[p] R)
  have hf : f = IsFractionRing.lift (injective_const_map_of_compatible p i₀ Λ hΛ) := by
    refine IsFractionRing.ringHom_ext (A := ℤ_[p]) (K := ℚ_[p]) (L := K) fun x => ?_
    have hL : IsFractionRing.lift (injective_const_map_of_compatible p i₀ Λ hΛ)
        (x : ℚ_[p]) = algebraMap O K (i₀ x) :=
      IsFractionRing.lift_algebraMap (K := ℚ_[p]) (L := K)
        (injective_const_map_of_compatible p i₀ Λ hΛ) x
    change Λ (algebraMap ℚ_[p] R (x : ℚ_[p])) =
      IsFractionRing.lift (injective_const_map_of_compatible p i₀ Λ hΛ) (x : ℚ_[p])
    rw [hΛ x, hL]
  intro c
  exact RingHom.congr_fun hf c

/-- `K` has characteristic zero as soon as there is a constant-compatible character `Λ`
of the rational Hecke algebra. -/
theorem charZero_of_Λ (M p : ℕ) [NeZero M] [Fact p.Prime]
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c)) :
    CharZero K := by
  let hg := injective_const_map_of_compatible p (R := rationalHeckeAlgebraOne p (JOne M))
    i₀ Λ hΛ
  let hRK : ℚ_[p] →+* K := IsFractionRing.lift hg
  exact charZero_of_injective_ringHom (f := hRK) (RingHom.injective hRK)

/-- The good rational Hecke character on `goodHeckeSubalgebra M M dvd_rfl` obtained by
pulling back `Λ` along `goodPsiOnSub`. -/
noncomputable def goodCharRing (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K) :
    goodHeckeSubalgebra M M dvd_rfl →+* K :=
  Λ.comp (goodPsiOnSub M p hcomm)

noncomputable def goodCharOfΛ (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [CharZero K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c)) :
    goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] K := by
  classical
  let hg := injective_const_map_of_compatible p (R := rationalHeckeAlgebraOne p (JOne M))
    i₀ Λ hΛ
  let hRK : ℚ_[p] →+* K := IsFractionRing.lift hg
  have hRK_agrees := fraction_lift_agrees (p := p) (R := rationalHeckeAlgebraOne p (JOne M))
    i₀ Λ hΛ (hRK_eq := rfl)
  let mRing : goodHeckeSubalgebra M M dvd_rfl →+* K := goodCharRing M p hcomm (O := O) (K := K) Λ
  have hmrat : ∀ r : ℚ,
      mRing (algebraMap ℚ (goodHeckeSubalgebra M M dvd_rfl) r) =
        (algebraMap ℚ K) r := by
    intro r
    have hsub : goodPsiOnSub M p hcomm
        (algebraMap ℚ (goodHeckeSubalgebra M M dvd_rfl) r) =
        algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M))
          (algebraMap ℚ ℚ_[p] r) := by
      apply Subtype.ext
      change goodPsiAlg M p (algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot M)) r) =
        algebraMap ℚ_[p] (Module.End ℚ_[p] (RationalTateModule p (JOne M)))
          (algebraMap ℚ ℚ_[p] r)
      rw [(goodPsiAlg M p).commutes r,
        IsScalarTower.algebraMap_apply ℚ ℚ_[p]
          (Module.End ℚ_[p] (RationalTateModule p (JOne M))) r]
    change Λ (goodPsiOnSub M p hcomm
      (algebraMap ℚ (goodHeckeSubalgebra M M dvd_rfl) r)) = (algebraMap ℚ K) r
    calc
      Λ (goodPsiOnSub M p hcomm
          (algebraMap ℚ (goodHeckeSubalgebra M M dvd_rfl) r))
          = Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M))
              (algebraMap ℚ ℚ_[p] r)) := congrArg Λ hsub
      _ = hRK (algebraMap ℚ ℚ_[p] r) := hRK_agrees _
      _ = (algebraMap ℚ K) r := map_ratCast hRK r
  exact
    { toFun := mRing
      map_one' := map_one mRing
      map_zero' := map_zero mRing
      map_add' := map_add mRing
      map_mul' := map_mul mRing
      commutes' := hmrat }

@[simp] theorem goodCharOfΛ_apply (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [CharZero K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c))
    (a : goodHeckeSubalgebra M M dvd_rfl) :
    goodCharOfΛ M p hcomm i₀ Λ hΛ a =
      Λ (goodPsiOnSub M p hcomm a) := by
  simp [goodCharOfΛ, goodCharRing]

theorem goodCharOfΛ_heckeGenA (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [CharZero K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    goodCharOfΛ M p hcomm i₀ Λ hΛ (heckeGenA M M dvd_rfl hℓ hℓM) =
      Λ (rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩) := by
  exact (goodCharOfΛ_apply M p hcomm i₀ Λ hΛ
    (heckeGenA M M dvd_rfl hℓ hℓM)).trans
    (congrArg Λ (goodPsiOnSub_heckeGenA M p hcomm hℓ hℓM))

theorem goodCharOfΛ_diamondGenA (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [CharZero K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c))
    (u : (ZMod M)ˣ) :
    goodCharOfΛ M p hcomm i₀ Λ hΛ (diamondGenA M M dvd_rfl u) =
      Λ (rationalDiamondOne p (JOne M) ((u : ZMod M).val)) := by
  exact (goodCharOfΛ_apply M p hcomm i₀ Λ hΛ
    (diamondGenA M M dvd_rfl u)).trans
    (congrArg Λ (goodPsiOnSub_diamondGenA M p hcomm u))

end Hecke
end ModularCurve

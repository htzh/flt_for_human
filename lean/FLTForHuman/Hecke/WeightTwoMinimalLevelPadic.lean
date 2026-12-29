/-
`p`-adic minimal-level extraction for the alternate WP2/WP3 route.

Starting from a constant-compatible `K`-valued character `Λ` of the rational Hecke
algebra on `J₁(M)`, this module:

* extracts the fraction-field `ℚ_[p]`-algebra structure on `K` from the
  compatibility of `Λ` with constants (`exists_padicAlgebra_of_compatible`);
* obtains the minimal-level primitive form `(M₀, ε, g)` and a `K`-valued
  minimal-level good character `m₀` with two-dimensional period-lattice
  eigenspace matching `Λ` on the good Hecke and diamond generators
  (`exists_minimalLevel_KCharacter_of_Λ`);
* records the period-lattice periodicity lemma for the rational diamond
  generators.

This is part of the alternate WP2/WP3 route; no single pin row carries these
statements.
-/
module

public import FLTForHuman.Hecke.WeightTwoMinimalLevelExtraction
public import FLTForHuman.Hecke.WeightTwoGoodCharacter
public import FLTForHuman.ModularCurve.X1.JOnePeriodDictionary
public import FLTForHuman.ModularCurve.X1.RationalHeckeFaithfulness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Classical

namespace ModularCurve.Hecke

attribute [local instance] ModularCurve.heckeModuleOneBar

/-- Compatibility of a constant-compatible character gives the fraction-field
`ℚ_[p]`-algebra structure on `K`. -/
theorem exists_padicAlgebra_of_compatible
    (M p : ℕ) [NeZero M] [Fact p.Prime]
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c)) :
    ∃ hRK : ℚ_[p] →+* K,
      Function.Injective hRK ∧
      (∀ c : ℤ_[p], hRK (c : ℚ_[p]) = algebraMap O K (i₀ c)) ∧
      (∀ c : ℚ_[p],
        hRK c =
          Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) c)) := by
  classical
  let g : ℤ_[p] →+* K := (algebraMap O K).comp i₀
  have hker : ∀ x : ℤ_[p], g x = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    let A := ↥(rationalHeckeAlgebraOne p (JOne M))
    have hxq : (x : ℚ_[p]) ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective ℤ_[p] ℚ_[p] (by simpa using h))
    have hinv : algebraMap ℚ_[p] A (x : ℚ_[p]) *
        algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹) = 1 :=
      (map_mul (algebraMap ℚ_[p] A) _ _).symm.trans
        ((congrArg (algebraMap ℚ_[p] A) (mul_inv_cancel₀ hxq)).trans (map_one _))
    have hprod : Λ (algebraMap ℚ_[p] A (x : ℚ_[p])) *
        Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹)) = 1 :=
      (map_mul Λ _ _).symm.trans
        ((congrArg Λ hinv).trans (map_one Λ))
    have hval : Λ (algebraMap ℚ_[p] A (x : ℚ_[p])) = g x := hΛ x
    have hprod0 : g x * Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹)) = 1 := by
      calc
        g x * Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹)) =
            Λ (algebraMap ℚ_[p] A (x : ℚ_[p])) *
              Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹)) :=
          congrArg (fun z => z * Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹))) hval.symm
        _ = 1 := hprod
    have hzero : g x * Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹)) = 0 :=
      (congrArg (fun z => z * Λ (algebraMap ℚ_[p] A ((x : ℚ_[p])⁻¹))) hx).trans
        (zero_mul _)
    exact one_ne_zero (hprod0.symm.trans hzero)
  have hginj : Function.Injective g := by
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  let hRK : ℚ_[p] →+* K := IsFractionRing.lift hginj
  refine ⟨hRK, RingHom.injective hRK, ?_, ?_⟩
  · intro c
    exact IsFractionRing.lift_algebraMap (K := ℚ_[p]) (L := K) hginj c
  · intro c
    let f : ℚ_[p] →+* K := Λ.comp
      (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)))
    have hf : f = hRK := by
      refine IsFractionRing.ringHom_ext (A := ℤ_[p]) (K := ℚ_[p]) (L := K) fun x => ?_
      have hL : hRK (x : ℚ_[p]) = algebraMap O K (i₀ x) :=
        IsFractionRing.lift_algebraMap (K := ℚ_[p]) (L := K) hginj x
      change Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (x : ℚ_[p])) =
        hRK (x : ℚ_[p])
      rw [hΛ x, hL]
    exact (RingHom.congr_fun hf c).symm

/-- The rational diamond generator depends only on the residue class modulo `M`. -/
theorem rationalDiamondOne_congr (M p : ℕ) [NeZero M] [Fact p.Prime]
    {d d' : ℕ} (h : (d : ZMod M) = (d' : ZMod M)) :
    rationalDiamondOne p (JOne M) d = rationalDiamondOne p (JOne M) d' := by
  apply Subtype.ext
  rw [coe_rationalDiamondOne, coe_rationalDiamondOne, rationalHeckeRepOne_apply,
    rationalHeckeRepOne_apply, tateHeckeRepOne_apply, tateHeckeRepOne_apply]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  change ((diamondGen d : HeckeAlgOne) • (x : ℕ → JOne M) n) =
    ((diamondGen d' : HeckeAlgOne) • (x : ℕ → JOne M) n)
  rw [ModularCurve.heckeModuleOneBar_diamondGen_smul (ModularCurve.heckeDiamondCommuteBar M) d,
    ModularCurve.heckeModuleOneBar_diamondGen_smul (ModularCurve.heckeDiamondCommuteBar M) d']
  exact congrArg (fun f : Module.End ℤ (JOne M) => f ((x : ℕ → JOne M) n))
    (ModularCurve.RationalHeckeInst.diamondOneBar_congr M h)

/-- Minimal-level `K`-valued extraction from a constant-compatible character `Λ`
of the rational Hecke algebra: there is a minimal level `M₀ ∣ M`, a primitive
newform at `M₀`, and a `K`-valued minimal-level good character whose
period-lattice eigenspace has `K`-dimension two and whose good Hecke and diamond
values agree with `Λ`. -/
theorem exists_minimalLevel_KCharacter_of_Λ
    (M p : ℕ) [NeZero M] [Fact p.Prime]
    {O K : Type} [CommRing O] [IsDomain O] [Field K] [CharZero K] [Algebra O K]
    (i₀ : ℤ_[p] →+* O)
    (Λ : ↥(rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (hΛ : ∀ c : ℤ_[p],
      Λ (algebraMap ℚ_[p] ↥(rationalHeckeAlgebraOne p (JOne M)) (c : ℚ_[p])) =
        algebraMap O K (i₀ c)) :
    ∃ (M₀ : ℕ) (hM₀M : M₀ ∣ M) (hM₀inst : NeZero M₀)
      (ε : DirichletCharacter ℂ M₀)
      (g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      ∃ m₀ : @goodHeckeSubalgebra M M₀ _ hM₀inst hM₀M →ₐ[ℚ] K,
        Module.finrank K ↥(@eigenspacePeriod M M₀ _ hM₀inst hM₀M K _ _ m₀) = 2 ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
          m₀ (@heckeGenA M M₀ _ hM₀inst hM₀M ℓ hℓ hℓM) =
            Λ (rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩)) ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
          m₀ (@diamondGenA M M₀ _ hM₀inst hM₀M
                (CohCarrier.unitOfPrimeNotDvd hℓ (fun h => hℓM (dvd_trans h hM₀M)))) =
            Λ (rationalDiamondOne p (JOne M) ℓ)) := by
  classical
  let hcomm := ModularCurve.heckeDiamondCommuteBar M
  let m : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] K :=
    goodCharOfΛ M p hcomm i₀ Λ hΛ
  let hdata := exists_minimalLevel_KCharacter M m
  have hM₀M : Classical.choose hdata ∣ M :=
    Classical.choose (Classical.choose_spec hdata)
  let h2 := Classical.choose_spec (Classical.choose_spec hdata)
  have hM₀inst : NeZero (Classical.choose hdata) := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let ε : DirichletCharacter ℂ (Classical.choose hdata) := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let g : CuspForm (CongruenceSubgroup.Gamma1 (Classical.choose hdata)) 2 :=
    Classical.choose h4
  have h5 := Classical.choose_spec h4
  have hprim : CuspForm.IsPrimitiveForm ε g := h5.1
  have h6 := Classical.choose_spec h5.2
  refine ⟨Classical.choose hdata, Classical.choose (Classical.choose_spec hdata),
    Classical.choose h2, ε, g, ?_⟩
  refine ⟨hprim, Classical.choose h5.2, h6.1, ?_, ?_⟩
  · intro ℓ hℓ hℓM
    exact (h6.2.1 ℓ hℓ hℓM).trans
      (goodCharOfΛ_heckeGenA M p hcomm i₀ Λ hΛ hℓ hℓM)
  · intro ℓ hℓ hℓM
    let hℓM₀ : ¬ ℓ ∣ Classical.choose hdata := fun h => hℓM (dvd_trans h hM₀M)
    let uM : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
    have hres : ((uM : ZMod M).val : ZMod M) = (ℓ : ZMod M) := by
      calc
        ((uM : ZMod M).val : ZMod M) = (uM : ZMod M) := ZMod.natCast_zmod_val _
        _ = (ℓ : ZMod M) := by
              change ((ZMod.unitOfCoprime ℓ _ : (ZMod M)ˣ) : ZMod M) = (ℓ : ZMod M)
              exact ZMod.coe_unitOfCoprime ℓ _
    refine (h6.2.2 ℓ hℓ hℓM).trans ?_
    refine (goodCharOfΛ_diamondGenA M p hcomm i₀ Λ hΛ uM).trans ?_
    exact congrArg Λ (rationalDiamondOne_congr M p hres)

end ModularCurve.Hecke

end

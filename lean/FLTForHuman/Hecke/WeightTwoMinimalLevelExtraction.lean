/-
Field-valued minimal-level extraction for the good rational Hecke algebra.

Given a `K`-valued character `m` of the good rational Hecke algebra at level `M`
(`M₀ ∣ M` for a minimal level `M₀`), this module extracts a primitive newform of
some level `M₀ ∣ M` and a `K`-valued minimal-level character `m₀` whose
period-lattice eigenspace has `K`-dimension two.  On the good Hecke and diamond
generators the new character agrees with `m`.

This is part of the alternate WP2/WP3 route; no single pin row carries these
statements.
-/
module

public import FLTForHuman.Hecke.WeightTwoFieldCharacter
public import FLTForHuman.Modular.Algebra.GammaH
public import Mathlib.Data.ZMod.Units
public import FLTForHuman.Hecke.WeightTwoMinimalLevel
public import FLTForHuman.Hecke.WeightTwoNumberField

@[expose] public section

set_option autoImplicit false

noncomputable section

open Classical

namespace ModularCurve.Hecke

private theorem s2ImageA_heckeGen_eq (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) = heckeGenS2 M N hMN hℓ hℓM :=
  Subtype.ext (s2ImageAlg_heckeGen M N hMN hℓ hℓM)

private theorem s2ImageA_diamondGen_eq (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) :
    s2ImageA M N hMN (diamondGenA M N hMN d) = diamondGenS2 M N hMN d :=
  Subtype.ext (s2ImageAlg_diamondGen M N hMN d)

private theorem extendCharToGoodS2_heckeGen (M : ℕ) [NeZero M]
    (m : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] ℂ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    extendCharToGoodS2 M M dvd_rfl m (heckeGenS2 M M dvd_rfl hℓ hℓM) =
      m (heckeGenA M M dvd_rfl hℓ hℓM) := by
  have hpull := congrArg
    (fun f : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] ℂ =>
      f (heckeGenA M M dvd_rfl hℓ hℓM))
    (extendCharToGoodS2_pullCharacter M M dvd_rfl m)
  have hL : pullCharacter M M dvd_rfl (extendCharToGoodS2 M M dvd_rfl m)
      (heckeGenA M M dvd_rfl hℓ hℓM) =
      extendCharToGoodS2 M M dvd_rfl m (heckeGenS2 M M dvd_rfl hℓ hℓM) := by
    change extendCharToGoodS2 M M dvd_rfl m
        (s2ImageA M M dvd_rfl (heckeGenA M M dvd_rfl hℓ hℓM)) = _
    rw [s2ImageA_heckeGen_eq M M dvd_rfl hℓ hℓM]
  exact hL.symm.trans hpull

private theorem extendCharToGoodS2_diamondGen (M : ℕ) [NeZero M]
    (m : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] ℂ)
    (d : (ZMod M)ˣ) :
    extendCharToGoodS2 M M dvd_rfl m (diamondGenS2 M M dvd_rfl d) =
      m (diamondGenA M M dvd_rfl d) := by
  have hpull := congrArg
    (fun f : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] ℂ =>
      f (diamondGenA M M dvd_rfl d))
    (extendCharToGoodS2_pullCharacter M M dvd_rfl m)
  have hL : pullCharacter M M dvd_rfl (extendCharToGoodS2 M M dvd_rfl m)
      (diamondGenA M M dvd_rfl d) =
      extendCharToGoodS2 M M dvd_rfl m (diamondGenS2 M M dvd_rfl d) := by
    change extendCharToGoodS2 M M dvd_rfl m
        (s2ImageA M M dvd_rfl (diamondGenA M M dvd_rfl d)) = _
    rw [s2ImageA_diamondGen_eq M M dvd_rfl d]
  exact hL.symm.trans hpull

/-- Field-valued minimal-level extraction: a `K`-valued character of the good
rational Hecke algebra at level `M` yields a minimal level `M₀ ∣ M`, a primitive
newform at `M₀`, and a `K`-valued minimal-level good character with two-dimensional
period-lattice eigenspace and matching good Hecke/diamond values. -/
theorem exists_minimalLevel_KCharacter
    (M : ℕ) [NeZero M] {K : Type*} [Field K] [Algebra ℚ K]
    (m : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] K) :
    ∃ (M₀ : ℕ) (hM₀M : M₀ ∣ M) (hM₀inst : NeZero M₀)
      (ε : DirichletCharacter ℂ M₀)
      (g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      ∃ m₀ : @goodHeckeSubalgebra M M₀ _ hM₀inst hM₀M →ₐ[ℚ] K,
        Module.finrank K ↥(@eigenspacePeriod M M₀ _ hM₀inst hM₀M K _ _ m₀) = 2 ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
          m₀ (@heckeGenA M M₀ _ hM₀inst hM₀M ℓ hℓ hℓM) =
            m (heckeGenA M M dvd_rfl hℓ hℓM)) ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
          m₀ (@diamondGenA M M₀ _ hM₀inst hM₀M
                (CohCarrier.unitOfPrimeNotDvd hℓ (fun h => hℓM (dvd_trans h hM₀M)))) =
            m (diamondGenA M M dvd_rfl (CohCarrier.unitOfPrimeNotDvd hℓ hℓM))) := by
  classical
  let φ := Classical.choose (exists_algHom_rangeField_complex m)
  have hφinj : Function.Injective φ :=
    Classical.choose_spec (exists_algHom_rangeField_complex m)
  let : Algebra ℚ ↥(rangeField m) := (rangeField m).algebra'
  let mℂ : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] ℂ := φ.comp (rangeChar m)
  let hprimData := exists_primitiveForm_matching_rationalChar M mℂ
  let M₀ : ℕ := Classical.choose hprimData
  have hM₀M : M₀ ∣ M := Classical.choose (Classical.choose_spec hprimData)
  let h3 := Classical.choose_spec (Classical.choose_spec hprimData)
  let ε : DirichletCharacter ℂ M₀ := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2 := Classical.choose h4
  have h5 := Classical.choose_spec h4
  have hM₀ne : M₀ ≠ 0 := h5.1
  have hprim : CuspForm.IsPrimitiveForm ε g := h5.2.1
  have hq := h5.2.2.1
  have hd := h5.2.2.2
  let hM₀inst : NeZero M₀ := ⟨hM₀ne⟩
  let hχData := finrank_eigenspacePeriod_eq_two_of_primitiveForm M M₀ hM₀M hprim
  let χ₀ : goodS2Alg M M₀ hM₀M →ₐ[ℂ] ℂ := Classical.choose hχData
  have hχspec := Classical.choose_spec hχData
  have hχT := hχspec.1
  have hχD := hχspec.2.1
  have hχdim := hχspec.2.2
  let m₀ℂ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] ℂ :=
    pullCharacter M M₀ hM₀M χ₀
  have hdimℂ : Module.finrank ℂ ↥(eigenspacePeriod M M₀ hM₀M ℂ m₀ℂ) = 2 := hχdim
  -- Complex matching on the Hecke generators.
  have hTℂ : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m₀ℂ (heckeGenA M M₀ hM₀M hℓ hℓM) =
        mℂ (heckeGenA M M dvd_rfl hℓ hℓM) := by
    intro ℓ hℓ hℓM
    calc
      m₀ℂ (heckeGenA M M₀ hM₀M hℓ hℓM)
          = χ₀ (s2ImageA M M₀ hM₀M (heckeGenA M M₀ hM₀M hℓ hℓM)) := rfl
      _ = χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM) :=
            congrArg χ₀ (s2ImageA_heckeGen_eq M M₀ hM₀M hℓ hℓM)
      _ = ModularFormClass.qCoeff g ℓ := hχT ℓ hℓ hℓM
      _ = extendCharToGoodS2 M M dvd_rfl mℂ
            (heckeGenS2 M M dvd_rfl hℓ hℓM) := hq ℓ hℓ hℓM
      _ = mℂ (heckeGenA M M dvd_rfl hℓ hℓM) :=
            extendCharToGoodS2_heckeGen M mℂ hℓ hℓM
  -- Complex matching on the diamond generators (via a unit lift).
  have hDℂ : ∀ (u : (ZMod M₀)ˣ),
      m₀ℂ (diamondGenA M M₀ hM₀M u) = ε (u : ZMod M₀) := by
    intro u
    calc
      m₀ℂ (diamondGenA M M₀ hM₀M u)
          = χ₀ (s2ImageA M M₀ hM₀M (diamondGenA M M₀ hM₀M u)) := rfl
      _ = χ₀ (diamondGenS2 M M₀ hM₀M u) :=
            congrArg χ₀ (s2ImageA_diamondGen_eq M M₀ hM₀M u)
      _ = ε (u : ZMod M₀) := hχD u
  have hsub : ∀ a : goodHeckeSubalgebra M M₀ hM₀M,
      ∃ e : rangeField m, m₀ℂ a = φ e := by
    intro a
    have ha : (a : Module.End ℚ (QPeriodLatticeOfBot M₀)) ∈
        Algebra.adjoin ℚ (goodOps M M₀ hM₀M) := a.2
    let p : (x : Module.End ℚ (QPeriodLatticeOfBot M₀)) →
        x ∈ Algebra.adjoin ℚ (goodOps M M₀ hM₀M) → Prop :=
      fun x hx => ∃ e : rangeField m,
        m₀ℂ (⟨x, hx⟩ : goodHeckeSubalgebra M M₀ hM₀M) = φ e
    have hp : p a.val ha := by
      refine Algebra.adjoin_induction (p := p) ?_ ?_ ?_ ?_ ha
      · intro x hx
        dsimp only [p]
        rcases hx with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨u, rfl⟩
        · refine ⟨rangeChar m (heckeGenA M M dvd_rfl hℓ hℓM), ?_⟩
          change m₀ℂ (heckeGenA M M₀ hM₀M hℓ hℓM) =
            φ (rangeChar m (heckeGenA M M dvd_rfl hℓ hℓM))
          exact hTℂ ℓ hℓ hℓM
        · let hvData := ZMod.unitsMap_surjective (n := M₀) (m := M) hM₀M u
          let v := Classical.choose hvData
          have hv : ZMod.unitsMap hM₀M v = u := Classical.choose_spec hvData
          have hchg : (DirichletCharacter.changeLevel hM₀M ε) (v : ZMod M) =
              ε (u : ZMod M₀) := by
            calc
              (DirichletCharacter.changeLevel hM₀M ε) (v : ZMod M)
                  = ε (ZMod.cast (v : ZMod M)) :=
                    DirichletCharacter.changeLevel_eq_cast_of_dvd ε hM₀M v
              _ = ε (u : ZMod M₀) := by
                    have hval := ZMod.unitsMap_val hM₀M v
                    rw [hv] at hval
                    exact congrArg ε hval.symm
          refine ⟨rangeChar m (diamondGenA M M dvd_rfl v), ?_⟩
          change m₀ℂ (diamondGenA M M₀ hM₀M u) =
            φ (rangeChar m (diamondGenA M M dvd_rfl v))
          calc
            m₀ℂ (diamondGenA M M₀ hM₀M u) = ε (u : ZMod M₀) := hDℂ u
            _ = (DirichletCharacter.changeLevel hM₀M ε) (v : ZMod M) := hchg.symm
            _ = extendCharToGoodS2 M M dvd_rfl mℂ
                  (diamondGenS2 M M dvd_rfl v) := hd v
            _ = mℂ (diamondGenA M M dvd_rfl v) :=
                  extendCharToGoodS2_diamondGen M mℂ v
      · intro r
        dsimp only [p]
        refine ⟨algebraMap ℚ (rangeField m) r, ?_⟩
        change m₀ℂ (algebraMap ℚ (goodHeckeSubalgebra M M₀ hM₀M) r) =
          φ (algebraMap ℚ (rangeField m) r)
        calc
          m₀ℂ (algebraMap ℚ (goodHeckeSubalgebra M M₀ hM₀M) r) =
              algebraMap ℚ ℂ r := m₀ℂ.commutes r
          _ = φ (algebraMap ℚ (rangeField m) r) := (φ.commutes r).symm
      · intro x y hx hy hpx hpy
        dsimp only [p] at hpx hpy ⊢
        let e1 := Classical.choose hpx
        have he1 := Classical.choose_spec hpx
        let e2 := Classical.choose hpy
        have he2 := Classical.choose_spec hpy
        refine ⟨e1 + e2, ?_⟩
        have hsubeq : (⟨x + y, add_mem hx hy⟩ :
            goodHeckeSubalgebra M M₀ hM₀M) =
            (⟨x, hx⟩ : goodHeckeSubalgebra M M₀ hM₀M) +
              ⟨y, hy⟩ := Subtype.ext rfl
        calc
          m₀ℂ ⟨x + y, add_mem hx hy⟩
              = m₀ℂ ((⟨x, hx⟩ : goodHeckeSubalgebra M M₀ hM₀M) + ⟨y, hy⟩) :=
                congrArg m₀ℂ hsubeq
          _ = m₀ℂ ⟨x, hx⟩ + m₀ℂ ⟨y, hy⟩ := map_add _ _ _
          _ = φ e1 + φ e2 := by
                calc
                  m₀ℂ ⟨x, hx⟩ + m₀ℂ ⟨y, hy⟩ =
                      φ e1 + m₀ℂ ⟨y, hy⟩ :=
                    congrArg (fun z => z + m₀ℂ ⟨y, hy⟩) he1
                  _ = φ e1 + φ e2 :=
                    congrArg (fun z => φ e1 + z) he2
          _ = φ (e1 + e2) := (map_add φ e1 e2).symm
      · intro x y hx hy hpx hpy
        dsimp only [p] at hpx hpy ⊢
        let e1 := Classical.choose hpx
        have he1 := Classical.choose_spec hpx
        let e2 := Classical.choose hpy
        have he2 := Classical.choose_spec hpy
        refine ⟨e1 * e2, ?_⟩
        have hsubeq : (⟨x * y, mul_mem hx hy⟩ :
            goodHeckeSubalgebra M M₀ hM₀M) =
            (⟨x, hx⟩ : goodHeckeSubalgebra M M₀ hM₀M) *
              ⟨y, hy⟩ := Subtype.ext rfl
        calc
          m₀ℂ ⟨x * y, mul_mem hx hy⟩
              = m₀ℂ ((⟨x, hx⟩ : goodHeckeSubalgebra M M₀ hM₀M) * ⟨y, hy⟩) :=
                congrArg m₀ℂ hsubeq
          _ = m₀ℂ ⟨x, hx⟩ * m₀ℂ ⟨y, hy⟩ := map_mul _ _ _
          _ = φ e1 * φ e2 := by
                calc
                  m₀ℂ ⟨x, hx⟩ * m₀ℂ ⟨y, hy⟩ =
                      φ e1 * m₀ℂ ⟨y, hy⟩ :=
                    congrArg (fun z => z * m₀ℂ ⟨y, hy⟩) he1
                  _ = φ e1 * φ e2 :=
                    congrArg (fun z => φ e1 * z) he2
          _ = φ (e1 * e2) := (map_mul φ e1 e2).symm
    exact hp
  let ψ : rangeField m →ₐ[ℚ] K := (rangeField m).val
  let hK := exists_KCharacter_of_subrange_agree M M₀ hM₀M φ ψ m₀ℂ hsub hdimℂ
  let m₀range := Classical.choose hK
  have hKspec := Classical.choose_spec hK
  have hφm₀ := hKspec.1
  have hdimK := hKspec.2
  refine ⟨M₀, hM₀M, hM₀inst, ε, g, ?_⟩
  refine ⟨hprim, ψ.comp m₀range, hdimK, ?_, ?_⟩
  · intro ℓ hℓ hℓM
    have hrange := congrArg
      (fun f : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] ℂ =>
        f (heckeGenA M M₀ hM₀M hℓ hℓM)) hφm₀
    have hleft : φ (m₀range (heckeGenA M M₀ hM₀M hℓ hℓM)) =
        φ (rangeChar m (heckeGenA M M dvd_rfl hℓ hℓM)) :=
      hrange.trans (hTℂ ℓ hℓ hℓM)
    exact congrArg ψ (hφinj hleft)
  · intro ℓ hℓ hℓM
    have hℓM₀ : ¬ ℓ ∣ M₀ := fun h => hℓM (dvd_trans h hM₀M)
    let u₀ : (ZMod M₀)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM₀
    let v : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
    have hv : ZMod.unitsMap hM₀M v = u₀ := by
      apply Units.ext
      rw [ZMod.unitsMap_val]
      have hvM : (v : ZMod M) = (ℓ : ZMod M) := by
        change ((ZMod.unitOfCoprime ℓ _ : (ZMod M)ˣ) : ZMod M) = (ℓ : ZMod M)
        exact ZMod.coe_unitOfCoprime ℓ _
      have hu₀ : (u₀ : ZMod M₀) = (ℓ : ZMod M₀) := by
        change ((ZMod.unitOfCoprime ℓ _ : (ZMod M₀)ˣ) : ZMod M₀) = (ℓ : ZMod M₀)
        exact ZMod.coe_unitOfCoprime ℓ _
      rw [hvM, hu₀]
      exact ZMod.cast_natCast hM₀M ℓ
    have hchg : (DirichletCharacter.changeLevel hM₀M ε) (v : ZMod M) =
        ε (u₀ : ZMod M₀) := by
      calc
        (DirichletCharacter.changeLevel hM₀M ε) (v : ZMod M)
            = ε (ZMod.cast (v : ZMod M)) :=
              DirichletCharacter.changeLevel_eq_cast_of_dvd ε hM₀M v
        _ = ε (u₀ : ZMod M₀) := by
              have hval := ZMod.unitsMap_val hM₀M v
              rw [hv] at hval
              exact congrArg ε hval.symm
    have hval : m₀ℂ (diamondGenA M M₀ hM₀M u₀) =
        φ (rangeChar m (diamondGenA M M dvd_rfl v)) := by
      calc
        m₀ℂ (diamondGenA M M₀ hM₀M u₀) = ε (u₀ : ZMod M₀) := hDℂ u₀
        _ = (DirichletCharacter.changeLevel hM₀M ε) (v : ZMod M) := hchg.symm
        _ = extendCharToGoodS2 M M dvd_rfl mℂ
              (diamondGenS2 M M dvd_rfl v) := hd v
        _ = mℂ (diamondGenA M M dvd_rfl v) :=
              extendCharToGoodS2_diamondGen M mℂ v
    have hrange := congrArg
      (fun f : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] ℂ =>
        f (diamondGenA M M₀ hM₀M u₀)) hφm₀
    have hleft : φ (m₀range (diamondGenA M M₀ hM₀M u₀)) =
        φ (rangeChar m (diamondGenA M M dvd_rfl v)) :=
      hrange.trans hval
    exact congrArg ψ (hφinj hleft)

end ModularCurve.Hecke

end

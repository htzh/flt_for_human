/-
# Weight-two nebentypus basis and conjugate Hecke eigenvalue

This module supplies the weight-two, Petersson-free prerequisites of the
cell-pairing strong-multiplicity-one route:

* `ModularCurve.FullLevel.gamma1OfBotEquiv`: the identity identification between
  `SH M ⊥` and `CuspForm (Γ₁ M) 2`.
* `CuspForm.weightTwo_exists_basis_hasNebentypus_qCoeff_hecke_eigen`: a
  simultaneous eigenbasis of the good Hecke operators and diamonds on
  `S₂(Γ₁(N))`, obtained algebraically from `HeckeSpectral`.
* `CuspForm.weightTwo_conj_heckeEigenvalue_eq_of_hasNebentypus`: for a nonzero
  weight-two eigenform with nebentypus `ε`, the conjuate of a good `T_p`
  eigenvalue satisfies `conj lam = ε⁻¹ p * lam`.  The proof uses the concrete
  cell Hermitian pairing and `heckeTOpV_star_eq`; no Petersson integral is used.
-/
module

public import FLTForHuman.Hecke.HeckeSpectral
public import FLTForHuman.Hecke.PeriodLatticeStability
public import FLTForHuman.Modular.Forms.LevelLowering
public import FLTForHuman.Hecke.WeightTwoNormSqPow

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000

noncomputable section

open AlgebraicCurve
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm ComplexConjugate

namespace ModularCurve.FullLevel

/-- The identity identification between `Γ_H(M, ⊥)`-forms and `Γ₁(M)`-forms. -/
noncomputable def gamma1OfBotEquiv (M : ℕ) [NeZero M] :
    ModularCurve.SH M ⊥ ≃ₗ[ℂ] CuspForm (CongruenceSubgroup.Gamma1 M) 2 where
  toFun := cuspGamma1OfBot M
  invFun := cuspBotOfGamma1 M
  map_add' f g := by
    apply DFunLike.ext'
    simp only [cuspGamma1OfBot]
    rfl
  map_smul' c f := by
    apply DFunLike.ext'
    simp only [cuspGamma1OfBot]
    rfl
  left_inv f := by
    apply DFunLike.ext'
    simp only [cuspGamma1OfBot, cuspBotOfGamma1]
    rfl
  right_inv f := by
    apply DFunLike.ext'
    simp only [cuspGamma1OfBot, cuspBotOfGamma1]
    rfl

@[simp] theorem gamma1OfBotEquiv_apply (M : ℕ) [NeZero M] (f : ModularCurve.SH M ⊥) :
    gamma1OfBotEquiv M f = cuspGamma1OfBot M f := rfl

@[simp] theorem coe_gamma1OfBotEquiv (M : ℕ) [NeZero M] (f : ModularCurve.SH M ⊥) :
    (⇑(gamma1OfBotEquiv M f) : UpperHalfPlane → ℂ) = ⇑f := rfl

end ModularCurve.FullLevel

namespace ModularCurve.Hecke

open ModularCurve.FullLevel

private lemma coe_diamondLinH_of_bot (M : ℕ) [NeZero M] (d : (ZMod M)ˣ)
    (f : ModularCurve.SH M ⊥) :
    (⇑(CuspForm.diamondLinH (H := ⊥) 2 d f) : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ) :=
  CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M ⊥ 2) d f

end ModularCurve.Hecke

namespace CuspForm

open ModularCurve Hecke

private lemma weightTwo_qCoeff_smul (N : ℕ) [NeZero N] (c : ℂ)
    (f : ModularCurve.SH N ⊥) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(c • f) : UpperHalfPlane → ℂ) n =
      c * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n := by
  simpa [FunLike.coe_smul] using
    ModularFormClass.qCoeff_const_smul'
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering N ⊥) f c n

/-- A weight-two simultaneous eigenbasis for the good Hecke operators and
diamonds on `S₂(Γ₁(N))`, obtained from the algebraic spectral theorem on
`FirstKind (XH N ⊥)`. -/
theorem weightTwo_exists_basis_hasNebentypus_qCoeff_hecke_eigen (N : ℕ) [NeZero N] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (CuspForm (CongruenceSubgroup.Gamma1 N) 2)),
      ∀ i, ∃ ε : DirichletCharacter ℂ N, CuspForm.HasNebentypus ε (b i) ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ lam : ℂ, ∀ m : ℕ,
          ModularFormClass.qCoeff (b i) (p * m) +
              ε (p : ZMod N) * (p : ℂ) ^ ((2 : ℤ) - 1) *
                (if p ∣ m then ModularFormClass.qCoeff (b i) (m / p) else 0) =
            lam * ModularFormClass.qCoeff (b i) m := by
  classical
  obtain ⟨b, χ, hχ⟩ := ModularCurve.Hecke.exists_orthonormalBasis_goodHecke
    (M := N) (H := ⊥)
  let E := (ModularCurve.periodNormalizedEquiv N ⊥).symm
  let bSH : Module.Basis (Fin (Module.finrank ℂ (FirstKind (XH N ⊥)))) ℂ
      (ModularCurve.SH N ⊥) := b.toBasis.map E
  let bG := bSH.map (ModularCurve.FullLevel.gamma1OfBotEquiv N)
  refine ⟨Module.finrank ℂ (FirstKind (XH N ⊥)), bG, fun i => ?_⟩
  let f : ModularCurve.SH N ⊥ := E (b i)
  have hEf : (ModularCurve.periodNormalizedEquiv N ⊥) f = b i := by
    dsimp [f, E]
    exact (ModularCurve.periodNormalizedEquiv N ⊥).apply_symm_apply _
  have hbG : bG i = ModularCurve.FullLevel.cuspGamma1OfBot N f := by
    dsimp [bG, bSH, f]
  have hbi : b i ≠ 0 := by
    intro h0
    have hnorm := b.orthonormal.1 i
    rw [h0] at hnorm
    simp at hnorm
  have hf0 : f ≠ 0 := by
    intro h0
    apply hbi
    rw [← hEf, h0, map_zero]
  have hg0 : bG i ≠ 0 := by
    rw [hbG]
    intro h0
    apply hf0
    apply DFunLike.ext'
    rw [← ModularCurve.FullLevel.coe_cuspGamma1OfBot N f, h0]
    rfl
  -- Eigenvalues of the good operators on `f`.
  have hfT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N),
      CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM f =
        χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) i • f := by
    intro ℓ _ hℓ hℓM
    apply (ModularCurve.periodNormalizedEquiv N ⊥).injective
    rw [map_smul]
    have hcomm := ModularCurve.Hecke.diffEquiv_hecke_comm N ⊥ hℓ hℓM f
    have hgen := hχ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) i
    rw [hcomm, hEf]
    simpa [ModularCurve.Hecke.genOp, ModularCurve.Hecke.heckeTOpV] using hgen
  have hfD : ∀ d : (ZMod N)ˣ,
      CuspForm.diamondLinH (H := ⊥) 2 d f = χ (Sum.inr d) i • f := by
    intro d
    apply (ModularCurve.periodNormalizedEquiv N ⊥).injective
    rw [map_smul, hEf]
    apply Subtype.ext
    rw [ModularCurve.diffEquiv_diamond N ⊥ d f, hEf]
    have hgen := hχ (Sum.inr d) i
    change ModularCurve.Hecke.diamondOpV (M := N) (H := ⊥) d (b i) =
      χ (Sum.inr d) i • b i at hgen
    have hgen' := congrArg (fun x : FirstKind (XH N ⊥) => (x : Ω[XH N ⊥⁄ℂ])) hgen
    simpa [ModularCurve.Hecke.diamondOpV, ModularCurve.Hecke.pullbackAlongFirstKind] using hgen'
  -- The diamond eigenvalues on a nonzero eigenform form a unit-valued character.
  let lam : (ZMod N)ˣ → ℂ := fun d => χ (Sum.inr d) i
  have hlam_one : lam 1 = 1 := by
    have h := congrArg (fun g : ModularCurve.SH N ⊥ => g) (hfD 1)
    rw [CuspForm.diamondLinH_one] at h
    have h1 : lam 1 • f = f := by
      simpa [lam, LinearMap.id] using h.symm
    have hsub : (lam 1 - 1) • f = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hf0)
  have hlam_mul : ∀ d e : (ZMod N)ˣ, lam (d * e) = lam d * lam e := by
    intro d e
    have h := congrArg (fun g : ModularCurve.SH N ⊥ => g) (hfD (d * e))
    rw [CuspForm.diamondLinH_mul] at h
    simp only [LinearMap.comp_apply] at h
    rw [hfD e, map_smul, hfD d] at h
    have hswap : (lam d * lam e) • f = lam (d * e) • f := by
      have h' : (χ (Sum.inr d) i * χ (Sum.inr e) i) • f =
          χ (Sum.inr e) i • χ (Sum.inr d) i • f := by
        rw [smul_smul, mul_comm]
      rw [show lam d * lam e = χ (Sum.inr d) i * χ (Sum.inr e) i from rfl, h']
      exact h
    have h' : (lam (d * e) - lam d * lam e) • f = 0 := by
      rw [sub_smul, hswap, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hf0)
  have hlam_ne : ∀ d, lam d ≠ 0 := by
    intro d h0
    have h := hlam_mul d d⁻¹
    rw [mul_inv_cancel, hlam_one, h0, zero_mul] at h
    exact one_ne_zero h
  let φ : (ZMod N)ˣ →* ℂˣ :=
    { toFun := fun d => Units.mk0 (lam d) (hlam_ne d)
      map_one' := by ext; simp [hlam_one]
      map_mul' := fun d e => by ext; simp [hlam_mul] }
  let ε : DirichletCharacter ℂ N := MulChar.ofUnitHom φ
  have hε_coe : ∀ d : (ZMod N)ˣ, ε (d : ZMod N) = lam d := by
    intro d
    rw [MulChar.ofUnitHom_coe]
    rfl
  refine ⟨ε, ?_, ?_⟩
  · -- `HasNebentypus ε (bG i)`.
    rw [hbG]
    rw [CuspForm.hasNebentypus_iff]
    intro γ hγ
    let σ : CongruenceSubgroup.Gamma0 N := ⟨γ, hγ⟩
    let u : (ZMod N)ˣ := CohCarrier.gamma0Units N σ
    have hcoe := CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD N ⊥ 2) u σ rfl f
    have hslash : (⇑(CuspForm.diamondLinH (H := ⊥) 2 u f) : UpperHalfPlane → ℂ) =
        (⇑(ModularCurve.FullLevel.cuspGamma1OfBot N f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) := by
      rw [hcoe]
      rfl
    rw [← hslash, hfD u, FunLike.coe_smul, ModularCurve.FullLevel.coe_cuspGamma1OfBot]
    have hdd : (u : ZMod N) = ModularForm.Level.dd (N := N) γ := by
      change (CongruenceSubgroup.Gamma0Map N ⟨γ, hγ⟩) = ((γ 1 1 : ℤ) : ZMod N)
      rfl
    rw [← hdd, hε_coe u]
  · intro p hp hpN
    haveI : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨χ (Sum.inl ⟨p, hp, hpN⟩) i, fun m => ?_⟩
    have hfTq : ModularFormClass.qCoeff (⇑(CuspForm.heckeTLinH (H := ⊥) 2 hp hpN f) :
        UpperHalfPlane → ℂ) m =
        χ (Sum.inl ⟨p, hp, hpN⟩) i *
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m := by
      have h := congrArg (fun g : ModularCurve.SH N ⊥ =>
        ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) m) (hfT p hp hpN)
      rw [weightTwo_qCoeff_smul N _ f m] at h
      exact h
    have hlaw := ModularCurve.Hecke.qCoeff_heckeTLinH N ⊥ hp hpN f m
    have hdiam : ModularFormClass.qCoeff
        (⇑(CuspForm.diamondLinH (H := ⊥) 2
          (CohCarrier.unitOfPrimeNotDvd hp hpN) f) : UpperHalfPlane → ℂ) (m / p) =
        χ (Sum.inr (CohCarrier.unitOfPrimeNotDvd hp hpN)) i *
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (m / p) := by
      have h := congrArg (fun g : ModularCurve.SH N ⊥ =>
        ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) (m / p))
        (hfD (CohCarrier.unitOfPrimeNotDvd hp hpN))
      rw [weightTwo_qCoeff_smul N _ f (m / p)] at h
      exact h
    have hlaw' : χ (Sum.inl ⟨p, hp, hpN⟩) i *
        ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m =
        ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (p * m) +
          (p : ℂ) * (if p ∣ m then
            χ (Sum.inr (CohCarrier.unitOfPrimeNotDvd hp hpN)) i *
              ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (m / p) else 0) := by
      rw [← hfTq, hlaw, show m * p = p * m by rw [mul_comm], hdiam]
    have hunit : (CohCarrier.unitOfPrimeNotDvd hp hpN : ZMod N) = (p : ZMod N) := by
      rw [CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
    have hεp : ε (p : ZMod N) = χ (Sum.inr (CohCarrier.unitOfPrimeNotDvd hp hpN)) i := by
      rw [← hunit]
      exact hε_coe _
    have hcoeeq : ∀ n : ℕ, ModularFormClass.qCoeff
        (⇑(ModularCurve.FullLevel.cuspGamma1OfBot N f) : UpperHalfPlane → ℂ) n =
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n := by
      intro n
      rw [ModularCurve.FullLevel.coe_cuspGamma1OfBot]
    rw [show bG i = ModularCurve.FullLevel.cuspGamma1OfBot N f from hbG]
    simp only [hcoeeq, hεp]
    have htwo : ((2 : ℤ) - 1) = 1 := by norm_num
    have hrhs : χ (Sum.inr (CohCarrier.unitOfPrimeNotDvd hp hpN)) i * (p : ℂ) *
        (if p ∣ m then ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (m / p) else 0) =
        (p : ℂ) * (if p ∣ m then
          χ (Sum.inr (CohCarrier.unitOfPrimeNotDvd hp hpN)) i *
            ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (m / p) else 0) := by
      split_ifs <;> ring
    rw [htwo, zpow_one, hrhs, ← hlaw']

/-- Conjugation of a good Hecke eigenvalue for a weight-two form with nebentypus.
Proved algebraically from the cell Hermitian pairing and `heckeTOpV_star_eq`. -/
theorem weightTwo_conj_heckeEigenvalue_eq_of_hasNebentypus
    (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M)
    (g : CuspForm (CongruenceSubgroup.Gamma1 M) 2) (hg0 : g ≠ 0)
    (hg : CuspForm.HasNebentypus ε g) (p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M)
    (lam : ℂ)
    (heig : ∀ n : ℕ, ModularFormClass.qCoeff g (p * n) +
        ε (p : ZMod M) * (p : ℂ) ^ ((2 : ℤ) - 1) *
          (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0) =
        lam * ModularFormClass.qCoeff g n) :
    starRingEnd ℂ lam = ε⁻¹ (p : ZMod M) * lam := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let f : ModularCurve.SH M ⊥ := ModularCurve.FullLevel.cuspBotOfGamma1 M g
  have hfcoe : (⇑f : UpperHalfPlane → ℂ) = ⇑g :=
    ModularCurve.FullLevel.coe_cuspBotOfGamma1 M g
  have hf0 : f ≠ 0 := by
    intro h0
    apply hg0
    apply DFunLike.ext'
    rw [← hfcoe, h0]
    rfl
  let x : FirstKind (XH M ⊥) := ModularCurve.periodNormalizedEquiv M ⊥ f
  have hx0 : x ≠ 0 := by
    intro h0
    apply hf0
    apply (ModularCurve.periodNormalizedEquiv M ⊥).injective
    rw [map_zero]
    exact h0
  -- Diamond eigenvalues of `f`.
  have hfD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := ⊥) 2 d f = ε (d : ZMod M) • f := by
    intro d
    obtain ⟨σ, hσ⟩ := CohCarrier.gamma0Units_surjective M d
    apply DFunLike.ext'
    rw [CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD M ⊥ 2) d σ hσ f,
      FunLike.coe_smul, hfcoe]
    have hdd : ModularForm.Level.dd (N := M) (σ : SL(2, ℤ)) = (d : ZMod M) := by
      rw [show ModularForm.Level.dd (N := M) (σ : SL(2, ℤ)) =
          (CongruenceSubgroup.Gamma0Map M σ) from rfl]
      have hval := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hσ
      simpa [CohCarrier.val_gamma0Units] using hval
    rw [← hdd]
    exact (CuspForm.hasNebentypus_iff ε g).mp hg (σ : SL(2, ℤ)) σ.2
  -- `T_p` eigenvalue on `f`.
  have hfT : CuspForm.heckeTLinH (H := ⊥) 2 hp hpM f = lam • f := by
    apply ModularFormClass.eq_of_forall_qCoeff_eq
      (f := CuspForm.heckeTLinH (H := ⊥) 2 hp hpM f)
      (g := lam • f)
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M ⊥)
    intro n
    rw [weightTwo_qCoeff_smul M lam f n]
    rw [ModularCurve.Hecke.qCoeff_heckeTLinH M ⊥ hp hpM f n]
    have hdiam : ModularFormClass.qCoeff
        (⇑(CuspForm.diamondLinH (H := ⊥) 2
          (CohCarrier.unitOfPrimeNotDvd hp hpM) f) : UpperHalfPlane → ℂ) (n / p) =
        ε (CohCarrier.unitOfPrimeNotDvd hp hpM : ZMod M) *
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (n / p) := by
      have h := congrArg (fun h : ModularCurve.SH M ⊥ =>
        ModularFormClass.qCoeff (⇑h : UpperHalfPlane → ℂ) (n / p))
        (hfD (CohCarrier.unitOfPrimeNotDvd hp hpM))
      rw [weightTwo_qCoeff_smul M _ f (n / p)] at h
      exact h
    rw [hdiam]
    have hcoeq : ∀ m : ℕ, ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m =
        ModularFormClass.qCoeff g m := by
      intro m
      rw [hfcoe]
    have hunit : (CohCarrier.unitOfPrimeNotDvd hp hpM : ZMod M) = (p : ZMod M) := by
      rw [CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
    simp only [hcoeq, hunit]
    rw [show n * p = p * n by rw [mul_comm]]
    have hrhs : (p : ℂ) *
        (if p ∣ n then ε (p : ZMod M) * ModularFormClass.qCoeff g (n / p) else 0) =
        ε (p : ZMod M) * (p : ℂ) *
          (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0) := by
      split_ifs <;> ring
    rw [hrhs]
    have hheig := heig n
    have htwo : ((2 : ℤ) - 1) = 1 := by norm_num
    rw [htwo, zpow_one] at hheig
    exact hheig
  -- The pairing identity at `T_p`.
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hp hpM
  have hT_x : ModularCurve.Hecke.heckeTOpV (M := M) (H := ⊥) p x = lam • x := by
    have h := ModularCurve.Hecke.diffEquiv_hecke_comm M ⊥ hp hpM f
    dsimp [x]
    change ModularCurve.Hecke.heckeCorrespondenceFirstKind M ⊥ p
      (ModularCurve.periodNormalizedEquiv M ⊥ f) =
        lam • ModularCurve.periodNormalizedEquiv M ⊥ f
    rw [← h, hfT, map_smul]
  have hdiam_x : ∀ d : (ZMod M)ˣ,
      ModularCurve.Hecke.diamondOpV (M := M) (H := ⊥) d x =
        ε (d : ZMod M) • x := by
    intro d
    have hE : ModularCurve.periodNormalizedEquiv M ⊥
        (CuspForm.diamondLinH (H := ⊥) 2 d f) = ε (d : ZMod M) • x := by
      dsimp [x]
      rw [hfD d, map_smul]
    have h := congrArg (fun z : FirstKind (XH M ⊥) => (z : Ω[XH M ⊥⁄ℂ])) hE
    apply Subtype.ext
    have hcoe : (↑(ModularCurve.Hecke.diamondOpV (M := M) (H := ⊥) d x) :
        Ω[XH M ⊥⁄ℂ]) =
        Differential.pullbackAlong (diamondAutXH M ⊥ d).toAlgHom
          (x : Ω[XH M ⊥⁄ℂ]) := rfl
    rw [hcoe, ← ModularCurve.diffEquiv_diamond M ⊥ d f]
    exact h
  -- Adjoint formula and cancellation of the positive norm.
  let P : ℂ := ModularCurve.xhHermitianPair M ⊥ x x
  have hP : P ≠ 0 := by
    intro h0
    exact hx0 (ModularCurve.xhHermitianPair_eq_zero_of_self_eq_zero M ⊥ x h0)
  have hinv : ∀ d : (ZMod M)ˣ,
      ε (((d⁻¹ : (ZMod M)ˣ) : ZMod M)) = (ε (d : ZMod M))⁻¹ := by
    intro d
    have hmul : ε (((d⁻¹ : (ZMod M)ˣ) : ZMod M)) * ε (d : ZMod M) = 1 := by
      rw [← map_mul]
      change ε ((d⁻¹ * d : (ZMod M)ˣ) : ZMod M) = 1
      rw [inv_mul_cancel, Units.val_one]
      simp
    exact eq_inv_of_mul_eq_one_left hmul
  have hadj := ModularCurve.Hecke.heckeTOpV_hermitian_adjoint (M := M) (H := ⊥)
    (ℓ := p) hp hpM x x
  rw [hT_x, ModularCurve.xhHermitianPair_smul_left] at hadj
  rw [hdiam_x d⁻¹, hinv d] at hadj
  have hTsmul := (ModularCurve.Hecke.heckeTOpV (M := M) (H := ⊥) p).map_smul
    ((ε (d : ZMod M))⁻¹) x
  rw [hTsmul, hT_x, smul_smul, ModularCurve.FullLevel.xhHermitianPair_smul_right] at hadj
  change lam * P = conj ((ε (d : ZMod M))⁻¹ * lam) * P at hadj
  have hcancel : lam = conj ((ε (d : ZMod M))⁻¹ * lam) :=
    mul_right_cancel₀ hP hadj
  have hconj := congrArg (starRingEnd ℂ) hcancel
  have hconj' : starRingEnd ℂ lam = (ε (d : ZMod M))⁻¹ * lam := by
    simpa [Complex.conj_conj] using hconj
  have hunit_d : (d : ZMod M) = (p : ZMod M) := by
    rw [show d = CohCarrier.unitOfPrimeNotDvd hp hpM from rfl,
      CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
  rw [hunit_d] at hconj'
  have hnorm : ‖ε (p : ZMod M)‖ = 1 := by
    have hu : IsUnit (p : ZMod M) := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hpM
    have := ε.unit_norm_eq_one hu.unit
    rwa [IsUnit.unit_spec] at this
  have hconjε : starRingEnd ℂ (ε (p : ZMod M)) = ε⁻¹ (p : ZMod M) := by
    have := MulChar.star_apply' ε (p : ZMod M)
    rwa [RCLike.star_def] at this
  have hinvε : (ε (p : ZMod M))⁻¹ = ε⁻¹ (p : ZMod M) := by
    rw [show (ε (p : ZMod M))⁻¹ = starRingEnd ℂ (ε (p : ZMod M)) from
      Complex.inv_eq_conj hnorm, hconjε]
  rw [hinvε] at hconj'
  exact hconj'

end CuspForm

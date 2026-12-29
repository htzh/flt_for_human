/-
Minimal-level eigenpackets for the good Hecke algebra on weight-two cusp forms.

This module assembles the WP2 extraction of a minimal-level eigenform and a
complex character from an arbitrary character of the good complex Hecke algebra
`goodS2Alg M N hMN`, together with the resulting one-dimensional eigenspace at
the minimal level and the unconditional period-lattice dimension count.

The main steps are:
* `exists_eigenvector_of_char`: every complex character of the good Hecke
  algebra is realised by a nonzero simultaneous eigenvector in `S₂(Γ₁(N))`;
* `charOfEigenvector`: a simultaneous eigenvector with nonzero norm determines a
  complex character of the good Hecke algebra;
* the primitive-form basis of `WeightTwoPrimitiveBasis.lean` identifies the
  common eigenspace with the span of the matching basis vectors, and strong
  multiplicity one (`WeightTwoSMO.lean`) shows that at the minimal level there
  is a unique matching primitive form, hence a one-dimensional eigenspace.

This is a new construction module over the landed good-algebra, period-lattice
and primitive-form assets; no single pin row carries these exact statements.
-/
module

public import FLTForHuman.Hecke.WeightTwoComplexify
public import FLTForHuman.Hecke.WeightTwoPrimitiveBasis
public import FLTForHuman.Hecke.WeightTwoNebentypus

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct MatrixGroups ModularForm
open Classical

namespace ModularCurve.Hecke

/-- A primitive-form basis datum for the level-`N` cusp forms with the good
Hecke and diamond eigenvalue laws. -/
structure MinimalDatum (N : ℕ) [NeZero N] where
  n : ℕ
  L : Fin n → ℕ
  hL : ∀ i, L i ∣ N
  ε : (i : Fin n) → DirichletCharacter ℂ (L i)
  g : (i : Fin n) → CuspForm (CongruenceSubgroup.Gamma1 (L i)) 2
  G : Fin n → ℕ → S2 N
  hprim : ∀ i, CuspForm.IsPrimitiveForm (ε i) (g i)
  hdist : ∀ i j, i ≠ j → L i ≠ L j ∨
    ∃ m : ℕ, ModularFormClass.qCoeff (g i) m ≠ ModularFormClass.qCoeff (g j) m
  hG : ∀ (i : Fin n) (d : ℕ), d ∣ N / L i → ∀ τ : UpperHalfPlane,
    G i d τ = g i (ModularForm.heckeDiagMatrix d • τ)
  hli : LinearIndependent ℂ
    (fun x : (Σ i : Fin n, ↥(Nat.divisors (N / L i))) => G x.1 (x.2 : ℕ))
  hspan : Submodule.span ℂ (Set.range fun x : (Σ i : Fin n, ↥(Nat.divisors (N / L i))) =>
    G x.1 (x.2 : ℕ)) = ⊤
  hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ N) (i : Fin n) (d : ℕ), d ∣ N / L i →
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM (G i d) =
      ModularFormClass.qCoeff (g i) ℓ • G i d
  hD : ∀ (u : (ZMod N)ˣ) (i : Fin n) (d : ℕ), d ∣ N / L i →
    CuspForm.diamondLinH (H := ⊥) 2 u (G i d) =
      DirichletCharacter.changeLevel (hL i) (ε i) (u : ZMod N) • G i d

abbrev MinimalDatum.Idx {N : ℕ} [NeZero N] (𝒟 : MinimalDatum N) : Type :=
  Σ i : Fin 𝒟.n, ↥(Nat.divisors (N / 𝒟.L i))

noncomputable def MinimalDatum.basis {N : ℕ} [NeZero N] (𝒟 : MinimalDatum N) :
    Module.Basis (MinimalDatum.Idx 𝒟) ℂ (S2 N) :=
  Module.Basis.mk (v := fun x : MinimalDatum.Idx 𝒟 => 𝒟.G x.1 (x.2 : ℕ))
    𝒟.hli (by rw [𝒟.hspan])

theorem MinimalDatum.basis_apply {N : ℕ} [NeZero N] (𝒟 : MinimalDatum N)
    (x : MinimalDatum.Idx 𝒟) :
    MinimalDatum.basis 𝒟 x = 𝒟.G x.1 (x.2 : ℕ) := by
  simp [MinimalDatum.basis]

theorem nonempty_minimalDatum (N : ℕ) [NeZero N] : Nonempty (MinimalDatum N) := by
  obtain ⟨n, L, hL, ε, g, G, hprim, hdist, hH, hG, hli, hspan, hT, hD, hU⟩ :=
    CuspForm.weightTwo_exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      N ⊥
  exact ⟨⟨n, L, hL, ε, g, G, hprim, hdist, hG, hli, hspan, hT, hD⟩⟩

/-- A weight-two cusp form on `Γ_H(N, ⊥)` is a simultaneous eigenvector for the
character `χ` of the good complex Hecke algebra. -/
def IsGoodS2Eigenvector (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) (f : S2 N) : Prop :=
  ∀ a : goodS2Alg M N hMN, (a : Module.End ℂ (S2 N)) f = χ a • f

theorem mem_iInf_eigenspace_iff (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) (f : S2 N) :
    f ∈ (⨅ T : goodS2Alg M N hMN,
        Module.End.eigenspace (T : Module.End ℂ (S2 N)) (χ T)) ↔
      IsGoodS2Eigenvector M N hMN χ f := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, IsGoodS2Eigenvector]

theorem exists_eigenvector_of_char (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) :
    ∃ f : S2 N, f ≠ 0 ∧ IsGoodS2Eigenvector M N hMN χ f := by
  classical
  have : IsReduced (goodS2Alg M N hMN) := goodS2Alg_isReduced M N hMN
  have : IsArtinianRing (goodS2Alg M N hMN) := goodS2Alg_isArtinian M N hMN
  obtain ⟨e, _heidem, hχe, hproj⟩ := exists_eigenProjector χ
  have hene : (e : Module.End ℂ (S2 N)) ≠ 0 := by
    intro h0
    have he0 : e = 0 := Subtype.ext h0
    rw [he0] at hχe
    simp at hχe
  have hex : ∃ v : S2 N, (e : Module.End ℂ (S2 N)) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hene (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  refine ⟨(e : Module.End ℂ (S2 N)) v, hv, ?_⟩
  intro a
  have hmul : (a : Module.End ℂ (S2 N)) * (e : Module.End ℂ (S2 N)) =
      χ a • (e : Module.End ℂ (S2 N)) :=
    congrArg Subtype.val (hproj a)
  calc
    (a : Module.End ℂ (S2 N)) ((e : Module.End ℂ (S2 N)) v)
        = ((a : Module.End ℂ (S2 N)) * (e : Module.End ℂ (S2 N))) v := rfl
    _ = (χ a • (e : Module.End ℂ (S2 N))) v := by rw [hmul]
    _ = χ a • (e : Module.End ℂ (S2 N)) v := rfl

private lemma scalar_unique_of_ne_zero {N : ℕ} [NeZero N] {v : S2 N} (hv : v ≠ 0)
    {a : Module.End ℂ (S2 N)} {c d : ℂ} (h1 : a v = c • v) (h2 : a v = d • v) : c = d := by
  have h : (c - d) • v = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv)

private theorem exists_scalar_of_mem_goodS2Alg (M N : ℕ) [NeZero M] [NeZero N]
    (hMN : N ∣ M) (v : S2 N)
    (h : ∀ T ∈ goodS2Ops M N hMN, ∃ c : ℂ, T v = c • v) :
    ∀ a : goodS2Alg M N hMN, ∃ c : ℂ, (a : Module.End ℂ (S2 N)) v = c • v := by
  intro a
  obtain ⟨x, hx⟩ := a
  change ∃ c : ℂ, x v = c • v
  induction hx using Algebra.adjoin_induction with
  | mem T hT => exact h T hT
  | algebraMap r =>
      refine ⟨r, ?_⟩
      change algebraMap ℂ (Module.End ℂ (S2 N)) r v = r • v
      rw [Algebra.algebraMap_eq_smul_one]
      simp
  | add x y _ _ ihx ihy =>
      obtain ⟨c, hc⟩ := ihx
      obtain ⟨d, hd⟩ := ihy
      refine ⟨c + d, ?_⟩
      rw [LinearMap.add_apply, hc, hd, add_smul]
  | mul x y _ _ ihx ihy =>
      obtain ⟨c, hc⟩ := ihx
      obtain ⟨d, hd⟩ := ihy
      refine ⟨d * c, ?_⟩
      rw [Module.End.mul_apply, hd, map_smul, hc, smul_smul]

/-- A complex character of the good Hecke algebra determined by a nonzero
simultaneous eigenvector for the generators. -/
private noncomputable def charOfEigenvector (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (v : S2 N) (hv : v ≠ 0)
    (h : ∀ T ∈ goodS2Ops M N hMN, ∃ c : ℂ, T v = c • v) :
    goodS2Alg M N hMN →ₐ[ℂ] ℂ where
  toFun a := Classical.choose
    (exists_scalar_of_mem_goodS2Alg M N hMN v h a)
  map_one' := by
    apply scalar_unique_of_ne_zero hv
    · exact Classical.choose_spec (exists_scalar_of_mem_goodS2Alg M N hMN v h 1)
    · change (1 : Module.End ℂ (S2 N)) v = (1 : ℂ) • v
      simp
  map_zero' := by
    apply scalar_unique_of_ne_zero hv
    · exact Classical.choose_spec (exists_scalar_of_mem_goodS2Alg M N hMN v h 0)
    · change (0 : Module.End ℂ (S2 N)) v = (0 : ℂ) • v
      simp
  map_add' a b := by
    apply scalar_unique_of_ne_zero hv
    · exact Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h (a + b))
    · have ha := Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h a)
      have hb := Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h b)
      change ((a : Module.End ℂ (S2 N)) + (b : Module.End ℂ (S2 N))) v =
        (Classical.choose (exists_scalar_of_mem_goodS2Alg M N hMN v h a) +
          Classical.choose (exists_scalar_of_mem_goodS2Alg M N hMN v h b)) • v
      refine (LinearMap.add_apply (a : Module.End ℂ (S2 N)) (b : Module.End ℂ (S2 N)) v).trans ?_
      refine (congrArg₂ (· + ·) ha hb).trans ?_
      exact (add_smul _ _ v).symm
  map_mul' a b := by
    apply scalar_unique_of_ne_zero hv
    · exact Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h (a * b))
    · have ha := Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h a)
      have hb := Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h b)
      change ((a : Module.End ℂ (S2 N)) * (b : Module.End ℂ (S2 N))) v =
        (Classical.choose (exists_scalar_of_mem_goodS2Alg M N hMN v h a) *
          Classical.choose (exists_scalar_of_mem_goodS2Alg M N hMN v h b)) • v
      refine (Module.End.mul_apply (a : Module.End ℂ (S2 N)) (b : Module.End ℂ (S2 N)) v).trans ?_
      refine (congrArg (a : Module.End ℂ (S2 N)) hb).trans ?_
      refine (map_smul (a : Module.End ℂ (S2 N))
        (Classical.choose (exists_scalar_of_mem_goodS2Alg M N hMN v h b)) v).trans ?_
      refine (congrArg
        (fun w => Classical.choose (exists_scalar_of_mem_goodS2Alg M N hMN v h b) • w) ha).trans ?_
      exact (smul_smul _ _ v).trans (by rw [mul_comm])
  commutes' r := by
    apply scalar_unique_of_ne_zero hv
    · exact Classical.choose_spec
        (exists_scalar_of_mem_goodS2Alg M N hMN v h
          (algebraMap ℂ (goodS2Alg M N hMN) r))
    · change algebraMap ℂ (Module.End ℂ (S2 N)) r v = r • v
      rw [Algebra.algebraMap_eq_smul_one]
      simp

private theorem charOfEigenvector_spec (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (v : S2 N) (hv : v ≠ 0)
    (h : ∀ T ∈ goodS2Ops M N hMN, ∃ c : ℂ, T v = c • v)
    (a : goodS2Alg M N hMN) :
    (a : Module.End ℂ (S2 N)) v =
      charOfEigenvector M N hMN v hv h a • v :=
  Classical.choose_spec (exists_scalar_of_mem_goodS2Alg M N hMN v h a)

private theorem charOfEigenvector_gen (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (v : S2 N) (hv : v ≠ 0)
    (h : ∀ T ∈ goodS2Ops M N hMN, ∃ c : ℂ, T v = c • v)
    {T : Module.End ℂ (S2 N)} (hT : T ∈ goodS2Ops M N hMN) {c : ℂ}
    (hc : T v = c • v) :
    charOfEigenvector M N hMN v hv h
        ⟨T, Algebra.subset_adjoin (s := goodS2Ops M N hMN) hT⟩ = c := by
  apply scalar_unique_of_ne_zero hv
  · exact charOfEigenvector_spec M N hMN v hv h
      ⟨T, Algebra.subset_adjoin (s := goodS2Ops M N hMN) hT⟩
  · exact hc


private lemma qCoeff_smul_cuspBotOfGamma1 (M : ℕ) [NeZero M] (c : ℂ)
    (g : CuspForm (CongruenceSubgroup.Gamma1 M) 2) (n : ℕ) :
    ModularFormClass.qCoeff
        (⇑(c • ModularCurve.FullLevel.cuspBotOfGamma1 M g) : UpperHalfPlane → ℂ) n =
      c * ModularFormClass.qCoeff
        (⇑(ModularCurve.FullLevel.cuspBotOfGamma1 M g) : UpperHalfPlane → ℂ) n := by
  simpa [FunLike.coe_smul] using
    ModularFormClass.qCoeff_const_smul'
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M ⊥)
      (ModularCurve.FullLevel.cuspBotOfGamma1 M g) c n

private theorem eigen_diamond_of_hasNebentypus (M : ℕ) [NeZero M]
    {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hg : CuspForm.HasNebentypus ε g) :
    ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := ⊥) 2 d (ModularCurve.FullLevel.cuspBotOfGamma1 M g) =
        ε (d : ZMod M) • ModularCurve.FullLevel.cuspBotOfGamma1 M g := by
  classical
  intro d
  obtain ⟨σ, hσ⟩ := CohCarrier.gamma0Units_surjective M d
  apply DFunLike.ext'
  rw [CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD M ⊥ 2) d σ hσ
      (ModularCurve.FullLevel.cuspBotOfGamma1 M g),
    FunLike.coe_smul, ModularCurve.FullLevel.coe_cuspBotOfGamma1]
  have hdd : ModularForm.Level.dd (N := M) (σ : SL(2, ℤ)) = (d : ZMod M) := by
    rw [show ModularForm.Level.dd (N := M) (σ : SL(2, ℤ)) =
        (CongruenceSubgroup.Gamma0Map M σ) from rfl]
    have hval := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hσ
    simpa [CohCarrier.val_gamma0Units] using hval
  rw [← hdd]
  exact (CuspForm.hasNebentypus_iff ε g).mp hg (σ : SL(2, ℤ)) σ.2

private theorem eigen_T_of_hasNebentypus (M : ℕ) [NeZero M]
    {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hg : CuspForm.HasNebentypus ε g) {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
    {lam : ℂ}
    (heig : ∀ n : ℕ, ModularFormClass.qCoeff g (p * n) +
        ε (p : ZMod M) * (p : ℂ) ^ ((2 : ℤ) - 1) *
          (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0) =
        lam * ModularFormClass.qCoeff g n) :
    CuspForm.heckeTLinH (H := ⊥) 2 hp hpM
        (ModularCurve.FullLevel.cuspBotOfGamma1 M g) =
      lam • ModularCurve.FullLevel.cuspBotOfGamma1 M g := by
  classical
  let f : S2 M := ModularCurve.FullLevel.cuspBotOfGamma1 M g
  have hfcoe : (⇑f : UpperHalfPlane → ℂ) = ⇑g :=
    ModularCurve.FullLevel.coe_cuspBotOfGamma1 M g
  have hfD := eigen_diamond_of_hasNebentypus M hg
  apply ModularFormClass.eq_of_forall_qCoeff_eq
    (f := CuspForm.heckeTLinH (H := ⊥) 2 hp hpM f)
    (g := lam • f)
    (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M ⊥)
  intro n
  rw [qCoeff_smul_cuspBotOfGamma1 M lam g n]
  rw [ModularCurve.Hecke.qCoeff_heckeTLinH M ⊥ hp hpM f n]
  have hdiam : ModularFormClass.qCoeff
      (⇑(CuspForm.diamondLinH (H := ⊥) 2
        (CohCarrier.unitOfPrimeNotDvd hp hpM) f) : UpperHalfPlane → ℂ) (n / p) =
      ε (CohCarrier.unitOfPrimeNotDvd hp hpM : ZMod M) *
        ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (n / p) := by
    have h := congrArg (fun h : S2 M =>
      ModularFormClass.qCoeff (⇑h : UpperHalfPlane → ℂ) (n / p))
      (hfD (CohCarrier.unitOfPrimeNotDvd hp hpM))
    rw [qCoeff_smul_cuspBotOfGamma1 M _ g (n / p)] at h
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


private theorem isGoodS2Eigenvector_iff_generators (M N : ℕ) [NeZero M] [NeZero N]
    (hMN : N ∣ M) (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) (f : S2 N) :
    IsGoodS2Eigenvector M N hMN χ f ↔
      ∀ (T : Module.End ℂ (S2 N)) (hT : T ∈ goodS2Ops M N hMN),
        T f = χ ⟨T, Algebra.subset_adjoin (s := goodS2Ops M N hMN) hT⟩ • f := by
  constructor
  · intro h T hT
    exact h ⟨T, Algebra.subset_adjoin (s := goodS2Ops M N hMN) hT⟩
  · intro h a
    obtain ⟨x, hx⟩ := a
    change x f = χ ⟨x, hx⟩ • f
    induction hx using Algebra.adjoin_induction with
    | mem T hT => exact h T hT
    | algebraMap r =>
        have hmem : algebraMap ℂ (Module.End ℂ (S2 N)) r ∈ goodS2Alg M N hMN :=
          Subalgebra.algebraMap_mem (goodS2Alg M N hMN) r
        have hsub : (⟨algebraMap ℂ (Module.End ℂ (S2 N)) r, hmem⟩ :
            goodS2Alg M N hMN) = algebraMap ℂ (goodS2Alg M N hMN) r :=
          Subtype.ext rfl
        change algebraMap ℂ (Module.End ℂ (S2 N)) r f =
          χ ⟨algebraMap ℂ (Module.End ℂ (S2 N)) r, hmem⟩ • f
        rw [hsub, χ.commutes r, Algebra.algebraMap_eq_smul_one]
        simp
    | add x y hx hy ihx ihy =>
        have hχadd : χ (⟨x + y, add_mem hx hy⟩ : goodS2Alg M N hMN) =
            χ (⟨x, hx⟩ : goodS2Alg M N hMN) +
              χ (⟨y, hy⟩ : goodS2Alg M N hMN) := by
          have hsub : (⟨x + y, add_mem hx hy⟩ : goodS2Alg M N hMN) =
              (⟨x, hx⟩ : goodS2Alg M N hMN) + ⟨y, hy⟩ := Subtype.ext rfl
          rw [hsub]
          exact χ.map_add _ _
        rw [hχadd, LinearMap.add_apply, ihx, ihy, add_smul]
    | mul x y hx hy ihx ihy =>
        have hχmul : χ (⟨x * y, mul_mem hx hy⟩ : goodS2Alg M N hMN) =
            χ (⟨x, hx⟩ : goodS2Alg M N hMN) *
              χ (⟨y, hy⟩ : goodS2Alg M N hMN) := by
          have hsub : (⟨x * y, mul_mem hx hy⟩ : goodS2Alg M N hMN) =
              (⟨x, hx⟩ : goodS2Alg M N hMN) * ⟨y, hy⟩ := Subtype.ext rfl
          rw [hsub]
          exact χ.map_mul _ _
        rw [hχmul, Module.End.mul_apply, ihy, map_smul, ihx, smul_smul, mul_comm]

private def Match (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (x : MinimalDatum.Idx 𝒟) : Prop :=
  (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
    ModularFormClass.qCoeff (𝒟.g x.1) ℓ =
      χ (heckeGenS2 M N hMN hℓ hℓM)) ∧
  (∀ u : (ZMod N)ˣ,
    DirichletCharacter.changeLevel (𝒟.hL x.1) (𝒟.ε x.1) (u : ZMod N) =
      χ (diamondGenS2 M N hMN u))


private theorem isGoodS2Eigenvector_basis_of_match
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    (x : MinimalDatum.Idx 𝒟) (hx : Match M N hMN 𝒟 χ x) :
    IsGoodS2Eigenvector M N hMN χ (MinimalDatum.basis 𝒟 x) := by
  rw [isGoodS2Eigenvector_iff_generators]
  intro T hT
  rcases hT with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩
  · have hsub : (⟨CuspForm.heckeTLinH (H := ⊥) 2 hℓ
        (fun hℓN => hℓM (dvd_trans hℓN hMN)),
        Algebra.subset_adjoin (s := goodS2Ops M N hMN)
          (Or.inl ⟨ℓ, hℓ, hℓM, rfl⟩)⟩ : goodS2Alg M N hMN) =
        heckeGenS2 M N hMN hℓ hℓM := Subtype.ext rfl
    rw [hsub, MinimalDatum.basis_apply]
    have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
    have hdvd : (x.2 : ℕ) ∣ N / 𝒟.L x.1 := Nat.dvd_of_mem_divisors x.2.2
    have h := 𝒟.hT ℓ hℓ hℓN x.1 (x.2 : ℕ) hdvd
    have h' : CuspForm.heckeTLinH (H := ⊥) 2 hℓ
        (fun hℓN => hℓM (dvd_trans hℓN hMN)) (𝒟.G x.1 (x.2 : ℕ)) =
        ModularFormClass.qCoeff (𝒟.g x.1) ℓ • 𝒟.G x.1 (x.2 : ℕ) := by
      simpa using h
    rw [h', hx.1 ℓ hℓ hℓM]
  · have hsub : (⟨CuspForm.diamondLinH (H := ⊥) 2 d,
        Algebra.subset_adjoin (s := goodS2Ops M N hMN) (Or.inr ⟨d, rfl⟩)⟩ :
        goodS2Alg M N hMN) = diamondGenS2 M N hMN d := Subtype.ext rfl
    rw [hsub, MinimalDatum.basis_apply]
    have hdvd : (x.2 : ℕ) ∣ N / 𝒟.L x.1 := Nat.dvd_of_mem_divisors x.2.2
    have h := 𝒟.hD d x.1 (x.2 : ℕ) hdvd
    rw [h, hx.2 d]


private theorem eq_of_eigenbasis_repr_ne_zero
    {M N : ℕ} [NeZero M] [NeZero N]
    (𝒟 : MinimalDatum N)
    {v : S2 N} (T : Module.End ℂ (S2 N)) (lam : MinimalDatum.Idx 𝒟 → ℂ) (c : ℂ)
    (hTb : ∀ y, T (MinimalDatum.basis 𝒟 y) =
      lam y • MinimalDatum.basis 𝒟 y)
    (hvT : T v = c • v)
    (x : MinimalDatum.Idx 𝒟)
    (hx : (MinimalDatum.basis 𝒟).repr v x ≠ 0) : lam x = c := by
  classical
  let b := MinimalDatum.basis 𝒟
  let f : MinimalDatum.Idx 𝒟 → ℂ := fun y => b.repr v y
  have hvsum : v = ∑ y, f y • b y := (b.sum_repr v).symm
  have h1 : T v = ∑ y, (f y * lam y) • b y := by
    rw [hvsum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, hTb y, smul_smul]
  have h2 : c • v = ∑ y, (c * f y) • b y := by
    rw [hvsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, mul_comm]
  have hEq : ∑ y, (f y * lam y) • b y = ∑ y, (c * f y) • b y := by
    rw [← h1, ← h2]
    exact hvT
  have hsumsub : ∑ y, ((f y * lam y) - (c * f y)) • b y = 0 := by
    rw [show (fun y => ((f y * lam y) - (c * f y)) • b y) =
        fun y => (f y * lam y) • b y - (c * f y) • b y from funext fun y => sub_smul _ _ _]
    rw [Finset.sum_sub_distrib, hEq, sub_self]
  have hLI := (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun y => (f y * lam y) - (c * f y)) hsumsub x
  have h' : f x * (lam x - c) = 0 := by
    rw [mul_sub, mul_comm (f x) c]
    exact hLI
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hx)

private theorem match_of_repr_ne_zero
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) {v : S2 N}
    (hv : IsGoodS2Eigenvector M N hMN χ v)
    (x : MinimalDatum.Idx 𝒟)
    (hx : (MinimalDatum.basis 𝒟).repr v x ≠ 0) :
    Match M N hMN 𝒟 χ x := by
  classical
  constructor
  · intro ℓ hℓ hℓM
    let T : Module.End ℂ (S2 N) := CuspForm.heckeTLinH (H := ⊥) 2 hℓ
      (fun hℓN => hℓM (dvd_trans hℓN hMN))
    have hvT : T v = χ (heckeGenS2 M N hMN hℓ hℓM) • v :=
      hv (heckeGenS2 M N hMN hℓ hℓM)
    have hTb : ∀ y : MinimalDatum.Idx 𝒟,
        T (MinimalDatum.basis 𝒟 y) =
          ModularFormClass.qCoeff (𝒟.g y.1) ℓ •
            MinimalDatum.basis 𝒟 y := by
      intro y
      rw [MinimalDatum.basis_apply]
      have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
      have hdvd : (y.2 : ℕ) ∣ N / 𝒟.L y.1 := Nat.dvd_of_mem_divisors y.2.2
      have h := 𝒟.hT ℓ hℓ hℓN y.1 (y.2 : ℕ) hdvd
      simpa [T] using h
    exact eq_of_eigenbasis_repr_ne_zero (M := M) (N := N) 𝒟 T
      (fun y => ModularFormClass.qCoeff (𝒟.g y.1) ℓ)
      (χ (heckeGenS2 M N hMN hℓ hℓM)) hTb hvT x hx
  · intro u
    let T : Module.End ℂ (S2 N) := CuspForm.diamondLinH (H := ⊥) 2 u
    have hvT : T v = χ (diamondGenS2 M N hMN u) • v :=
      hv (diamondGenS2 M N hMN u)
    have hTb : ∀ y : MinimalDatum.Idx 𝒟,
        T (MinimalDatum.basis 𝒟 y) =
          DirichletCharacter.changeLevel (𝒟.hL y.1) (𝒟.ε y.1) (u : ZMod N) •
            MinimalDatum.basis 𝒟 y := by
      intro y
      rw [MinimalDatum.basis_apply]
      have hdvd : (y.2 : ℕ) ∣ N / 𝒟.L y.1 := Nat.dvd_of_mem_divisors y.2.2
      have h := 𝒟.hD u y.1 (y.2 : ℕ) hdvd
      simpa [T] using h
    exact eq_of_eigenbasis_repr_ne_zero (M := M) (N := N) 𝒟 T
      (fun y => DirichletCharacter.changeLevel (𝒟.hL y.1) (𝒟.ε y.1) (u : ZMod N))
      (χ (diamondGenS2 M N hMN u)) hTb hvT x hx


private theorem eigenspace_eq_span_matching
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) :
    (⨅ T : goodS2Alg M N hMN,
        Module.End.eigenspace (T : Module.End ℂ (S2 N)) (χ T)) =
      Submodule.span ℂ (Set.range fun x : {x : MinimalDatum.Idx 𝒟 //
        Match M N hMN 𝒟 χ x} => MinimalDatum.basis 𝒟 x.1) := by
  classical
  apply le_antisymm
  · intro v hv
    have hveig : IsGoodS2Eigenvector M N hMN χ v :=
      (mem_iInf_eigenspace_iff M N hMN χ v).mp hv
    let b := MinimalDatum.basis 𝒟
    have hrepr : v = ∑ y, b.repr v y • b y := (b.sum_repr v).symm
    rw [hrepr]
    refine Submodule.sum_mem _ fun y _ => ?_
    by_cases hM : Match M N hMN 𝒟 χ y
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨y, hM⟩, rfl⟩
    · have hzero : b.repr v y = 0 := by
        by_contra hne
        exact hM (match_of_repr_ne_zero M N hMN 𝒟 χ hveig y hne)
      rw [hzero]
      simp
  · rw [Submodule.span_le]
    rintro v ⟨x, rfl⟩
    exact (mem_iInf_eigenspace_iff M N hMN χ _).mpr
      (isGoodS2Eigenvector_basis_of_match M N hMN 𝒟 χ x.1 x.2)

private theorem finrank_eigenspace_eq_card_matching
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) :
    Module.finrank ℂ ↥(⨅ T : goodS2Alg M N hMN,
        Module.End.eigenspace (T : Module.End ℂ (S2 N)) (χ T)) =
      Fintype.card {x : MinimalDatum.Idx 𝒟 // Match M N hMN 𝒟 χ x} := by
  classical
  rw [eigenspace_eq_span_matching M N hMN 𝒟 χ]
  let v : {x : MinimalDatum.Idx 𝒟 // Match M N hMN 𝒟 χ x} → S2 N :=
    fun x => MinimalDatum.basis 𝒟 x.1
  have hli : LinearIndependent ℂ v :=
    (MinimalDatum.basis 𝒟).linearIndependent.comp
      (fun x : {x : MinimalDatum.Idx 𝒟 // Match M N hMN 𝒟 χ x} => x.1)
      Subtype.val_injective
  exact finrank_span_eq_card hli


private theorem match_level_eq
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N) (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    {x y : MinimalDatum.Idx 𝒟}
    (hx : Match M N hMN 𝒟 χ x) (hy : Match M N hMN 𝒟 χ y) :
    𝒟.L x.1 = 𝒟.L y.1 ∧
      ∀ n : ℕ, ModularFormClass.qCoeff (𝒟.g x.1) n =
        ModularFormClass.qCoeff (𝒟.g y.1) n := by
  classical
  have hLx_ne : 𝒟.L x.1 ≠ 0 := fun h => NeZero.ne N (by
    have := 𝒟.hL x.1
    rw [h, zero_dvd_iff] at this
    exact this)
  have hLy_ne : 𝒟.L y.1 ≠ 0 := fun h => NeZero.ne N (by
    have := 𝒟.hL y.1
    rw [h, zero_dvd_iff] at this
    exact this)
  have : NeZero (𝒟.L x.1) := ⟨hLx_ne⟩
  have : NeZero (𝒟.L y.1) := ⟨hLy_ne⟩
  let S : Finset ℕ := M.primeFactors
  have ha : ∀ p : ℕ, p.Prime → p ∉ S →
      ModularFormClass.qCoeff (𝒟.g x.1) p = ModularFormClass.qCoeff (𝒟.g y.1) p := by
    intro p hp hpS
    have hnotdvd : ¬ p ∣ M := by
      intro hd
      exact hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne M⟩)
    exact (hx.1 p hp hnotdvd).trans (hy.1 p hp hnotdvd).symm
  have hε : ∀ p : ℕ, p.Prime → p ∉ S →
      𝒟.ε x.1 (p : ZMod (𝒟.L x.1)) = 𝒟.ε y.1 (p : ZMod (𝒟.L y.1)) := by
    intro p hp hpS
    have hnotdvdM : ¬ p ∣ M := by
      intro hd
      exact hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne M⟩)
    have hnotdvdN : ¬ p ∣ N := fun h => hnotdvdM (dvd_trans h hMN)
    have : NeZero p := ⟨hp.ne_zero⟩
    let u : (ZMod N)ˣ := CohCarrier.unitOfPrimeNotDvd hp hnotdvdN
    have hxcast : DirichletCharacter.changeLevel (𝒟.hL x.1) (𝒟.ε x.1)
        (u : ZMod N) = 𝒟.ε x.1 (p : ZMod (𝒟.L x.1)) := by
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (𝒟.ε x.1) (𝒟.hL x.1) u]
      congr 1
      have hu : (u : ZMod N) = (p : ZMod N) := by
        rw [show u = CohCarrier.unitOfPrimeNotDvd hp hnotdvdN from rfl,
          CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
      rw [hu, ZMod.cast_natCast (𝒟.hL x.1)]
    have hycast : DirichletCharacter.changeLevel (𝒟.hL y.1) (𝒟.ε y.1)
        (u : ZMod N) = 𝒟.ε y.1 (p : ZMod (𝒟.L y.1)) := by
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (𝒟.ε y.1) (𝒟.hL y.1) u]
      congr 1
      have hu : (u : ZMod N) = (p : ZMod N) := by
        rw [show u = CohCarrier.unitOfPrimeNotDvd hp hnotdvdN from rfl,
          CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
      rw [hu, ZMod.cast_natCast (𝒟.hL y.1)]
    rw [← hxcast, ← hycast, hx.2 u, hy.2 u]
  exact CuspForm.IsPrimitiveForm.weightTwo_level_eq_and_qCoeff_eq_of_forall_prime_notMem_qCoeff_eq
    (𝒟.hprim x.1) (𝒟.hprim y.1) S ha hε

private theorem match_index_eq
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N) (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    {x y : MinimalDatum.Idx 𝒟}
    (hx : Match M N hMN 𝒟 χ x) (hy : Match M N hMN 𝒟 χ y) :
    x.1 = y.1 := by
  classical
  have h := match_level_eq M N hMN 𝒟 χ hx hy
  by_contra hne
  rcases 𝒟.hdist x.1 y.1 hne with hL | ⟨m, hm⟩
  · exact hL h.1
  · exact hm (h.2 m)

private theorem exists_match_of_ne_zero
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (𝒟 : MinimalDatum N) (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ)
    {v : S2 N} (hv0 : v ≠ 0) (hv : IsGoodS2Eigenvector M N hMN χ v) :
    ∃ x : MinimalDatum.Idx 𝒟, Match M N hMN 𝒟 χ x := by
  classical
  by_contra hno
  push Not at hno
  have hzero : ∀ x, (MinimalDatum.basis 𝒟).repr v x = 0 := by
    intro x
    by_contra hne
    exact hno x (match_of_repr_ne_zero M N hMN 𝒟 χ hv x hne)
  have hrepr0 : (MinimalDatum.basis 𝒟).repr v = 0 := by
    ext x
    exact hzero x
  have hrepr00 : (MinimalDatum.basis 𝒟).repr v = (MinimalDatum.basis 𝒟).repr 0 := by
    rw [map_zero]
    exact hrepr0
  exact hv0 ((MinimalDatum.basis 𝒟).repr.injective hrepr00)


private theorem eigen_T_cuspBotOfGamma1_of_isPrimitiveForm
    (M₀ : ℕ) [NeZero M₀]
    {ε : DirichletCharacter ℂ M₀} {g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2}
    (hprim : CuspForm.IsPrimitiveForm ε g)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM₀ : ¬ ℓ ∣ M₀) :
    CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM₀
        (ModularCurve.FullLevel.cuspBotOfGamma1 M₀ g) =
      ModularFormClass.qCoeff g ℓ • ModularCurve.FullLevel.cuspBotOfGamma1 M₀ g :=
  eigen_T_of_hasNebentypus M₀ hprim.isEigenformWith.hasNebentypus hℓ hℓM₀
    (hprim.isEigenformWith.hecke_of_not_dvd hℓ hℓM₀)

private theorem exists_char_of_primitiveForm
    (M M₀ : ℕ) [NeZero M] [NeZero M₀] (hM₀M : M₀ ∣ M)
    {ε : DirichletCharacter ℂ M₀} {g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2}
    (hprim : CuspForm.IsPrimitiveForm ε g) :
    ∃ χ₀ : goodS2Alg M M₀ hM₀M →ₐ[ℂ] ℂ,
      IsGoodS2Eigenvector M M₀ hM₀M χ₀ (ModularCurve.FullLevel.cuspBotOfGamma1 M₀ g) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM) = ModularFormClass.qCoeff g ℓ) ∧
      (∀ u : (ZMod M₀)ˣ,
        χ₀ (diamondGenS2 M M₀ hM₀M u) = ε (u : ZMod M₀)) := by
  classical
  let v : S2 M₀ := ModularCurve.FullLevel.cuspBotOfGamma1 M₀ g
  have hg0 : g ≠ 0 := by
    intro hg
    have h1 : ModularFormClass.qCoeff g 1 = 1 := hprim.isEigenformWith.qCoeff_one
    rw [hg] at h1
    simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero] at h1
  have hv0 : v ≠ 0 := by
    intro hv
    apply hg0
    apply DFunLike.ext'
    change (⇑v : UpperHalfPlane → ℂ) =
      ⇑(0 : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2)
    rw [hv]
    rfl
  have hgen : ∀ T ∈ goodS2Ops M M₀ hM₀M, ∃ c : ℂ, T v = c • v := by
    intro T hT
    rcases hT with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨ModularFormClass.qCoeff g ℓ, ?_⟩
      have hℓM₀ : ¬ ℓ ∣ M₀ := fun h => hℓM (dvd_trans h hM₀M)
      have h := eigen_T_cuspBotOfGamma1_of_isPrimitiveForm M₀ hprim hℓ hℓM₀
      simpa [v] using h
    · refine ⟨ε (u : ZMod M₀), ?_⟩
      have h := eigen_diamond_of_hasNebentypus M₀ hprim.isEigenformWith.hasNebentypus u
      simpa [v] using h
  let χ₀ : goodS2Alg M M₀ hM₀M →ₐ[ℂ] ℂ :=
    charOfEigenvector M M₀ hM₀M v hv0 hgen
  have hχv : IsGoodS2Eigenvector M M₀ hM₀M χ₀ v := by
    rw [isGoodS2Eigenvector_iff_generators]
    intro T hT
    exact charOfEigenvector_spec M M₀ hM₀M v hv0 hgen
      ⟨T, Algebra.subset_adjoin (s := goodS2Ops M M₀ hM₀M) hT⟩
  have hTval : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM) = ModularFormClass.qCoeff g ℓ := by
    intro ℓ hℓ hℓM
    let T : Module.End ℂ (S2 M₀) := CuspForm.heckeTLinH (H := ⊥) 2 hℓ
      (fun hℓM₀ => hℓM (dvd_trans hℓM₀ hM₀M))
    have hTmem : T ∈ goodS2Ops M M₀ hM₀M := Or.inl ⟨ℓ, hℓ, hℓM, rfl⟩
    have hℓM₀ : ¬ ℓ ∣ M₀ := fun h => hℓM (dvd_trans h hM₀M)
    have hc : T v = ModularFormClass.qCoeff g ℓ • v := by
      have h := eigen_T_cuspBotOfGamma1_of_isPrimitiveForm M₀ hprim hℓ hℓM₀
      simpa [T, v] using h
    have hEqSub : (⟨T, Algebra.subset_adjoin (s := goodS2Ops M M₀ hM₀M) hTmem⟩ :
        goodS2Alg M M₀ hM₀M) = heckeGenS2 M M₀ hM₀M hℓ hℓM := Subtype.ext rfl
    rw [← hEqSub]
    exact charOfEigenvector_gen M M₀ hM₀M v hv0 hgen hTmem hc
  have hDval : ∀ u : (ZMod M₀)ˣ,
      χ₀ (diamondGenS2 M M₀ hM₀M u) = ε (u : ZMod M₀) := by
    intro u
    let T : Module.End ℂ (S2 M₀) := CuspForm.diamondLinH (H := ⊥) 2 u
    have hTmem : T ∈ goodS2Ops M M₀ hM₀M := Or.inr ⟨u, rfl⟩
    have hc : T v = ε (u : ZMod M₀) • v := by
      have h := eigen_diamond_of_hasNebentypus M₀ hprim.isEigenformWith.hasNebentypus u
      simpa [T, v] using h
    have hEqSub : (⟨T, Algebra.subset_adjoin (s := goodS2Ops M M₀ hM₀M) hTmem⟩ :
        goodS2Alg M M₀ hM₀M) = diamondGenS2 M M₀ hM₀M u := Subtype.ext rfl
    rw [← hEqSub]
    exact charOfEigenvector_gen M M₀ hM₀M v hv0 hgen hTmem hc
  exact ⟨χ₀, hχv, hTval, hDval⟩


private theorem finrank_eigenspace_eq_one_at_primitiveLevel
    (M M₀ : ℕ) [NeZero M] [NeZero M₀] (hM₀M : M₀ ∣ M)
    {ε : DirichletCharacter ℂ M₀} {g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2}
    (hprim : CuspForm.IsPrimitiveForm ε g) :
    ∃ χ₀ : goodS2Alg M M₀ hM₀M →ₐ[ℂ] ℂ,
      IsGoodS2Eigenvector M M₀ hM₀M χ₀ (ModularCurve.FullLevel.cuspBotOfGamma1 M₀ g) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM) = ModularFormClass.qCoeff g ℓ) ∧
      (∀ u : (ZMod M₀)ˣ, χ₀ (diamondGenS2 M M₀ hM₀M u) = ε (u : ZMod M₀)) ∧
      Module.finrank ℂ ↥(⨅ T : goodS2Alg M M₀ hM₀M,
        Module.End.eigenspace (T : Module.End ℂ (S2 M₀)) (χ₀ T)) = 1 := by
  classical
  obtain ⟨χ₀, heig, hTval, hDval⟩ := exists_char_of_primitiveForm M M₀ hM₀M hprim
  refine ⟨χ₀, heig, hTval, hDval, ?_⟩
  obtain ⟨𝒟₀⟩ := nonempty_minimalDatum M₀
  rw [finrank_eigenspace_eq_card_matching M M₀ hM₀M 𝒟₀ χ₀]
  obtain ⟨w, hw0, hweig⟩ := exists_eigenvector_of_char M M₀ hM₀M χ₀
  obtain ⟨xm, hxm⟩ := exists_match_of_ne_zero M M₀ hM₀M 𝒟₀ χ₀ hw0 hweig
  have hLmatch : ∀ x : MinimalDatum.Idx 𝒟₀, Match M M₀ hM₀M 𝒟₀ χ₀ x → 𝒟₀.L x.1 = M₀ := by
    intro x hx
    have hLx_ne : 𝒟₀.L x.1 ≠ 0 := fun h => NeZero.ne M₀ (by
      have := 𝒟₀.hL x.1
      rw [h, zero_dvd_iff] at this
      exact this)
    have : NeZero (𝒟₀.L x.1) := ⟨hLx_ne⟩
    let S : Finset ℕ := M.primeFactors
    have ha : ∀ p : ℕ, p.Prime → p ∉ S →
        ModularFormClass.qCoeff (𝒟₀.g x.1) p = ModularFormClass.qCoeff g p := by
      intro p hp hpS
      have hnotdvdM : ¬ p ∣ M := by
        intro hd
        exact hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne M⟩)
      exact (hx.1 p hp hnotdvdM).trans (hTval p hp hnotdvdM)
    have hε : ∀ p : ℕ, p.Prime → p ∉ S →
        𝒟₀.ε x.1 (p : ZMod (𝒟₀.L x.1)) = ε (p : ZMod M₀) := by
      intro p hp hpS
      have hnotdvdM : ¬ p ∣ M := by
        intro hd
        exact hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne M⟩)
      have hnotdvdM₀ : ¬ p ∣ M₀ := fun h => hnotdvdM (dvd_trans h hM₀M)
      have : NeZero p := ⟨hp.ne_zero⟩
      let u : (ZMod M₀)ˣ := CohCarrier.unitOfPrimeNotDvd hp hnotdvdM₀
      have hu : (u : ZMod M₀) = (p : ZMod M₀) := by
        rw [show u = CohCarrier.unitOfPrimeNotDvd hp hnotdvdM₀ from rfl,
          CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
      have hxcast : DirichletCharacter.changeLevel (𝒟₀.hL x.1) (𝒟₀.ε x.1)
          (u : ZMod M₀) = 𝒟₀.ε x.1 (p : ZMod (𝒟₀.L x.1)) := by
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (𝒟₀.ε x.1) (𝒟₀.hL x.1) u]
        congr 1
        rw [hu, ZMod.cast_natCast (𝒟₀.hL x.1)]
      have hucast : ε (u : ZMod M₀) = ε (p : ZMod M₀) := congrArg ε hu
      rw [← hxcast, hx.2 u, hDval u, hucast]
    have hsmo := CuspForm.IsPrimitiveForm.weightTwo_level_eq_and_qCoeff_eq_of_forall_prime_notMem_qCoeff_eq
      (𝒟₀.hprim x.1) hprim S ha hε
    exact hsmo.1
  have hunique : ∀ x y : MinimalDatum.Idx 𝒟₀,
      Match M M₀ hM₀M 𝒟₀ χ₀ x → Match M M₀ hM₀M 𝒟₀ χ₀ y → x = y := by
    intro x y hx hy
    have hixy : x.1 = y.1 := match_index_eq M M₀ hM₀M 𝒟₀ χ₀ hx hy
    have hLx : 𝒟₀.L x.1 = M₀ := hLmatch x hx
    have hLy : 𝒟₀.L y.1 = M₀ := hLmatch y hy
    cases x with
    | mk i d =>
      cases y with
      | mk j e =>
        dsimp at hixy hLx hLy
        cases hixy
        have hdiv : M₀ / 𝒟₀.L i = 1 := by rw [hLx, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne M₀))]
        have hd : (d : ℕ) = 1 := by
          have h : (d : ℕ) ∣ 1 := by
            simpa [hdiv] using Nat.dvd_of_mem_divisors d.2
          exact Nat.dvd_one.mp h
        have he : (e : ℕ) = 1 := by
          have h : (e : ℕ) ∣ 1 := by
            simpa [hdiv] using Nat.dvd_of_mem_divisors e.2
          exact Nat.dvd_one.mp h
        have hde : d = e := Subtype.ext (by rw [hd, he])
        rw [hde]
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨xm, hxm⟩, fun y => ?_⟩
  exact Subtype.ext (hunique y.1 xm y.2 hxm)


/-- **Unconditional minimal-level period-lattice dimension.**  From a primitive
newform of level `M₀ ∣ M`, the good complex character it determines extends
uniquely, and its period-lattice eigenspace at `(M, M₀)` has complex dimension
two. -/
theorem finrank_eigenspacePeriod_eq_two_of_primitiveForm
    (M M₀ : ℕ) [NeZero M] [NeZero M₀] (hM₀M : M₀ ∣ M)
    {ε : DirichletCharacter ℂ M₀} {g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2}
    (hprim : CuspForm.IsPrimitiveForm ε g) :
    ∃ χ₀ : goodS2Alg M M₀ hM₀M →ₐ[ℂ] ℂ,
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM) = ModularFormClass.qCoeff g ℓ) ∧
      (∀ u : (ZMod M₀)ˣ,
        χ₀ (diamondGenS2 M M₀ hM₀M u) = ε (u : ZMod M₀)) ∧
      Module.finrank ℂ ↥(eigenspacePeriod M M₀ hM₀M ℂ
        (pullCharacter M M₀ hM₀M χ₀)) = 2 := by
  classical
  obtain ⟨χ₀, _heig, hTval, hDval, hχdim⟩ :=
    finrank_eigenspace_eq_one_at_primitiveLevel M M₀ hM₀M hprim
  let m₀ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] ℂ :=
    pullCharacter M M₀ hM₀M χ₀
  have hmT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m₀ (heckeGenA M M₀ hM₀M hℓ hℓM) =
        χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM) := by
    intro ℓ hℓ hℓM
    have hsub : s2ImageA M M₀ hM₀M (heckeGenA M M₀ hM₀M hℓ hℓM) =
        heckeGenS2 M M₀ hM₀M hℓ hℓM :=
      Subtype.ext (s2ImageAlg_heckeGen M M₀ hM₀M hℓ hℓM)
    change χ₀ (s2ImageA M M₀ hM₀M (heckeGenA M M₀ hM₀M hℓ hℓM)) =
      χ₀ (heckeGenS2 M M₀ hM₀M hℓ hℓM)
    rw [hsub]
  have hmD : ∀ u : (ZMod M₀)ˣ,
      m₀ (diamondGenA M M₀ hM₀M u) =
        χ₀ (diamondGenS2 M M₀ hM₀M u) := by
    intro u
    have hsub : s2ImageA M M₀ hM₀M (diamondGenA M M₀ hM₀M u) =
        diamondGenS2 M M₀ hM₀M u :=
      Subtype.ext (s2ImageAlg_diamondGen M M₀ hM₀M u)
    change χ₀ (s2ImageA M M₀ hM₀M (diamondGenA M M₀ hM₀M u)) =
      χ₀ (diamondGenS2 M M₀ hM₀M u)
    rw [hsub]
  have hdim := finrank_eigenspacePeriod_eq_two_of_S2 M M₀ hM₀M χ₀ hχdim m₀ hmT hmD
  exact ⟨χ₀, hTval, hDval, hdim⟩


/-- **Minimal-level extraction from a complex character.**  Every complex
character of the good Hecke algebra at level `N` (with `N ∣ M`) is matched by a
unique primitive newform of some level `M₀ ∣ N`; the newform has the same good
`T_ℓ` eigenvalues for `ℓ ∤ M` and the same diamond values. -/
theorem exists_primitiveForm_matching_char
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (χ : goodS2Alg M N hMN →ₐ[ℂ] ℂ) :
    ∃ (M₀ : ℕ) (hM₀N : M₀ ∣ N) (ε : DirichletCharacter ℂ M₀)
      (g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2),
      M₀ ≠ 0 ∧ CuspForm.IsPrimitiveForm ε g ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        ModularFormClass.qCoeff g ℓ = χ (heckeGenS2 M N hMN hℓ hℓM)) ∧
      (∀ v : (ZMod N)ˣ,
        DirichletCharacter.changeLevel hM₀N ε (v : ZMod N) =
          χ (diamondGenS2 M N hMN v)) := by
  classical
  obtain ⟨𝒟⟩ := nonempty_minimalDatum N
  obtain ⟨f, hf0, hfeig⟩ := exists_eigenvector_of_char M N hMN χ
  obtain ⟨x, hx⟩ := exists_match_of_ne_zero M N hMN 𝒟 χ hf0 hfeig
  refine ⟨𝒟.L x.1, 𝒟.hL x.1, 𝒟.ε x.1, 𝒟.g x.1, ?_, 𝒟.hprim x.1, hx.1, hx.2⟩
  intro hzero
  have h := 𝒟.hL x.1
  rw [hzero, zero_dvd_iff] at h
  exact NeZero.ne N h

/-- Extend a rational complex character at level `M` to the good complex Hecke
algebra and extract a matching primitive form of level `M₀ ∣ M`. -/
theorem exists_primitiveForm_matching_rationalChar
    (M : ℕ) [NeZero M]
    (m : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] ℂ) :
    ∃ (M₀ : ℕ) (hM₀ : M₀ ∣ M) (ε : DirichletCharacter ℂ M₀)
      (g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2),
      M₀ ≠ 0 ∧ CuspForm.IsPrimitiveForm ε g ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        ModularFormClass.qCoeff g ℓ =
          extendCharToGoodS2 M M dvd_rfl m (heckeGenS2 M M dvd_rfl hℓ hℓM)) ∧
      (∀ v : (ZMod M)ˣ,
        DirichletCharacter.changeLevel hM₀ ε (v : ZMod M) =
          extendCharToGoodS2 M M dvd_rfl m (diamondGenS2 M M dvd_rfl v)) := by
  exact exists_primitiveForm_matching_char M M dvd_rfl
    (extendCharToGoodS2 M M dvd_rfl m)


/-- Extension of a `K`-valued character (along any `ℚ`-embedding `K ↪ ℂ`) at
level `N` to the good complex Hecke algebra, followed by minimal-level
extraction of the matching primitive newform. -/
theorem exists_primitiveForm_matching_fieldChar
    (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    {K : Type*} [Field K] [Algebra ℚ K]
    (φ : K →ₐ[ℚ] ℂ)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K) :
    ∃ (M₀ : ℕ) (hM₀N : M₀ ∣ N) (ε : DirichletCharacter ℂ M₀)
      (g : CuspForm (CongruenceSubgroup.Gamma1 M₀) 2),
      M₀ ≠ 0 ∧ CuspForm.IsPrimitiveForm ε g ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        ModularFormClass.qCoeff g ℓ =
          extendCharToGoodS2 M N hMN (φ.comp m) (heckeGenS2 M N hMN hℓ hℓM)) ∧
      (∀ v : (ZMod N)ˣ,
        DirichletCharacter.changeLevel hM₀N ε (v : ZMod N) =
          extendCharToGoodS2 M N hMN (φ.comp m) (diamondGenS2 M N hMN v)) :=
  exists_primitiveForm_matching_char M N hMN
    (extendCharToGoodS2 M N hMN (φ.comp m))

end ModularCurve.Hecke

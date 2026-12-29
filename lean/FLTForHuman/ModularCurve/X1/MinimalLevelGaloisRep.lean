/-
The `p`-adic Galois representation attached to a Hecke/diamond character of `J₁(M)`,
with prescribed Frobenius characteristic polynomial `X² - d a X + d ℓ` and unramifiedness
away from `M p`, via the minimal-level period-lattice eigenspace and the alternating
similitude pairing.

spec-pin: Theorems/Thm_ModularCurve_exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar.lean
spec-pin: P2M/Sol/S_ModularCurve_exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar.lean
-/
module

public import FLTForHuman.ModularCurve.X1.RankTwoEigenspaceAssembly
public import FLTForHuman.ModularCurve.X1.TateEigenspaceNondegenerate
public import FLTForHuman.Hecke.WeightTwoMinimalLevelPadic
public import FLTForHuman.ModularCurve.Reduction.EichlerShimuraCongruence
public import FLTForHuman.ModularCurve.X1.TorsionDefinedOver
public import FLTForHuman.ModularCurve.TateModuleFiniteness
public import FLTForHuman.GaloisRep.Defs.Adic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open Polynomial

attribute [local instance] ModularCurve.heckeModuleOneBar

namespace ModularCurve

private theorem span_tmul_one_eq_top
    {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module R M] :
    Submodule.span A (Set.range fun x : M => (1 : A) ⊗ₜ[R] x) = ⊤ := by
  have h := Submodule.baseChange_span (A := A) (R := R) (M := M) (Set.univ)
  rw [Submodule.span_univ, Submodule.baseChange_top] at h
  have hset : (TensorProduct.mk R A M (1 : A)) '' (Set.univ : Set M) =
      Set.range fun x : M => (1 : A) ⊗ₜ[R] x := by
    ext z
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, trivial, rfl⟩
  rw [hset] at h
  exact h.symm

private theorem span_baseChange_one_tmul_eq_top
    {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommMonoid M] [Module R M]
    (s : Set M) (hs : Submodule.span R s = ⊤) :
    Submodule.span K ((TensorProduct.mk R K M (1 : K)) '' s) = ⊤ := by
  have h := Submodule.baseChange_span (A := K) (R := R) (M := M) s
  have hbase : (Submodule.span R s).baseChange K =
      (⊤ : Submodule R M).baseChange K :=
    congrArg (fun t : Submodule R M => t.baseChange K) hs
  have htop : (⊤ : Submodule R M).baseChange K = ⊤ :=
    Submodule.baseChange_top K
  exact h.symm.trans (hbase.trans htop)

section TateEmbedding

variable (N p : ℕ) [NeZero N] [Fact p.Prime]

/-- The integral Tate module embedded into the `K`-base change of the rational Tate module. -/
private noncomputable def tateEmbedAdd (K : Type*) [Field K] [Algebra ℚ_[p] K] :
    TateModule p (JOne N) →+ K ⊗[ℚ_[p]] RationalTateModule p (JOne N) where
  toFun x := (1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x)
  map_zero' := by simp
  map_add' x y := by
    simp only [TensorProduct.tmul_add]

omit [NeZero N] in
private theorem tateEmbedAdd_smul {K : Type*} [Field K] [Algebra ℚ_[p] K]
    (c : ℤ_[p]) (x : TateModule p (JOne N)) :
    tateEmbedAdd N p K (c • x) =
      (algebraMap ℚ_[p] K (c : ℚ_[p])) • tateEmbedAdd N p K x := by
  change (1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (c • x)) =
    (algebraMap ℚ_[p] K (c : ℚ_[p])) •
      ((1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x))
  have hinner : (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (c • x) =
      (c : ℚ_[p]) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x) := by
    rw [← TensorProduct.smul_tmul (R := ℤ_[p]) (R' := ℤ_[p])
      c (1 : ℚ_[p]) x]
    rw [TensorProduct.smul_tmul']
    congr 1
  rw [hinner, TensorProduct.tmul_smul]
  rw [← IsScalarTower.algebraMap_smul K (c : ℚ_[p])
    ((1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x))]

private theorem tateEmbedAdd_galois {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (x : TateModule p (JOne N)) :
    ModularCurve.Hecke.galoisRepK N p σ (tateEmbedAdd N p K x) =
      tateEmbedAdd N p K (TateModule.rep p (JOne N)
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x) := by
  change LinearMap.baseChange K (rationalGaloisRep p (JOne N)
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ)
      ((1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x)) = _
  rw [LinearMap.baseChange_tmul]
  change (1 : K) ⊗ₜ[ℚ_[p]] (rationalGaloisRep p (JOne N)
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x)) =
    (1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]]
      (TateModule.rep p (JOne N)
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x))
  rw [rationalGaloisRep_tmul]

omit [NeZero N] in
private theorem span_tateEmbedAdd_eq_top {K : Type*} [Field K] [Algebra ℚ_[p] K] :
    Submodule.span K (Set.range (tateEmbedAdd N p K)) = ⊤ := by
  let s : Set (RationalTateModule p (JOne N)) :=
    Set.range fun x : TateModule p (JOne N) => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x
  have hspanQ : Submodule.span ℚ_[p] s = ⊤ := by
    exact span_tmul_one_eq_top (R := ℤ_[p]) (A := ℚ_[p]) (M := TateModule p (JOne N))
  have hspanK := span_baseChange_one_tmul_eq_top (R := ℚ_[p]) (K := K)
    (M := RationalTateModule p (JOne N)) s hspanQ
  have hset : ((TensorProduct.mk ℚ_[p] K (RationalTateModule p (JOne N)) (1 : K)) '' s) =
      Set.range (tateEmbedAdd N p K) := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
  rwa [hset] at hspanK

end TateEmbedding

section QuadraticTransport

variable (N p : ℕ) [NeZero N] [Fact p.Prime]

omit [NeZero N] in
private theorem baseChange_heckeRep_tateEmbed {K : Type*} [Field K] [Algebra ℚ_[p] K]
    (t : HeckeAlgOne) (x : TateModule p (JOne N)) :
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) t) (tateEmbedAdd N p K x) =
      tateEmbedAdd N p K (TateModule.rep p (JOne N) HeckeAlgOne t x) := by
  change LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) t)
      ((1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x)) =
    (1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]]
      (TateModule.rep p (JOne N) HeckeAlgOne t x))
  rw [LinearMap.baseChange_tmul]
  change (1 : K) ⊗ₜ[ℚ_[p]] (rationalHeckeRepOne p (JOne N) t
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x)) =
    (1 : K) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]]
      (TateModule.rep p (JOne N) HeckeAlgOne t x))
  rw [rationalHeckeRepOne_apply, LinearMap.baseChange_tmul]
  rfl

private theorem eq_zero_of_eq_zero_on_span
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Type*} [AddCommGroup T] (ι : T →+ V)
    (hspan : Submodule.span K (Set.range ι) = ⊤)
    (f : Module.End K V) (h : ∀ x : T, f (ι x) = 0) : f = 0 := by
  apply LinearMap.ext
  intro v
  change f v = 0
  have hv : v ∈ Submodule.span K (Set.range ι) := by
    rw [hspan]
    trivial
  induction hv using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact h x
  | zero => exact map_zero f
  | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, add_zero]
  | smul a y _ ih =>
      rw [map_smul, ih, smul_zero]

private theorem quadratic_on_tateEmbed {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓNp : ¬ ℓ ∣ N * p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (x : TateModule p (JOne N)) :
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen ℓ))
        (ModularCurve.Hecke.galoisRepK N p σ
          (ModularCurve.Hecke.galoisRepK N p σ (tateEmbedAdd N p K x)))
      - LinearMap.baseChange K
          (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩))
        (ModularCurve.Hecke.galoisRepK N p σ (tateEmbedAdd N p K x))
      + (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x = 0 := by
  let T := TateModule p (JOne N)
  let Dint : Module.End ℤ_[p] T :=
    TateModule.rep p (JOne N) HeckeAlgOne (diamondGen ℓ)
  let Hint : Module.End ℤ_[p] T :=
    TateModule.rep p (JOne N) HeckeAlgOne (heckeGenOne ⟨ℓ, hℓ⟩)
  let Sint : Module.End ℤ_[p] T :=
    TateModule.rep p (JOne N)
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ
  let D : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen ℓ))
  let H : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩))
  let G : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
    ModularCurve.Hecke.galoisRepK N p σ
  change D (G (G (tateEmbedAdd N p K x))) -
      H (G (tateEmbedAdd N p K x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x = 0
  have hG1 : G (tateEmbedAdd N p K x) = tateEmbedAdd N p K (Sint x) :=
    tateEmbedAdd_galois (N := N) (p := p) (K := K) σ x
  have hG2 : G (tateEmbedAdd N p K (Sint x)) = tateEmbedAdd N p K (Sint (Sint x)) :=
    tateEmbedAdd_galois (N := N) (p := p) (K := K) σ (Sint x)
  have hD : D (tateEmbedAdd N p K (Sint (Sint x))) =
      tateEmbedAdd N p K (Dint (Sint (Sint x))) :=
    baseChange_heckeRep_tateEmbed (N := N) (p := p) (K := K) (diamondGen ℓ) _
  have hH : H (tateEmbedAdd N p K (Sint x)) =
      tateEmbedAdd N p K (Hint (Sint x)) :=
    baseChange_heckeRep_tateEmbed (N := N) (p := p) (K := K)
      (heckeGenOne ⟨ℓ, hℓ⟩) _
  have hsmul : tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x) =
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x := by
    rw [tateEmbedAdd_smul (N := N) (p := p) (K := K) ((ℓ : ℕ) : ℤ_[p]) x]
    congr 1
  have hES := frobeniusQuadratic_tateModule_jOne N p hcomm hℓ hℓNp A hA σ hσ x
  have hrew : Dint (Sint (Sint x)) - Hint (Sint x) + ((ℓ : ℕ) : ℤ_[p]) • x = 0 := by
    have hcast : ((ℓ : ℕ) : ℤ_[p]) • x = ℓ • x := Nat.cast_smul_eq_nsmul ℤ_[p] ℓ x
    rw [hcast]
    simpa [Dint, Hint, Sint] using hES
  have hGG : G (G (tateEmbedAdd N p K x)) =
      tateEmbedAdd N p K (Sint (Sint x)) := by
    rw [hG1, hG2]
  have hA : D (G (G (tateEmbedAdd N p K x))) =
      tateEmbedAdd N p K (Dint (Sint (Sint x))) :=
    Eq.trans (congrArg D hGG) hD
  have hB : H (G (tateEmbedAdd N p K x)) =
      tateEmbedAdd N p K (Hint (Sint x)) :=
    Eq.trans (congrArg H hG1) hH
  have hfin : tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      tateEmbedAdd N p K (Hint (Sint x)) +
      tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x) = 0 := by
    have hstep1 : tateEmbedAdd N p K (Dint (Sint (Sint x))) -
        tateEmbedAdd N p K (Hint (Sint x)) +
        tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x) =
        tateEmbedAdd N p K (Dint (Sint (Sint x)) - Hint (Sint x)) +
        tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x) :=
      congrArg (fun u => u + tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x))
        (map_sub (tateEmbedAdd N p K) (Dint (Sint (Sint x))) (Hint (Sint x))).symm
    have hstep2 : tateEmbedAdd N p K (Dint (Sint (Sint x)) - Hint (Sint x)) +
        tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x) =
        tateEmbedAdd N p K
          (Dint (Sint (Sint x)) - Hint (Sint x) + ((ℓ : ℕ) : ℤ_[p]) • x) :=
      (map_add (tateEmbedAdd N p K) _ _).symm
    exact hstep1.trans (hstep2.trans ((congrArg (tateEmbedAdd N p K) hrew).trans
      (map_zero (tateEmbedAdd N p K))))
  have h1 : D (G (G (tateEmbedAdd N p K x))) -
      H (G (tateEmbedAdd N p K x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x =
      tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      H (G (tateEmbedAdd N p K x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x :=
    congrArg (fun u => u - H (G (tateEmbedAdd N p K x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x) hA
  have h2 : tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      H (G (tateEmbedAdd N p K x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x =
      tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      tateEmbedAdd N p K (Hint (Sint x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x :=
    congrArg (fun u => tateEmbedAdd N p K (Dint (Sint (Sint x))) - u +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x) hB
  have h3 : tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      tateEmbedAdd N p K (Hint (Sint x)) +
      (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) • tateEmbedAdd N p K x =
      tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      tateEmbedAdd N p K (Hint (Sint x)) +
      tateEmbedAdd N p K (((ℓ : ℕ) : ℤ_[p]) • x) :=
    congrArg (fun u => tateEmbedAdd N p K (Dint (Sint (Sint x))) -
      tateEmbedAdd N p K (Hint (Sint x)) + u) hsmul.symm
  exact h1.trans (h2.trans (h3.trans hfin))

end QuadraticTransport

section GoodActionMatching

variable (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]

private theorem baseChange_heckeGen_eq_goodActionK
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩)) =
      ModularCurve.Hecke.goodActionK M N p hMN
        (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM) := by
  have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
  unfold ModularCurve.Hecke.goodActionK
  have hval : ((ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM :
      ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
      Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)) =
      LinearMap.baseChange ℚ (ModularCurve.Hecke.heckeTLambda N hℓ
        (fun hℓN => hℓM (dvd_trans hℓN hMN))) := rfl
  rw [hval, ModularCurve.Hecke.goodPsiAlg_heckeTLambda N p hcomm hℓ hℓN]

private theorem baseChange_diamondGen_eq_goodActionK
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (u : (ZMod N)ˣ) {ℓ : ℕ} (hu : (u : ZMod N) = (ℓ : ZMod N)) :
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen ℓ)) =
      ModularCurve.Hecke.goodActionK M N p hMN
        (ModularCurve.Hecke.diamondGenA M N hMN u) := by
  unfold ModularCurve.Hecke.goodActionK
  have hval : ((ModularCurve.Hecke.diamondGenA M N hMN u :
      ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
      Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)) =
      LinearMap.baseChange ℚ (ModularCurve.Hecke.diamondLambda N u) := rfl
  rw [hval, ModularCurve.Hecke.goodPsiAlg_diamondLambda N p hcomm u]
  have hres : (((u : ZMod N).val : ℕ) : ZMod N) = (ℓ : ZMod N) := by
    calc
      (((u : ZMod N).val : ℕ) : ZMod N) = (u : ZMod N) := ZMod.natCast_zmod_val _
      _ = (ℓ : ZMod N) := hu
  have hcongr : ModularCurve.rationalDiamondOne p (JOne N) ((u : ZMod N).val) =
      ModularCurve.rationalDiamondOne p (JOne N) ℓ :=
    ModularCurve.Hecke.rationalDiamondOne_congr N p hres
  exact congrArg (fun f : Module.End ℚ_[p] (RationalTateModule p (JOne N)) =>
    LinearMap.baseChange K f) (congrArg Subtype.val hcongr).symm

end GoodActionMatching

section GenericBilinear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem bilinear_sim_of_action
    (B : LinearMap.BilinForm K V)
    (D G : Module.End K V) (W : Submodule K V)
    (lam ell d : K)
    (hGW : ∀ v ∈ W, G v ∈ W)
    (hD : ∀ v ∈ W, D v = lam • v)
    {x y : V} (hx : x ∈ W)
    (hsim : B (D (G x)) (G y) = ell * B x y)
    (hd : lam * d = 1) :
    B (G x) (G y) = d * ell * B x y := by
  have hleft : B (lam • G x) (G y) = lam * B (G x) (G y) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hB : lam * B (G x) (G y) = ell * B x y := by
    have h := hsim
    rw [hD (G x) (hGW x hx)] at h
    rwa [hleft] at h
  calc
    B (G x) (G y) = (d * lam) * B (G x) (G y) := by
      rw [show d * lam = 1 from by rw [mul_comm d lam]; exact hd, one_mul]
    _ = d * (lam * B (G x) (G y)) := by rw [mul_assoc]
    _ = d * (ell * B x y) := by rw [hB]
    _ = d * ell * B x y := by rw [← mul_assoc]

private theorem det_galois_action_on_eigenspace
    (B : LinearMap.BilinForm K V)
    (W : Submodule K V) [Module.Finite K W]
    (hfin : Module.finrank K W = 2)
    (halt : ∀ x : V, B x x = 0)
    (hnd : ∀ x : W, (∀ y : W, B (x : V) (y : V) = 0) → x = 0)
    (f : Module.End K W) (c : K)
    (hsimW : ∀ x y : W, B ((f x : W) : V) ((f y : W) : V) = c * B (x : V) (y : V)) :
    LinearMap.det f = c := by
  let BW : LinearMap.BilinForm K W := LinearMap.BilinForm.restrict B W
  have hsim' : ∀ x y : W, BW (f x) (f y) = c * BW x y := by
    intro x y
    change B ((f x : W) : V) ((f y : W) : V) = c * B (x : V) (y : V)
    exact hsimW x y
  refine ModularCurve.AlternateRankTwo.det_eq_of_alternating_similitude hfin BW ?_ ?_ f c hsim'
  · intro x
    change B (x : V) (x : V) = 0
    exact halt (x : V)
  · intro x hx
    apply hnd x
    intro y
    have h := hx y
    change B (x : V) (y : V) = 0 at h
    exact h

private theorem quadratic_on_submodule
    (W : Submodule K V) (D H G : Module.End K V)
    (lam mu c d : K)
    (hGW : ∀ v ∈ W, G v ∈ W)
    (hD : ∀ v ∈ W, D v = lam • v)
    (hH : ∀ v ∈ W, H v = mu • v)
    (x : W) (hd : lam * d = 1)
    (hV : D (G (G (x : V))) - H (G (x : V)) + c • (x : V) = 0) :
    G (G (x : V)) - (d * mu) • G (x : V) + (d * c) • (x : V) = 0 := by
  have hxW : (x : V) ∈ W := x.2
  have hGxW : G (x : V) ∈ W := hGW _ hxW
  have hD' : D (G (G (x : V))) = lam • G (G (x : V)) :=
    hD (G (G (x : V))) (hGW _ hGxW)
  have hH' : H (G (x : V)) = mu • G (x : V) := hH (G (x : V)) hGxW
  have hV' : lam • G (G (x : V)) - mu • G (x : V) + c • (x : V) = 0 := by
    rw [hD', hH'] at hV
    exact hV
  have hsmul := congrArg (fun v : V => d • v) hV'
  simp only [smul_add, smul_sub, smul_smul, smul_zero] at hsmul
  rw [show d * lam = 1 from by rw [mul_comm d lam]; exact hd, one_smul] at hsmul
  exact hsmul

private theorem linear_end_smul_of_tower
    {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
    (f : Module.End K V) (o : O) (v : V) :
    f (o • v) = o • f v := by
  rw [← IsScalarTower.algebraMap_smul K o v, map_smul,
    ← IsScalarTower.algebraMap_smul K o (f v)]

end GenericBilinear

section RankTwoAssembly

variable (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
variable (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
variable (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)

omit [NeZero N] in
private theorem unitOfPrimeNotDvd_cast {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    ((CohCarrier.unitOfPrimeNotDvd hℓ hℓN : (ZMod N)ˣ) : ZMod N) = (ℓ : ZMod N) := by
  change ((ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓN) :
    (ZMod N)ˣ) : ZMod N) = (ℓ : ZMod N)
  exact ZMod.coe_unitOfCoprime ℓ _

private theorem frobenius_det_on_eigenspace
    (hdimW : Module.finrank K
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) = 2)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    {dK : K}
    (hd : m₀ (ModularCurve.Hecke.diamondGenA M N hMN
        (CohCarrier.unitOfPrimeNotDvd hℓ
          (fun h => hℓMp (dvd_trans h (dvd_mul_of_dvd_left hMN p))))) * dK = 1) :
    let f : Module.End K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
      ModularCurve.AlternateRankTwo.restrictGaloisW (K := K)
        (ModularCurve.Hecke.galoisRepK (K := K) N p)
        (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀)
        (fun σ _ hx => ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ σ hx)
        σ
    LinearMap.det (M := ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (A := K) f =
      dK * algebraMap ℚ_[p] K (ℓ : ℚ_[p]) := by
  let W := ModularCurve.Hecke.eigenspaceW M N p hMN K m₀
  let B : LinearMap.BilinForm K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
    ModularCurve.pairingJOneK N p K
  let G : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
    ModularCurve.Hecke.galoisRepK N p σ
  let D : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen ℓ))
  let hℓN : ¬ ℓ ∣ N := fun h => hℓMp (dvd_trans h (dvd_mul_of_dvd_left hMN p))
  let u : (ZMod N)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓN
  let lam : K := m₀ (ModularCurve.Hecke.diamondGenA M N hMN u)
  have hfinW : Module.finrank K W = 2 := hdimW
  let : Module.Free K W := Module.Free.of_divisionRing K W
  let : Module.Finite K W := Module.finite_of_finrank_eq_succ (n := 1) hfinW
  let f : Module.End K W :=
    ModularCurve.AlternateRankTwo.restrictGaloisW (K := K) (ModularCurve.Hecke.galoisRepK (K := K) N p) W
      (fun σ _ hx => ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ σ hx)
      σ
  change LinearMap.det (M := W) (A := K) f = dK * algebraMap ℚ_[p] K (ℓ : ℚ_[p])
  have hGW : ∀ v ∈ W, G v ∈ W := fun v hv => by
    exact ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ σ hv
  have hu : (u : ZMod N) = (ℓ : ZMod N) := unitOfPrimeNotDvd_cast N hℓ hℓN
  have hD_eq : D = ModularCurve.Hecke.goodActionK M N p hMN
      (ModularCurve.Hecke.diamondGenA M N hMN u) :=
    baseChange_diamondGen_eq_goodActionK M N p hMN hcomm u hu
  have hDact : ∀ v ∈ W, D v = lam • v := by
    intro v hv
    have h := (ModularCurve.Hecke.mem_eigenspaceW_iff M N p hMN K m₀ v).mp hv
      (ModularCurve.Hecke.diamondGenA M N hMN u)
    exact Eq.trans (congrArg (fun T : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) =>
      T v) hD_eq) h
  have hℓp : ℓ ≠ p := by
    intro h
    exact hℓMp (h.symm ▸ dvd_mul_left p M)
  have hpair : ∀ x y : W,
      B (D (G (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))))
        (G (y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) =
      algebraMap ℚ_[p] K (ℓ : ℚ_[p]) *
        B (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
          (y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) := by
    intro x y
    exact ModularCurve.pairingJOne_baseChange_frobenius_similitude
      (N := N) (p := p) (K := K) hcomm hℓ hℓN hℓp A hA σ hσ
      (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
      (y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
  have hsimW : ∀ x y : W,
      B ((f x : W) : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
        ((f y : W) : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) =
      (dK * algebraMap ℚ_[p] K (ℓ : ℚ_[p])) *
        B (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
          (y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) := by
    intro x y
    have hgx : ∀ z : W, G (z : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) =
        ((f z : W) : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) := fun z => rfl
    have hsim := bilinear_sim_of_action (K := K) (V := K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
      B D G W lam (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) dK hGW hDact x.2
      (hpair x y) hd
    simpa only [hgx x, hgx y] using hsim
  have hdet := det_galois_action_on_eigenspace (K := K)
    (V := K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) B W hfinW
    (fun x => ModularCurve.pairingJOne_baseChange_self (N := N) (p := p) (K := K) x)
    (fun x hx => ModularCurve.eigenspaceW_pairing_nondegenerate
      (N := N) (p := p) (K := K) hMN hcomm m₀ x hx)
    f (dK * algebraMap ℚ_[p] K (ℓ : ℚ_[p])) hsimW
  exact hdet

private theorem frobenius_quadratic_on_eigenspace
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p) (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (u : (ZMod N)ˣ) (hu : (u : ZMod N) = (ℓ : ZMod N))
    {dK : K}
    (hd : m₀ (ModularCurve.Hecke.diamondGenA M N hMN u) * dK = 1) :
    ∀ x : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀,
      ModularCurve.Hecke.galoisRepK (K := K) N p σ
          (ModularCurve.Hecke.galoisRepK (K := K) N p σ
            (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)))
        - (dK * m₀ (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM)) •
          ModularCurve.Hecke.galoisRepK (K := K) N p σ
            (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
        + (dK * algebraMap ℚ_[p] K (ℓ : ℚ_[p])) •
          (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) = 0 := by
  let V := K ⊗[ℚ_[p]] RationalTateModule p (JOne N)
  let W := ModularCurve.Hecke.eigenspaceW M N p hMN K m₀
  let G : Module.End K V := ModularCurve.Hecke.galoisRepK (K := K) N p σ
  let D : Module.End K V :=
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen ℓ))
  let H : Module.End K V :=
    LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩))
  let cK : K := algebraMap ℚ_[p] K (ℓ : ℚ_[p])
  let hℓN : ¬ ℓ ∣ N := fun h => hℓMp (dvd_trans h (dvd_trans hMN (Nat.dvd_mul_right M p)))
  let hℓNp : ¬ ℓ ∣ N * p := fun h => hℓMp (dvd_trans h (Nat.mul_dvd_mul_right hMN p))
  have hquadV : ∀ v : V, D (G (G v)) - H (G v) + cK • v = 0 := by
    have hzero : D * G * G - H * G + cK • (1 : Module.End K V) = 0 := by
      refine eq_zero_of_eq_zero_on_span (K := K) (V := V)
        (T := TateModule p (JOne N)) (ι := tateEmbedAdd N p K)
        (span_tateEmbedAdd_eq_top (N := N) (p := p) (K := K)) _ ?_
      intro x
      have h := quadratic_on_tateEmbed (N := N) (p := p) (K := K)
        hcomm hℓ hℓNp A hA σ hσ x
      simpa [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, D, H, G, cK] using h
    intro v
    have h := LinearMap.congr_fun hzero v
    simpa [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, D, H, G, cK] using h
  have hGW : ∀ v ∈ W, G v ∈ W := fun v hv => by
    exact ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ σ hv
  have hD_eq : D = ModularCurve.Hecke.goodActionK M N p hMN
      (ModularCurve.Hecke.diamondGenA M N hMN u) :=
    baseChange_diamondGen_eq_goodActionK M N p hMN hcomm u hu
  have hH_eq : H = ModularCurve.Hecke.goodActionK M N p hMN
      (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM) :=
    baseChange_heckeGen_eq_goodActionK M N p hMN hcomm hℓ hℓM
  have hDact : ∀ v ∈ W, D v =
      m₀ (ModularCurve.Hecke.diamondGenA M N hMN u) • v := by
    intro v hv
    have h := (ModularCurve.Hecke.mem_eigenspaceW_iff M N p hMN K m₀ v).mp hv
      (ModularCurve.Hecke.diamondGenA M N hMN u)
    exact Eq.trans (congrArg (fun T : Module.End K V => T v) hD_eq) h
  have hHact : ∀ v ∈ W, H v =
      m₀ (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM) • v := by
    intro v hv
    have h := (ModularCurve.Hecke.mem_eigenspaceW_iff M N p hMN K m₀ v).mp hv
      (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM)
    exact Eq.trans (congrArg (fun T : Module.End K V => T v) hH_eq) h
  intro x
  exact quadratic_on_submodule (K := K) (V := V) W D H G
    (m₀ (ModularCurve.Hecke.diamondGenA M N hMN u))
    (m₀ (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM)) cK dK
    hGW hDact hHact x hd (hquadV (x : V))

end RankTwoAssembly



section MainAssembly

private theorem exists_smul_eq_of_mem_maximalIdeal_pow
    (p : ℕ) [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (m : ℕ)
    {d : M} (hd : d ∈ (IsLocalRing.maximalIdeal ℤ_[p] ^ m) •
      (⊤ : Submodule ℤ_[p] M)) :
    ∃ y : M, d = ((p : ℤ_[p]) ^ m) • y := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hd
  obtain ⟨y, -, hy⟩ := hd
  exact ⟨y, hy.symm⟩

private abbrev TateSpace (N p : ℕ) [NeZero N] [Fact p.Prime]
    (K : Type) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K] :=
  K ⊗[ℚ_[p]] RationalTateModule p (JOne N)

private noncomputable def minimalLevelVO
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K) :
    Submodule O (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
  ModularCurve.AlternateRankTwo.periodLattice (O := O)
    (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)

private noncomputable def minimalLevelRhoV
    (N p : ℕ) [NeZero N] [Fact p.Prime]
    (K : Type) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Module.End K (TateSpace N p K) :=
  ModularCurve.Hecke.galoisRepK (K := K) N p

private noncomputable def minimalLevelRhoT (N p : ℕ) [NeZero N] [Fact p.Prime] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Module.End ℤ_[p] (TateModule p (JOne N)) :=
  TateModule.rep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

private noncomputable def minimalLevelRhoO
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Module.End O (minimalLevelVO M N p hMN O m₀) :=
  ModularCurve.AlternateRankTwo.restrictGaloisO
    (minimalLevelRhoV N p K) (minimalLevelRhoT N p)
    (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)
    (fun σ _ hx => ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ σ hx)
    (fun σ x => tateEmbedAdd_galois (N := N) (p := p) (K := K) σ x)

private theorem minimalLevel_iota_smul
    (M N p : ℕ) [NeZero M] [NeZero N] [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (i₀ : ℤ_[p] →+* O)
    (hconst : ∀ c : ℤ_[p], algebraMap ℚ_[p] K (c : ℚ_[p]) = algebraMap O K (i₀ c)) :
    ∀ (r : ℤ_[p]) (x : TateModule p (JOne N)),
      tateEmbedAdd N p K (r • x) =
        algebraMap O K (i₀ r) • tateEmbedAdd N p K x := by
  intro r x
  rw [tateEmbedAdd_smul (N := N) (p := p) (K := K) r x]
  congr 1
  exact hconst r

private noncomputable def minimalLevelGaloisRep
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (i₀ : ℤ_[p] →+* O)
    (hconst : ∀ c : ℤ_[p], algebraMap ℚ_[p] K (c : ℚ_[p]) = algebraMap O K (i₀ c))
    (hpO : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (hdim : Module.finrank K ↥(ModularCurve.Hecke.eigenspacePeriod M N hMN K m₀) = 2) :
    GaloisRepAdic O := by
  classical
  let : Algebra ℤ_[p] O := i₀.toAlgebra
  have hdimW : Module.finrank K
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) = 2 := by
    rw [ModularCurve.Hecke.finrank_eigenspaceW]
    exact hdim
  let : Module.Finite ℤ_[p] (TateModule p (JOne N)) :=
    ModularCurve.moduleFinite_padicInt_tateModule_jOne N p
  let : Module.Free K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
    Module.Free.of_divisionRing K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀)
  let : AddCommGroup (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := inferInstance
  let : Module O (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := inferInstance
  let : Module.Finite K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
    Module.finite_of_finrank_eq_succ (n := 1) hdimW
  have hι_smul : ∀ (r : ℤ_[p]) (x : TateModule p (JOne N)),
      tateEmbedAdd N p K (r • x) =
        algebraMap ℤ_[p] O r • tateEmbedAdd N p K x := by
    intro r x
    rw [minimalLevel_iota_smul M N p O i₀ hconst r x]
    rw [← IsScalarTower.algebraMap_smul K (algebraMap ℤ_[p] O r)
      (tateEmbedAdd N p K x)]
    congr 1
  have hspan : Submodule.span K
      (Set.range (tateEmbedAdd N p K)) = ⊤ :=
    span_tateEmbedAdd_eq_top (N := N) (p := p) (K := K)
  let hWstable : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (x : TateSpace N p K),
      x ∈ ModularCurve.Hecke.eigenspaceW M N p hMN K m₀ →
        minimalLevelRhoV N p K σ x ∈
          ModularCurve.Hecke.eigenspaceW M N p hMN K m₀ := by
    intro σ x hx
    exact ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ σ hx
  have hι_gal : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (x : TateModule p (JOne N)),
      minimalLevelRhoV N p K σ (tateEmbedAdd N p K x) =
        tateEmbedAdd N p K (minimalLevelRhoT N p σ x) := by
    intro σ x
    exact tateEmbedAdd_galois (N := N) (p := p) (K := K) σ x
  let hVO_free : Module.Free O (minimalLevelVO M N p hMN O m₀) :=
    ModularCurve.AlternateRankTwo.periodLattice_free (R := ℤ_[p])
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)
      hι_smul hspan
  let hVO_finite : Module.Finite O (minimalLevelVO M N p hMN O m₀) :=
    ModularCurve.AlternateRankTwo.periodLattice_finite (R := ℤ_[p])
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K) hι_smul
  have hfinrankO : Module.finrank O (minimalLevelVO M N p hMN O m₀) = 2 := by
    change Module.finrank O (ModularCurve.AlternateRankTwo.periodLattice (O := O)
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)) = 2
    rw [ModularCurve.AlternateRankTwo.periodLattice_finrank (R := ℤ_[p])
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K) hι_smul hspan]
    exact hdimW
  have hr : algebraMap ℤ_[p] O (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal O := by
    have h : algebraMap ℤ_[p] O (p : ℤ_[p]) = (p : O) := by
      change i₀ (p : ℤ_[p]) = (p : O)
      rw [map_natCast]
    rwa [h]
  have hp : p.Prime := Fact.out
  have hcont : ∀ m : ℕ, ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (∀ x ∈ L, σ x = x) → ∀ x : TateModule p (JOne N),
            ∃ y : TateModule p (JOne N),
              minimalLevelRhoT N p σ x - x = ((p : ℤ_[p]) ^ m) • y := by
    intro m
    obtain ⟨L, hLfin, hfix⟩ :=
      ModularCurve.JOne.exists_finiteDimensional_smul_eq_self_of_torsion N
        (p ^ m) (pow_pos hp.pos m)
    refine ⟨L, hLfin, fun σ hσ x => ?_⟩
    have hmem : minimalLevelRhoT N p σ x - x ∈
        (IsLocalRing.maximalIdeal ℤ_[p] ^ m) •
          (⊤ : Submodule ℤ_[p] (TateModule p (JOne N))) := by
      exact TateModule.rep_sub_mem_of_forall_torsionBy σ m
        (fun y hy => hfix σ hσ y ((Submodule.mem_torsionBy_iff (R := ℤ)
          (M := JOne N) (a := ((p ^ m : ℕ) : ℤ)) y).mp hy)) x
    obtain ⟨y, hy⟩ := exists_smul_eq_of_mem_maximalIdeal_pow (p := p)
      (M := TateModule p (JOne N)) (m := m) hmem
    exact ⟨y, hy⟩
  have hcontO : @GaloisActionIsAdicContinuous O _ _
      (minimalLevelVO M N p hMN O m₀)
      (inferInstance : AddCommGroup (minimalLevelVO M N p hMN O m₀))
      (inferInstance : Module O (minimalLevelVO M N p hMN O m₀))
      (minimalLevelRhoO M N p hMN O hcomm m₀) := by
    exact ModularCurve.AlternateRankTwo.periodLattice_isAdicContinuous (R := ℤ_[p])
      (minimalLevelRhoV N p K) (minimalLevelRhoT N p)
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)
      hWstable hι_smul hι_gal (p : ℤ_[p]) hr hcont
  exact
    { V := minimalLevelVO M N p hMN O m₀
      instAddCommGroup := (inferInstance : AddCommGroup (minimalLevelVO M N p hMN O m₀))
      instModule := (inferInstance : Module O (minimalLevelVO M N p hMN O m₀))
      instFree := hVO_free
      instFinite := hVO_finite
      finrank_eq := hfinrankO
      ρ := minimalLevelRhoO M N p hMN O hcomm m₀
      isAdicContinuous := hcontO }

private theorem minimalLevelGaloisRep_charpoly
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (i₀ : ℤ_[p] →+* O)
    (hconst : ∀ c : ℤ_[p], algebraMap ℚ_[p] K (c : ℚ_[p]) = algebraMap O K (i₀ c))
    (hpO : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (Λ : ↥(ModularCurve.rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (hdim : Module.finrank K ↥(ModularCurve.Hecke.eigenspacePeriod M N hMN K m₀) = 2)
    (hhecke : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m₀ (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM) =
        Λ (ModularCurve.rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩))
    (hdia : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m₀ (ModularCurve.Hecke.diamondGenA M N hMN
            (CohCarrier.unitOfPrimeNotDvd hℓ (fun h => hℓM (dvd_trans h hMN)))) =
        Λ (ModularCurve.rationalDiamondOne p (JOne M) ℓ)) :
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ∣ M * p → ∀ a d : O,
      Λ (ModularCurve.rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩) = algebraMap O K a →
      Λ (ModularCurve.rationalDiamondOne p (JOne M) ℓ) * algebraMap O K d = 1 →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
          LinearMap.charpoly
              ((minimalLevelGaloisRep (M := M) (N := N) (p := p) (hMN := hMN)
                (O := O) hcomm i₀ hconst hpO m₀ hdim).ρ σ) =
            Polynomial.X ^ 2 - Polynomial.C (d * a) * Polynomial.X +
              Polynomial.C (d * (ℓ : O)) := by
  classical
  let : Algebra ℤ_[p] O := i₀.toAlgebra
  have hdimW : Module.finrank K
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) = 2 := by
    rw [ModularCurve.Hecke.finrank_eigenspaceW]
    exact hdim
  let : Module.Finite ℤ_[p] (TateModule p (JOne N)) :=
    ModularCurve.moduleFinite_padicInt_tateModule_jOne N p
  let : Module.Free K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
    Module.Free.of_divisionRing K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀)
  let : Module.Finite K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
    Module.finite_of_finrank_eq_succ (n := 1) hdimW
  let : AddCommGroup (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := inferInstance
  let : Module O (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := inferInstance
  have hι_smul : ∀ (r : ℤ_[p]) (x : TateModule p (JOne N)),
      tateEmbedAdd N p K (r • x) =
        algebraMap ℤ_[p] O r • tateEmbedAdd N p K x := by
    intro r x
    rw [minimalLevel_iota_smul M N p O i₀ hconst r x]
    rw [← IsScalarTower.algebraMap_smul K (algebraMap ℤ_[p] O r)
      (tateEmbedAdd N p K x)]
    congr 1
  have hspan : Submodule.span K (Set.range (tateEmbedAdd N p K)) = ⊤ :=
    span_tateEmbedAdd_eq_top (N := N) (p := p) (K := K)
  let : Submodule.IsLattice K (minimalLevelVO M N p hMN O m₀) :=
    ModularCurve.AlternateRankTwo.periodLattice_isLattice (R := ℤ_[p])
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)
      hι_smul hspan
  have hfinrankO : Module.finrank O (minimalLevelVO M N p hMN O m₀) = 2 := by
    change Module.finrank O (ModularCurve.AlternateRankTwo.periodLattice (O := O)
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K)) = 2
    rw [ModularCurve.AlternateRankTwo.periodLattice_finrank (R := ℤ_[p])
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) (tateEmbedAdd N p K) hι_smul hspan]
    exact hdimW
  intro ℓ hℓ hℓMp a d ha hd A hA σ hσ
  have hℓM : ¬ ℓ ∣ M := fun h => hℓMp (dvd_trans h (Nat.dvd_mul_right M p))
  let hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
  let u : (ZMod N)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓN
  have hu : (u : ZMod N) = (ℓ : ZMod N) := unitOfPrimeNotDvd_cast N hℓ hℓN
  have hdia_eq : m₀ (ModularCurve.Hecke.diamondGenA M N hMN u) =
      Λ (ModularCurve.rationalDiamondOne p (JOne M) ℓ) :=
    hdia ℓ hℓ hℓM
  have hdK : m₀ (ModularCurve.Hecke.diamondGenA M N hMN u) * algebraMap O K d = 1 := by
    rw [hdia_eq]
    exact hd
  have hq := frobenius_quadratic_on_eigenspace (M := M) (N := N) (p := p) (hMN := hMN) (m₀ := m₀) (hcomm := hcomm) hℓ hℓMp hℓM
    A hA σ hσ u hu (dK := algebraMap O K d) hdK
  have hμ : algebraMap O K d * m₀ (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM) =
      algebraMap O K (d * a) := by
    rw [hhecke ℓ hℓ hℓM, ha, ← map_mul]
  have hℓK : algebraMap ℚ_[p] K (ℓ : ℚ_[p]) = algebraMap O K (ℓ : O) := by
    have hc := hconst ((ℓ : ℕ) : ℤ_[p])
    have hcast : (((ℓ : ℕ) : ℤ_[p]) : ℚ_[p]) = (ℓ : ℚ_[p]) := by simp
    have hi : i₀ ((ℓ : ℕ) : ℤ_[p]) = (ℓ : O) := by rw [map_natCast]
    rw [hcast, hi] at hc
    exact hc
  have hcO : algebraMap O K d * algebraMap ℚ_[p] K (ℓ : ℚ_[p]) =
      algebraMap O K (d * (ℓ : O)) := by
    rw [hℓK, ← map_mul]
  have hqV : ∀ x : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀,
      ModularCurve.Hecke.galoisRepK (K := K) N p σ
          (ModularCurve.Hecke.galoisRepK (K := K) N p σ (x : TateSpace N p K)) -
        (algebraMap O K (d * a)) •
          ModularCurve.Hecke.galoisRepK (K := K) N p σ (x : TateSpace N p K) +
        (algebraMap O K (d * (ℓ : O))) • (x : TateSpace N p K) = 0 := by
    intro x
    simpa only [hμ, hcO] using hq x
  let hWstable : ∀ (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      ∀ (x : TateSpace N p K),
      x ∈ ModularCurve.Hecke.eigenspaceW M N p hMN K m₀ →
        ModularCurve.Hecke.galoisRepK (K := K) N p τ x ∈
          ModularCurve.Hecke.eigenspaceW M N p hMN K m₀ := by
    intro τ _ hx
    exact ModularCurve.Hecke.galois_stable_eigenspaceW M N p hMN hcomm K m₀ τ hx
  let fW : Module.End K (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :=
    ModularCurve.AlternateRankTwo.restrictGaloisW
      (ModularCurve.Hecke.galoisRepK (K := K) N p)
      (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) hWstable σ
  have hqW : ∀ x : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀,
      fW (fW x) - (algebraMap O K (d * a)) • fW x +
        (algebraMap O K (d * (ℓ : O))) • x = 0 := by
    intro x
    apply Subtype.ext
    change ModularCurve.Hecke.galoisRepK (K := K) N p σ
        (ModularCurve.Hecke.galoisRepK (K := K) N p σ (x : TateSpace N p K)) -
      (algebraMap O K (d * a)) •
        ModularCurve.Hecke.galoisRepK (K := K) N p σ (x : TateSpace N p K) +
      (algebraMap O K (d * (ℓ : O))) • (x : TateSpace N p K) = 0
    exact hqV x
  have hdet0 := frobenius_det_on_eigenspace M N p hMN hcomm m₀ hdimW hℓ hℓMp A hA σ hσ
    (dK := algebraMap O K d) hdK
  have hdetK : LinearMap.det fW = algebraMap O K (d * (ℓ : O)) := by
    have h := hdet0
    simpa only [hcO] using h
  let fO : Module.End O (minimalLevelVO M N p hMN O m₀) :=
    minimalLevelRhoO M N p hMN O hcomm m₀ σ
  have hcompat : ∀ x : minimalLevelVO M N p hMN O m₀,
      (fW (x : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :
        ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) =
        (fO x : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := by
    intro x
    rfl
  have hfO : IsUnit fO := by
    change IsUnit (minimalLevelRhoO M N p hMN O hcomm m₀ σ)
    exact (Group.isUnit σ).map (minimalLevelRhoO M N p hMN O hcomm m₀)
  have hcharO := ModularCurve.AlternateRankTwo.charpoly_eq_of_lattice_data
    (O := O) (K := K) (W := ModularCurve.Hecke.eigenspaceW M N p hMN K m₀)
    (VO := minimalLevelVO M N p hMN O m₀)
    (fO := fO) (fW := fW) hcompat hfO hfinrankO (d * a) (d * (ℓ : O)) hqW hdetK
  change LinearMap.charpoly
    ((minimalLevelGaloisRep (M := M) (N := N) (p := p) (hMN := hMN)
      (O := O) hcomm i₀ hconst hpO m₀ hdim).ρ σ) =
    Polynomial.X ^ 2 - Polynomial.C (d * a) * Polynomial.X +
      Polynomial.C (d * (ℓ : O))
  change LinearMap.charpoly fO =
    Polynomial.X ^ 2 - Polynomial.C (d * a) * Polynomial.X +
      Polynomial.C (d * (ℓ : O))
  exact hcharO

private theorem minimalLevelGaloisRep_isUnramifiedAt
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (i₀ : ℤ_[p] →+* O)
    (hconst : ∀ c : ℤ_[p], algebraMap ℚ_[p] K (c : ℚ_[p]) = algebraMap O K (i₀ c))
    (hpO : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (hdim : Module.finrank K ↥(ModularCurve.Hecke.eigenspacePeriod M N hMN K m₀) = 2)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p) :
    (minimalLevelGaloisRep (M := M) (N := N) (p := p) (hMN := hMN)
      (O := O) hcomm i₀ hconst hpO m₀ hdim).IsUnramifiedAt ℓ := by
  classical
  let : Algebra ℤ_[p] O := i₀.toAlgebra
  let : AddCommGroup (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := inferInstance
  let : Module O (ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) := inferInstance
  let : AddCommGroup (minimalLevelVO M N p hMN O m₀) := inferInstance
  let : Module O (minimalLevelVO M N p hMN O m₀) := inferInstance
  intro P hP σ hσ
  have hℓM : ¬ ℓ ∣ M := fun h => hℓMp (dvd_trans h (Nat.dvd_mul_right M p))
  have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
  have hℓNp : ¬ ℓ ∣ N * p := fun h => hℓMp (dvd_trans h (Nat.mul_dvd_mul_right hMN p))
  have hfixT : ∀ x : TateModule p (JOne N),
      TateModule.rep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x = x := fun x =>
    ModularCurve.rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn N p hℓ hℓNp P hP σ hσ x
  have hfixL : ∀ z ∈ ModularCurve.AlternateRankTwo.latticeOf (O := O)
      (tateEmbedAdd N p K),
      ModularCurve.Hecke.galoisRepK (K := K) N p σ z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨x, rfl⟩ := hy
        change ModularCurve.Hecke.galoisRepK (K := K) N p σ (tateEmbedAdd N p K x) =
          tateEmbedAdd N p K x
        rw [tateEmbedAdd_galois (N := N) (p := p) (K := K) σ x, hfixT x]
    | zero => exact map_zero _
    | add y₁ y₂ _ _ ih₁ ih₂ =>
        have hmap := map_add (ModularCurve.Hecke.galoisRepK (K := K) N p σ) y₁ y₂
        exact hmap.trans ((congrArg (fun u =>
          u + ModularCurve.Hecke.galoisRepK (K := K) N p σ y₂) ih₁).trans
          (congrArg (fun u => y₁ + u) ih₂))
    | smul o y _ ih =>
        have hmap := linear_end_smul_of_tower
          (ModularCurve.Hecke.galoisRepK (K := K) N p σ) o y
        exact hmap.trans (congrArg (fun u => o • u) ih)
  change minimalLevelRhoO M N p hMN O hcomm m₀ σ = 1
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  change ModularCurve.Hecke.galoisRepK (K := K) N p σ
    (((v : minimalLevelVO M N p hMN O m₀) :
      ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) : TateSpace N p K) =
    (((v : minimalLevelVO M N p hMN O m₀) :
      ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) : TateSpace N p K)
  exact hfixL _ v.2

private theorem exists_galoisRepAdic_of_minimalLevel
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (i₀ : ℤ_[p] →+* O)
    (hconst : ∀ c : ℤ_[p], algebraMap ℚ_[p] K (c : ℚ_[p]) = algebraMap O K (i₀ c))
    (hpO : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (Λ : ↥(ModularCurve.rationalHeckeAlgebraOne p (JOne M)) →+* K)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (hdim : Module.finrank K ↥(ModularCurve.Hecke.eigenspacePeriod M N hMN K m₀) = 2)
    (hhecke : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m₀ (ModularCurve.Hecke.heckeGenA M N hMN hℓ hℓM) =
        Λ (ModularCurve.rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩))
    (hdia : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      m₀ (ModularCurve.Hecke.diamondGenA M N hMN
            (CohCarrier.unitOfPrimeNotDvd hℓ (fun h => hℓM (dvd_trans h hMN)))) =
        Λ (ModularCurve.rationalDiamondOne p (JOne M) ℓ)) :
    ∃ ρ : GaloisRepAdic O,
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ∣ M * p → ∀ a d : O,
        Λ (ModularCurve.rationalHeckeOne p (JOne M) ⟨ℓ, hℓ⟩) = algebraMap O K a →
        Λ (ModularCurve.rationalDiamondOne p (JOne M) ℓ) * algebraMap O K d = 1 →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
            LinearMap.charpoly (ρ.ρ σ) =
              Polynomial.X ^ 2 - Polynomial.C (d * a) * Polynomial.X +
                Polynomial.C (d * (ℓ : O))) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M * p → ρ.IsUnramifiedAt ℓ) := by
  refine ⟨minimalLevelGaloisRep (M := M) (N := N) (p := p) (hMN := hMN)
    (O := O) hcomm i₀ hconst hpO m₀ hdim, ?_, ?_⟩
  · intro ℓ hℓ hℓMp a d ha hd A hA σ hσ
    exact minimalLevelGaloisRep_charpoly M N p hMN O hcomm i₀ hconst hpO
      Λ m₀ hdim hhecke hdia ℓ hℓ hℓMp a d ha hd A hA σ hσ
  · intro ℓ hℓ hℓMp
    exact minimalLevelGaloisRep_isUnramifiedAt M N p hMN O hcomm i₀ hconst hpO
      m₀ hdim ℓ hℓ hℓMp

end MainAssembly




open Polynomial in
/-- **Frobenius characteristic polynomial and unramifiedness for the `p`-adic
representation attached to a Hecke/diamond character**, via the minimal-level
period-lattice assembly. For every `M > 0`, prime `p`, DVR `O`, fraction field
`K`, embedding `ℤ_[p] → O`, and ring homomorphism
`Λ : rationalHeckeAlgebraOne p (J₁(M)) →+* K` compatible with constants, there is a
`GaloisRepAdic O` whose Frobenius characteristic polynomial at `ℓ ∤ M p` is
`X² - d a X + d ℓ` and which is unramified at all such `ℓ`. -/
theorem exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar
    (M p : ℕ) [NeZero M] [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (i₀ : ℤ_[p] →+* O) (hpO : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    letI := ModularCurve.heckeModuleOneBar M
    ∀ (Λ : ↥(ModularCurve.rationalHeckeAlgebraOne p (ModularCurve.JOne M)) →+* K),
      (∀ c : ℤ_[p],
        Λ (algebraMap ℚ_[p] ↥(ModularCurve.rationalHeckeAlgebraOne p (ModularCurve.JOne M)) (c : ℚ_[p]))
          = algebraMap O K (i₀ c)) →
      ∃ ρ : GaloisRepAdic O,
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ∣ M * p → ∀ a d : O,
          Λ (ModularCurve.rationalHeckeOne p (ModularCurve.JOne M) ⟨ℓ, hℓ⟩) = algebraMap O K a →
          Λ (ModularCurve.rationalDiamondOne p (ModularCurve.JOne M) ℓ) * algebraMap O K d = 1 →
          ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
              LinearMap.charpoly (ρ.ρ σ) = X ^ 2 - C (d * a) * X + C (d * (ℓ : O))) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M * p → ρ.IsUnramifiedAt ℓ) := by
  let := ModularCurve.heckeModuleOneBar M
  intro Λ hΛ
  have hpack := ModularCurve.Hecke.exists_padicAlgebra_of_compatible M p
    (O := O) (K := K) i₀ Λ hΛ
  let hRK : ℚ_[p] →+* K := Classical.choose hpack
  have hspec := Classical.choose_spec hpack
  have hRKinj : Function.Injective hRK := hspec.1
  have hconstant : ∀ c : ℤ_[p], hRK (c : ℚ_[p]) = algebraMap O K (i₀ c) := hspec.2.1
  let : CharZero K := charZero_of_injective_ringHom hRKinj
  let : Algebra ℚ_[p] K := hRK.toAlgebra
  have hscalar : IsScalarTower ℚ ℚ_[p] K := by
    refine ⟨fun r s x => ?_⟩
    rw [Algebra.smul_def (R := ℚ) (A := ℚ_[p]) r s,
      Algebra.smul_def (R := ℚ) (A := K) r (s • x)]
    change hRK (algebraMap ℚ ℚ_[p] r * s) * x =
      algebraMap ℚ K r * (hRK s * x)
    rw [map_mul]
    have hrat : hRK (algebraMap ℚ ℚ_[p] r) = algebraMap ℚ K r := by simp
    rw [hrat]
    ring
  let : IsScalarTower ℚ ℚ_[p] K := hscalar
  have hconst : ∀ c : ℤ_[p], algebraMap ℚ_[p] K (c : ℚ_[p]) = algebraMap O K (i₀ c) := by
    intro c
    change hRK (c : ℚ_[p]) = algebraMap O K (i₀ c)
    exact hconstant c
  have hmin := ModularCurve.Hecke.exists_minimalLevel_KCharacter_of_Λ M p
    (O := O) (K := K) i₀ Λ hΛ
  obtain ⟨M₀, hM₀M, hM₀inst, ε, g, hprim, m₀, hdim, hhecke, hdia⟩ := hmin
  let : NeZero M₀ := hM₀inst
  have hcomm : ModularCurve.HeckeDiamondCommuteBar M₀ :=
    ModularCurve.heckeDiamondCommuteBar M₀
  exact exists_galoisRepAdic_of_minimalLevel M M₀ p hM₀M O hcomm i₀ hconst hpO
    Λ m₀ hdim hhecke hdia

end ModularCurve

/-
Base-change and self-adjointness properties of the similitudes pairing on the
rational Tate module of `J₁(N)`, together with the reducedness/projector
machinery for the good Hecke subalgebra used by the alternate rank-two
assembly.

This is a new construction module for the alternate WP2/WP3 route; no single
pin row carries these statements.
-/
module

public import FLTForHuman.Hecke.WeightTwoMinimalLevelTate
public import FLTForHuman.ModularCurve.TateModuleFiniteness
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.TensorProduct.Pi
public import FLTForHuman.Hecke.WeightTwoComplexify
public import FLTForHuman.ModularCurve.X1.JOneSimilitudePairing

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

attribute [local instance] ModularCurve.heckeModuleOneBar

namespace ModularCurve.Hecke

instance isMulCommutative_goodHeckeSubalgebra (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    IsMulCommutative (goodHeckeSubalgebra M N hMN) :=
  IsMulCommutative.of_comm fun a b => by
    refine s2ImageAlg_injective M N hMN ?_
    calc s2ImageAlg M N hMN (a * b)
        = s2ImageAlg M N hMN a * s2ImageAlg M N hMN b := map_mul (s2ImageAlg M N hMN) a b
      _ = s2ImageAlg M N hMN b * s2ImageAlg M N hMN a := mul_comm _ _
      _ = s2ImageAlg M N hMN (b * a) := (map_mul (s2ImageAlg M N hMN) b a).symm

open scoped IsMulCommutative in
instance commRing_goodHeckeSubalgebra (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    CommRing (goodHeckeSubalgebra M N hMN) := inferInstance

theorem isReduced_goodHeckeSubalgebra (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    IsReduced (goodHeckeSubalgebra M N hMN) := by
  have : IsReduced (goodS2Alg M N hMN) := goodS2Alg_isReduced M N hMN
  exact isReduced_of_injective (s2ImageAlg M N hMN) (s2ImageAlg_injective M N hMN)

theorem isReduced_baseChange_field
    (E : Type*) [Field E] [Algebra ℚ E] [Module.Finite ℚ E]
    (K : Type*) [Field K] [Algebra ℚ K] :
    IsReduced (K ⊗[ℚ] E) := by
  have : Algebra.IsIntegral ℚ E := inferInstance
  have : Algebra.IsSeparable ℚ E := Algebra.IsSeparable.of_integral (F := ℚ) (K := E)
  have : Algebra.FormallyUnramified ℚ E := Algebra.FormallyUnramified.of_isSeparable ℚ E
  have : Algebra.FormallyUnramified K (K ⊗[ℚ] E) := inferInstance
  have : Algebra.EssFiniteType K (K ⊗[ℚ] E) := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[ℚ] E)

theorem exists_eigenProjector_field
    {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsArtinianRing A] [IsReduced A] (χ : A →ₐ[K] K) :
    ∃ e : A, e * e = e ∧ χ e = 1 ∧ ∀ a : A, a * e = χ a • e := by
  classical
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  let I : Ideal A := RingHom.ker χ.toRingHom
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

theorem exists_idempotent_ideal_of_isReduced
    (A : Type*) [CommRing A] [IsArtinianRing A] [IsReduced A] (I : Ideal A) :
    ∃ e : A, e * e = e ∧ I = Ideal.span {e} := by
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  exact ⟨e, he.eq, hI⟩

end ModularCurve.Hecke

namespace ModularCurve

section BilinBaseChange

variable {R K M : Type*} [Field R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]

theorem bilin_baseChange_skew (B : LinearMap.BilinForm R M)
    (hB : ∀ m n : M, B n m = - B m n) (x y : K ⊗[R] M) :
    (LinearMap.BilinForm.baseChange K B) y x = - (LinearMap.BilinForm.baseChange K B) x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul b n =>
      rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        hB m n, neg_smul, mul_comm b a]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply, hy₁, hy₂, neg_add]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, neg_add]

theorem bilin_baseChange_self (B : LinearMap.BilinForm R M)
    (hB : ∀ m : M, B m m = 0) (x : K ⊗[R] M) :
    (LinearMap.BilinForm.baseChange K B) x x = 0 := by
  have hskew : ∀ m n : M, B n m = - B m n := by
    intro m n
    have h := hB (m + n)
    simp only [map_add, LinearMap.add_apply, hB m, hB n, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hskewK := bilin_baseChange_skew (K := K) B hskew
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [LinearMap.BilinForm.baseChange_tmul, hB m]
    simp
  | add x₁ x₂ hx₁ hx₂ =>
    have h := hskewK x₁ x₂
    calc (LinearMap.BilinForm.baseChange K B) (x₁ + x₂) (x₁ + x₂)
        = (LinearMap.BilinForm.baseChange K B) x₁ x₁ + (LinearMap.BilinForm.baseChange K B) x₁ x₂
          + ((LinearMap.BilinForm.baseChange K B) x₂ x₁ + (LinearMap.BilinForm.baseChange K B) x₂ x₂) := by
            simp only [map_add, LinearMap.add_apply]; abel
      _ = 0 := by rw [hx₁, hx₂, h]; abel

theorem bilin_baseChange_selfAdjoint (B : LinearMap.BilinForm R M)
    (f : Module.End R M) (hf : ∀ x y : M, B (f x) y = B x (f y))
    (x y : K ⊗[R] M) :
    (LinearMap.BilinForm.baseChange K B) ((LinearMap.baseChange K f) x) y =
      (LinearMap.BilinForm.baseChange K B) x ((LinearMap.baseChange K f) y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul b n =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hf m n]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

theorem bilin_baseChange_nondegenerate
    [Module.Free R M] [Module.Finite R M]
    (B : LinearMap.BilinForm R M) (hB : B.Nondegenerate) :
    (LinearMap.BilinForm.baseChange K B).Nondegenerate := by
  classical
  let b := Module.Free.chooseBasis R M
  have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
  have : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  have : DecidableEq (Module.Free.ChooseBasisIndex R M) := Classical.decEq _
  have hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have hmat : LinearMap.BilinForm.toMatrix (b.baseChange K) (LinearMap.BilinForm.baseChange K B) =
      (LinearMap.BilinForm.toMatrix b B).map (algebraMap R K) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.baseChange_apply,
      LinearMap.BilinForm.baseChange_tmul, one_mul, Matrix.map_apply]
    rw [Algebra.smul_def, mul_one]
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange K), hmat]
  have hdetK : ((LinearMap.BilinForm.toMatrix b B).map (algebraMap R K)).det ≠ 0 := by
    have h := RingHom.map_det (algebraMap R K) (LinearMap.BilinForm.toMatrix b B)
    rw [show (algebraMap R K).mapMatrix (LinearMap.BilinForm.toMatrix b B) =
        (LinearMap.BilinForm.toMatrix b B).map (algebraMap R K) from rfl] at h
    rw [← h]
    intro h0
    exact hdet ((algebraMap R K).injective (by rw [h0, map_zero]))
  exact hdetK

end BilinBaseChange

end ModularCurve

namespace ModularCurve

section PairingSpecific

variable {N p : ℕ} [NeZero N] [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K]

noncomputable abbrev pairingJOneK (N p : ℕ) [NeZero N] [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ_[p] K] :
    LinearMap.BilinForm K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  LinearMap.BilinForm.baseChange K (pairingJOne N p)

theorem pairingJOne_baseChange_self
    (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    (pairingJOneK N p K) x x = 0 :=
  bilin_baseChange_self (pairingJOne N p) (pairingJOne_self N p) x

theorem pairingJOne_baseChange_nondegenerate :
    ((pairingJOneK N p K)).Nondegenerate := by
  have hfinZ : Module.Finite ℤ_[p] (TateModule p (JOne N)) :=
    moduleFinite_padicInt_tateModule_jOne N p
  have : Module.Finite ℚ_[p] (RationalTateModule p (JOne N)) := inferInstance
  have hB : (pairingJOne N p).Nondegenerate :=
    LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (pairingJOne_nondegenerate N p)
  exact bilin_baseChange_nondegenerate (pairingJOne N p) hB

theorem pairingJOne_baseChange_heckeGenOne_selfAdjoint
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    (x y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    (pairingJOneK N p K)
        (LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩)) x) y =
      (pairingJOneK N p K) x
        (LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩)) y) :=
  bilin_baseChange_selfAdjoint (pairingJOne N p)
    (rationalHeckeRepOne p (JOne N) (heckeGenOne ⟨ℓ, hℓ⟩))
    (pairingJOne_heckeGenOne_selfAdjoint N p hcomm hℓ hℓN) x y

theorem pairingJOne_baseChange_diamondGen_selfAdjoint
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N) (d : ℕ) (hd : d.Coprime N)
    (x y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    (pairingJOneK N p K)
        (LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen d)) x) y =
      (pairingJOneK N p K) x
        (LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen d)) y) :=
  bilin_baseChange_selfAdjoint (pairingJOne N p)
    (rationalHeckeRepOne p (JOne N) (diamondGen d))
    (pairingJOne_diamondGen_selfAdjoint N p hcomm d hd) x y

end PairingSpecific

section BilinSim

variable {R K M : Type*} [Field R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]

theorem bilin_baseChange_mul_apply (f g : Module.End R M) (x : K ⊗[R] M) :
    (LinearMap.baseChange K (f * g)) x =
      (LinearMap.baseChange K f) ((LinearMap.baseChange K g) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

theorem bilin_baseChange_sim (B : LinearMap.BilinForm R M) (f g : Module.End R M) (c : R)
    (h : ∀ m n : M, B (f m) (g n) = c * B m n) (x y : K ⊗[R] M) :
    (LinearMap.BilinForm.baseChange K B) ((LinearMap.baseChange K f) x) ((LinearMap.baseChange K g) y)
      = algebraMap R K c * (LinearMap.BilinForm.baseChange K B) x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul b n =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h m n,
        Algebra.smul_def, map_mul]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂, mul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    rw [mul_add]

end BilinSim

section PairingSim

variable {N p : ℕ} [NeZero N] [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K]

theorem pairingJOne_baseChange_frobenius_similitude
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (x y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    (pairingJOneK N p K)
        (LinearMap.baseChange K (rationalHeckeRepOne p (JOne N) (diamondGen ℓ))
          (LinearMap.baseChange K
            (rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) x))
        (LinearMap.baseChange K
          (rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) y)
      = (algebraMap ℚ_[p] K (ℓ : ℚ_[p])) * (pairingJOneK N p K) x y := by
  let D0 : Module.End ℚ_[p] (RationalTateModule p (JOne N)) :=
    rationalHeckeRepOne p (JOne N) (diamondGen ℓ)
  let F0 : Module.End ℚ_[p] (RationalTateModule p (JOne N)) :=
    rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ
  change (pairingJOneK N p K)
      (LinearMap.baseChange K D0 (LinearMap.baseChange K F0 x))
      (LinearMap.baseChange K F0 y) = _
  have h := bilin_baseChange_sim (K := K) (B := pairingJOne N p) (f := D0 * F0) (g := F0)
    (c := (ℓ : ℚ_[p]))
    (fun m n => pairingJOne_frobenius_similitude N p hcomm hℓ hℓN hℓp A hA σ hσ m n) x y
  have hx : (LinearMap.baseChange K (D0 * F0)) x =
      LinearMap.baseChange K D0 (LinearMap.baseChange K F0 x) :=
    bilin_baseChange_mul_apply D0 F0 x
  rw [hx] at h
  exact h

end PairingSim

end ModularCurve

namespace ModularCurve.Hecke

section GoodActionAlgHom

variable {M N p : ℕ} [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem baseChange_goodPsiAlg_algebraMap (r : ℚ) :
    LinearMap.baseChange K (goodPsiAlg N p
      (algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r)) =
      algebraMap ℚ (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) r := by
  refine Eq.trans (b := LinearMap.baseChange K (algebraMap ℚ
      (Module.End ℚ_[p] (RationalTateModule p (JOne N))) r)) ?_ ?_
  · exact congrArg (fun f => LinearMap.baseChange K f) ((goodPsiAlg N p).commutes r)
  · rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p]
      (Module.End ℚ_[p] (RationalTateModule p (JOne N))) r]
    exact ((Module.End.baseChangeHom ℚ_[p] K (RationalTateModule p (JOne N))).commutes
      (algebraMap ℚ ℚ_[p] r)).trans (IsScalarTower.algebraMap_apply ℚ ℚ_[p]
        (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) r).symm

noncomputable def goodActionK_algHom :
    goodHeckeSubalgebra M N hMN →ₐ[ℚ]
      Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  ((Module.End.baseChangeHom ℚ_[p] K (RationalTateModule p (JOne N))).restrictScalars ℚ).comp
    ((goodPsiAlg N p).comp (Subalgebra.val (goodHeckeSubalgebra M N hMN)))

theorem goodActionK_algHom_apply (a : goodHeckeSubalgebra M N hMN) :
    goodActionK_algHom hMN (K := K) a = goodActionK M N p hMN a := rfl

noncomputable def actionKAlgHom :
    K ⊗[ℚ] goodHeckeSubalgebra M N hMN →ₐ[K]
      Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (goodActionK_algHom hMN (K := K))
    (fun c a => Algebra.commutes c (goodActionK_algHom hMN (K := K) a))

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem actionKAlgHom_tmul (c : K) (a : goodHeckeSubalgebra M N hMN) :
    ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K) (c ⊗ₜ[ℚ] a) =
      c • goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) a :=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId K
      (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))))
    (goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K))
    (fun c a => Algebra.commutes c
      (goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) a)) c a).trans
    (Algebra.smul_def c
      (goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) a)).symm

end GoodActionAlgHom

end ModularCurve.Hecke

namespace ModularCurve

section SelfAdjointOp

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def SelfAdjointOp (B : LinearMap.BilinForm K V) (f : Module.End K V) : Prop :=
  ∀ x y : V, B (f x) y = B x (f y)

theorem selfAdjointOp_add (B : LinearMap.BilinForm K V) {f g : Module.End K V}
    (hf : SelfAdjointOp B f) (hg : SelfAdjointOp B g) :
    SelfAdjointOp B (f + g) := by
  intro x y
  have hf' := hf x y
  have hg' := hg x y
  change B (f x + g x) y = B x (f y + g y)
  rw [map_add B (f x) (g x), LinearMap.add_apply, map_add (B x) (f y) (g y), hf', hg']

theorem selfAdjointOp_mul (B : LinearMap.BilinForm K V) {f g : Module.End K V}
    (hfg : f * g = g * f) (hf : SelfAdjointOp B f) (hg : SelfAdjointOp B g) :
    SelfAdjointOp B (f * g) := by
  intro x y
  have hgy : f (g y) = g (f y) := congrArg (fun T : Module.End K V => T y) hfg
  calc B ((f * g) x) y = B (f (g x)) y := rfl
    _ = B (g x) (f y) := hf (g x) y
    _ = B x (g (f y)) := hg x (f y)
    _ = B x (f (g y)) := by rw [hgy]

theorem selfAdjointOp_smul (B : LinearMap.BilinForm K V) (c : K) {f : Module.End K V}
    (hf : SelfAdjointOp B f) : SelfAdjointOp B (c • f) := by
  intro x y
  have hf' := hf x y
  change B (c • f x) y = B x (c • f y)
  rw [map_smul, LinearMap.smul_apply, map_smul, hf']

theorem selfAdjointOp_algebraMap [Algebra ℚ K] [Module ℚ V] [IsScalarTower ℚ K V]
    [SMulCommClass K ℚ V] (B : LinearMap.BilinForm K V) (r : ℚ) :
    SelfAdjointOp B (algebraMap ℚ (Module.End K V) r) := by
  intro x y
  have hx : (algebraMap ℚ (Module.End K V) r) x = r • x := by
    rw [IsScalarTower.algebraMap_apply ℚ K (Module.End K V) r, Module.algebraMap_end_apply]
    exact IsScalarTower.algebraMap_smul K r x
  have hy : (algebraMap ℚ (Module.End K V) r) y = r • y := by
    rw [IsScalarTower.algebraMap_apply ℚ K (Module.End K V) r, Module.algebraMap_end_apply]
    exact IsScalarTower.algebraMap_smul K r y
  rw [hx, hy]
  rw [← IsScalarTower.algebraMap_smul K r x, ← IsScalarTower.algebraMap_smul K r y]
  rw [map_smul, LinearMap.smul_apply, map_smul]

end SelfAdjointOp

section GoodPsiSelfAdjoint

variable {M N p : ℕ} [NeZero M] [NeZero N] [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]

def GoodSelfAdjoint (N p : ℕ) [NeZero N] [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (z : Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)) : Prop :=
  SelfAdjointOp (pairingJOneK N p K)
    (LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z))

theorem goodSelfAdjoint_add {z₁ z₂ : Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)}
    (h₁ : GoodSelfAdjoint N p K z₁) (h₂ : GoodSelfAdjoint N p K z₂) :
    GoodSelfAdjoint N p K (z₁ + z₂) := by
  have hF : LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p (z₁ + z₂)) =
      LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₁) +
        LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₂) := by
    rw [map_add (ModularCurve.Hecke.goodPsiAlg N p) z₁ z₂]
    exact LinearMap.baseChange_add (R := ℚ_[p]) (A := K)
      (M := RationalTateModule p (JOne N)) (N := RationalTateModule p (JOne N))
      (f := ModularCurve.Hecke.goodPsiAlg N p z₁)
      (g := ModularCurve.Hecke.goodPsiAlg N p z₂)
  rw [GoodSelfAdjoint, hF]
  exact selfAdjointOp_add _ h₁ h₂

theorem goodSelfAdjoint_mul (hMN : N ∣ M)
    {z₁ z₂ : Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)}
    (hz₁ : z₁ ∈ ModularCurve.Hecke.goodHeckeSubalgebra M N hMN)
    (hz₂ : z₂ ∈ ModularCurve.Hecke.goodHeckeSubalgebra M N hMN)
    (h₁ : GoodSelfAdjoint N p K z₁) (h₂ : GoodSelfAdjoint N p K z₂) :
    GoodSelfAdjoint N p K (z₁ * z₂) := by
  have hmul : LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p (z₁ * z₂)) =
      LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₁) *
        LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₂) := by
    rw [map_mul (ModularCurve.Hecke.goodPsiAlg N p) z₁ z₂]
    exact LinearMap.baseChange_mul (R := ℚ_[p]) (A := K)
      (M := RationalTateModule p (JOne N))
      (f := ModularCurve.Hecke.goodPsiAlg N p z₁)
      (g := ModularCurve.Hecke.goodPsiAlg N p z₂)
  have hcommz : z₁ * z₂ = z₂ * z₁ := by
    let a₁ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN := ⟨z₁, hz₁⟩
    let a₂ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN := ⟨z₂, hz₂⟩
    exact congrArg Subtype.val (mul_comm a₁ a₂)
  have hcommF : LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₁) *
      LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₂) =
      LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₂) *
        LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z₁) := by
    have hm₁ := LinearMap.baseChange_mul (R := ℚ_[p]) (A := K)
      (M := RationalTateModule p (JOne N))
      (f := ModularCurve.Hecke.goodPsiAlg N p z₁)
      (g := ModularCurve.Hecke.goodPsiAlg N p z₂)
    have hm₂ := LinearMap.baseChange_mul (R := ℚ_[p]) (A := K)
      (M := RationalTateModule p (JOne N))
      (f := ModularCurve.Hecke.goodPsiAlg N p z₂)
      (g := ModularCurve.Hecke.goodPsiAlg N p z₁)
    have hmap1 : ModularCurve.Hecke.goodPsiAlg N p z₁ * ModularCurve.Hecke.goodPsiAlg N p z₂ =
        ModularCurve.Hecke.goodPsiAlg N p (z₁ * z₂) := (map_mul _ _ _).symm
    have hmap2 : ModularCurve.Hecke.goodPsiAlg N p z₂ * ModularCurve.Hecke.goodPsiAlg N p z₁ =
        ModularCurve.Hecke.goodPsiAlg N p (z₂ * z₁) := (map_mul _ _ _).symm
    have hc1 := congrArg (LinearMap.baseChange K) hmap1
    have hc2 := congrArg (LinearMap.baseChange K) hmap2
    have hcz := congrArg (LinearMap.baseChange K)
      (show ModularCurve.Hecke.goodPsiAlg N p (z₁ * z₂) =
        ModularCurve.Hecke.goodPsiAlg N p (z₂ * z₁) from congrArg _ hcommz)
    exact hm₁.symm.trans (hc1.trans (hcz.trans (hc2.symm.trans hm₂)))
  exact Eq.mp (congrArg (fun f => SelfAdjointOp (pairingJOneK N p K) f) hmul).symm
    (selfAdjointOp_mul (pairingJOneK N p K) hcommF h₁ h₂)

omit [NeZero M] in
theorem goodSelfAdjoint_heckeTLambda
    (hMN : N ∣ M) (hcomm : ModularCurve.HeckeDiamondCommuteBar N) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ M) :
    GoodSelfAdjoint N p K
      (LinearMap.baseChange ℚ (ModularCurve.Hecke.heckeTLambda N hℓ
        (fun hℓN => hℓM (dvd_trans hℓN hMN)))) := by
  have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
  rw [GoodSelfAdjoint, ModularCurve.Hecke.goodPsiAlg_heckeTLambda N p hcomm hℓ hℓN]
  exact pairingJOne_baseChange_heckeGenOne_selfAdjoint hcomm hℓ hℓN

theorem goodSelfAdjoint_diamondLambda
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N) (u : (ZMod N)ˣ) :
    GoodSelfAdjoint N p K
      (LinearMap.baseChange ℚ (ModularCurve.Hecke.diamondLambda N u)) := by
  rw [GoodSelfAdjoint, ModularCurve.Hecke.goodPsiAlg_diamondLambda N p hcomm u]
  exact pairingJOne_baseChange_diamondGen_selfAdjoint hcomm ((u : ZMod N).val)
    (ZMod.val_coe_unit_coprime u)

theorem goodSelfAdjoint_algebraMap (r : ℚ) :
    GoodSelfAdjoint N p K
      (algebraMap ℚ (Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)) r) := by
  have hpsi := ModularCurve.Hecke.baseChange_goodPsiAlg_algebraMap (N := N) (p := p) (K := K) r
  rw [GoodSelfAdjoint, hpsi]
  exact selfAdjointOp_algebraMap _ r

theorem pairingJOne_baseChange_goodPsiAlg_selfAdjoint
    (hMN : N ∣ M) (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (z : Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N))
    (hz : z ∈ ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    ∀ x y : K ⊗[ℚ_[p]] RationalTateModule p (JOne N),
      pairingJOneK N p K
        (LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z) x) y =
      pairingJOneK N p K x
        (LinearMap.baseChange K (ModularCurve.Hecke.goodPsiAlg N p z) y) := by
  have h : GoodSelfAdjoint N p K z := by
    refine Algebra.adjoin_induction (p := fun z _ => GoodSelfAdjoint N p K z)
      ?_ ?_ ?_ ?_ hz
    · intro z hz
      rcases hz with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨u, rfl⟩
      · exact goodSelfAdjoint_heckeTLambda hMN hcomm hℓ hℓM
      · exact goodSelfAdjoint_diamondLambda hcomm u
    · intro r
      exact goodSelfAdjoint_algebraMap (N := N) (p := p) (K := K) r
    · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂
      exact goodSelfAdjoint_add ih₁ ih₂
    · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂
      exact goodSelfAdjoint_mul hMN hz₁ hz₂ ih₁ ih₂
  exact h


theorem pairingJOne_baseChange_actionK_selfAdjoint
    (hMN : N ∣ M) (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (z : K ⊗[ℚ] ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    SelfAdjointOp (pairingJOneK N p K)
      (ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
      rw [ModularCurve.Hecke.actionKAlgHom_tmul]
      exact selfAdjointOp_smul _ c
        (pairingJOne_baseChange_goodPsiAlg_selfAdjoint hMN hcomm
          (a : Module.End ℚ (ModularCurve.Hecke.QPeriodLatticeOfBot N)) a.2)
  | add z₁ z₂ h₁ h₂ =>
      have hAdd : ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K) (z₁ + z₂) =
          ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K) z₁ +
            ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K) z₂ := map_add _ _ _
      exact Eq.mp (congrArg (fun f => SelfAdjointOp (pairingJOneK N p K) f) hAdd).symm
        (selfAdjointOp_add _ h₁ h₂)

end GoodPsiSelfAdjoint

end ModularCurve

/-
`p`-adic period-lattice transfer and Galois stability of the minimal-level
eigenspace for the alternate WP2/WP3 route.

Starting from a minimal-level character `m₀` of `goodHeckeSubalgebra M M₀ hMN`
with two-dimensional period-lattice eigenspace, this module:

* identifies `K ⊗[ℤ] Λ_per(M₀)` with the `K`-base change of the rational Tate
  module (`periodTateEquivK`);
* defines the corresponding eigenspace `eigenspaceW` and proves its `K`-dimension
  equals that of `eigenspacePeriod`;
* characterizes `eigenspaceW` as the joint eigenspace of the good Hecke
  operators `goodActionK` on the rational Tate module;
* transports the rational Galois action to `K` and proves that the eigenspace is
  Galois-stable.

This is part of the alternate WP2/WP3 route; no single pin row carries these
statements.
-/
module

public import FLTForHuman.ModularCurve.X1.JOnePeriodDictionary
public import FLTForHuman.Hecke.WeightTwoGoodCharacter

@[expose] public section

set_option autoImplicit false

noncomputable section

open Classical
open scoped TensorProduct

namespace ModularCurve.Hecke

attribute [local instance] ModularCurve.heckeModuleOneBar

noncomputable abbrev cancelIntegralRationalBaseChange (N : ℕ) [NeZero N] (K : Type*)
    [Field K] [Algebra ℚ K] :
    K ⊗[ℚ] QPeriodLatticeOfBot N ≃ₗ[K] K ⊗[ℤ] PeriodLatticeOfBot N :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ K K (PeriodLatticeOfBot N)

noncomputable abbrev cancelRationalPadicBaseChange (N p : ℕ) [NeZero N] [Fact p.Prime] (K : Type*)
    [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K] :
    K ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ] QPeriodLatticeOfBot N) ≃ₗ[K]
      K ⊗[ℚ] QPeriodLatticeOfBot N :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℚ_[p] K K (QPeriodLatticeOfBot N)

/-- The `K`-linear period-lattice/Tate-module comparison. -/
noncomputable def periodTateEquivK (N p : ℕ) [NeZero N] [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K] :
    K ⊗[ℤ] PeriodLatticeOfBot N ≃ₗ[K]
      K ⊗[ℚ_[p]] RationalTateModule p (JOne N) :=
  (cancelIntegralRationalBaseChange N K).symm.trans
    ((cancelRationalPadicBaseChange N p K).symm.trans
      (((ModularCurve.PeriodDictionary.periodTateEquiv N p).baseChange ℚ_[p] K).symm))

/-- The minimal-level eigenspace on the `K`-base change of the rational Tate
module of `J₁(M₀)`. -/
noncomputable def eigenspaceW (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K) :
    Submodule K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  (eigenspacePeriod M N hMN K m₀).map (periodTateEquivK N p).toLinearMap

theorem finrank_eigenspaceW (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K) :
    Module.finrank K ↥(eigenspaceW M N p hMN K m₀) =
      Module.finrank K ↥(eigenspacePeriod M N hMN K m₀) := by
  unfold eigenspaceW
  have h := ((periodTateEquivK N p).submoduleMap
    (eigenspacePeriod M N hMN K m₀)).finrank_eq
  simpa only [Submodule.map_coe] using h.symm

/-- The action of the good Hecke algebra on the `K`-base change of the rational
Tate module. -/
noncomputable def goodActionK (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K]
    (a : goodHeckeSubalgebra M N hMN) :
    Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  LinearMap.baseChange K (goodPsiAlg N p (a : Module.End ℚ (QPeriodLatticeOfBot N)))

/-- The rational Galois action transported to `K`. -/
noncomputable def galoisRepK (N p : ℕ) [NeZero N] [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  (Module.End.baseChangeHom ℚ_[p] K (RationalTateModule p (JOne N))).toMonoidHom.comp
    (rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))

theorem galoisRepK_apply (N p : ℕ) [NeZero N] [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    galoisRepK N p σ v =
      LinearMap.baseChange K
        (rationalGaloisRep p (JOne N)
          (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) v := by
  rfl

/-- `goodPsiAlg` sends the good Hecke subalgebra at `(M, N)` into the rational
Hecke algebra at level `N`. -/
theorem goodPsiAlg_mem_rationalHeckeAlgebraOne_of_mem
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    {a : Module.End ℚ (QPeriodLatticeOfBot N)}
    (ha : a ∈ goodHeckeSubalgebra M N hMN) :
    goodPsiAlg N p a ∈ rationalHeckeAlgebraOne p (JOne N) := by
  classical
  refine Algebra.adjoin_induction
    (p := fun x _ => goodPsiAlg N p x ∈ rationalHeckeAlgebraOne p (JOne N))
    ?_ ?_ ?_ ?_ ha
  · intro x hx
    rcases hx with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨u, rfl⟩
    · have hℓN : ¬ ℓ ∣ N := fun h => hℓM (dvd_trans h hMN)
      change goodPsiAlg N p
          (LinearMap.baseChange ℚ (ModularCurve.Hecke.heckeTLambda N hℓ hℓN)) ∈
            rationalHeckeAlgebraOne p (JOne N)
      rw [goodPsiAlg_heckeTLambda N p hcomm hℓ hℓN]
      exact rationalHeckeRepOne_mem_rationalHeckeAlgebraOne p (JOne N) _
    · change goodPsiAlg N p
          (LinearMap.baseChange ℚ (ModularCurve.Hecke.diamondLambda N u)) ∈
            rationalHeckeAlgebraOne p (JOne N)
      rw [goodPsiAlg_diamondLambda N p hcomm u]
      exact rationalHeckeRepOne_mem_rationalHeckeAlgebraOne p (JOne N) _
  · intro r
    rw [(goodPsiAlg N p).commutes r]
    exact (rationalHeckeAlgebraOne p (JOne N)).algebraMap_mem r
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

/-- The rational Galois action commutes with every rational Hecke operator on
`J₁(N)`. -/
theorem rationalGaloisRep_comm_rationalHeckeAlgebraOne
    (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (b : ↥(rationalHeckeAlgebraOne p (JOne N))) :
    rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ *
        (b : Module.End ℚ_[p] (RationalTateModule p (JOne N))) =
      (b : Module.End ℚ_[p] (RationalTateModule p (JOne N))) *
        rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ := by
  classical
  refine Algebra.adjoin_induction
    (p := fun x _ =>
      rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * x =
        x * rationalGaloisRep p (JOne N)
          (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ)
    ?_ ?_ ?_ ?_ b.2
  · intro x hx
    rcases hx with ⟨t, rfl⟩
    have hTate : TateModule.rep p (JOne N)
          (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ *
          TateModule.rep p (JOne N) HeckeAlgOne t =
        TateModule.rep p (JOne N) HeckeAlgOne t *
          TateModule.rep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ := by
      apply LinearMap.ext
      intro x
      exact rep_tateModule_jOne_comm N p hcomm σ t x
    have hbc := congrArg
      (LinearMap.baseChange ℚ_[p] : Module.End ℤ_[p] (TateModule p (JOne N)) →
        Module.End ℚ_[p] (RationalTateModule p (JOne N))) hTate
    calc
      rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ *
          rationalHeckeRepOne p (JOne N) t =
        LinearMap.baseChange ℚ_[p]
            (TateModule.rep p (JOne N)
              (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) *
          LinearMap.baseChange ℚ_[p] (TateModule.rep p (JOne N) HeckeAlgOne t) := rfl
      _ = LinearMap.baseChange ℚ_[p]
            (TateModule.rep p (JOne N)
              (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ *
              TateModule.rep p (JOne N) HeckeAlgOne t) :=
            (LinearMap.baseChange_mul
              (R := ℤ_[p]) (A := ℚ_[p]) (M := TateModule p (JOne N))
              (TateModule.rep p (JOne N)
                (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ)
              (TateModule.rep p (JOne N) HeckeAlgOne t)).symm
      _ = LinearMap.baseChange ℚ_[p]
            (TateModule.rep p (JOne N) HeckeAlgOne t *
              TateModule.rep p (JOne N)
                (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) :=
            congrArg (LinearMap.baseChange ℚ_[p]) hTate
      _ = rationalHeckeRepOne p (JOne N) t *
          rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ :=
            (LinearMap.baseChange_mul
              (R := ℤ_[p]) (A := ℚ_[p]) (M := TateModule p (JOne N))
              (TateModule.rep p (JOne N) HeckeAlgOne t)
              (TateModule.rep p (JOne N)
                (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ))
  · intro r
    exact (Algebra.commutes r
      (rationalGaloisRep p (JOne N)
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ)).symm
  · intro x y _ _ hx hy
    calc
      rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ *
          (x + y) =
        rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * x +
          rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * y := mul_add _ _ _
      _ = x * rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ +
          y * rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ := by
            calc
              rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * x +
                  rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * y =
                  x * rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ +
                  rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * y :=
                congrArg (fun z => z +
                  rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * y) hx
              _ = x * rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ +
                  y * rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ :=
                congrArg (fun z =>
                  x * rationalGaloisRep p (JOne N)
                    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ + z) hy
      _ = (x + y) * rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ := (add_mul _ _ _).symm
  · intro x y _ _ hx hy
    calc
      rationalGaloisRep p (JOne N) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ *
          (x * y) =
        (rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * x) * y :=
          (mul_assoc _ _ _).symm
      _ = (x * rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) * y :=
          congrArg (fun z => z * y) hx
      _ = x * (rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ * y) :=
          mul_assoc _ _ _
      _ = x * (y * rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) :=
          congrArg (fun z => x * z) hy
      _ = (x * y) * rationalGaloisRep p (JOne N)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ :=
          mul_assoc _ _ _

private theorem periodTateEquiv_goodPsiAlg (N p : ℕ) [NeZero N] [Fact p.Prime]
    (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (x : RationalTateModule p (JOne N)) :
    ModularCurve.PeriodDictionary.periodTateEquiv N p (goodPsiAlg N p a x) =
      LinearMap.baseChange ℚ_[p] a
        (ModularCurve.PeriodDictionary.periodTateEquiv N p x) := by
  simp only [goodPsiAlg, LinearEquiv.conjAlgEquiv, AlgHom.comp_apply,
    Module.End.baseChangeHom, AlgHom.ofLinearMap]
  change ModularCurve.PeriodDictionary.periodTateEquiv N p
      ((ModularCurve.PeriodDictionary.periodTateEquiv N p).symm
        (LinearMap.baseChange ℚ_[p] a
          (ModularCurve.PeriodDictionary.periodTateEquiv N p x))) = _
  exact LinearEquiv.apply_symm_apply _ _

private theorem baseChange_naturality_equiv
    {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (f : Module.End R M) (g : Module.End R N)
    (h : ∀ x, e (f x) = g (e x)) (z : A ⊗[R] M) :
    e.baseChange R A M N (LinearMap.baseChange A f z) =
      LinearMap.baseChange A g (e.baseChange R A M N z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
      simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable abbrev tateBaseChange (N p : ℕ) [NeZero N] [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K] :
    K ⊗[ℚ_[p]] RationalTateModule p (JOne N) ≃ₗ[K]
      K ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ] QPeriodLatticeOfBot N) :=
  (ModularCurve.PeriodDictionary.periodTateEquiv N p).baseChange ℚ_[p] K

private theorem periodTateEquivK_cancel (N p : ℕ) [NeZero N] [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (y : K ⊗[ℚ] QPeriodLatticeOfBot N) :
    periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) =
      (tateBaseChange N p (K := K)).symm ((cancelRationalPadicBaseChange N p K).symm y) := by
  simp only [periodTateEquivK, tateBaseChange, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

private theorem goodActionK_periodTateEquivK_cancel
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (a : goodHeckeSubalgebra M N hMN) (y : K ⊗[ℚ] QPeriodLatticeOfBot N) :
    goodActionK M N p hMN a (periodTateEquivK N p (cancelIntegralRationalBaseChange N K y)) =
      periodTateEquivK N p (cancelIntegralRationalBaseChange N K
        (LinearMap.baseChange K (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) := by
  classical
  let eT := tateBaseChange N p (K := K)
  let c := cancelRationalPadicBaseChange N p K
  have hcancel : ∀ z : K ⊗[ℚ] QPeriodLatticeOfBot N,
      periodTateEquivK N p (cancelIntegralRationalBaseChange N K z) = eT.symm (c.symm z) :=
    fun z => periodTateEquivK_cancel N p z
  have haux : LinearMap.baseChange K (goodPsiAlg N p
        (a : Module.End ℚ (QPeriodLatticeOfBot N))) (eT.symm (c.symm y)) =
      eT.symm (c.symm (LinearMap.baseChange K
        (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) := by
    apply eT.injective
    have hnat : eT (LinearMap.baseChange K (goodPsiAlg N p
          (a : Module.End ℚ (QPeriodLatticeOfBot N))) (eT.symm (c.symm y))) =
        LinearMap.baseChange K (LinearMap.baseChange ℚ_[p]
          (a : Module.End ℚ (QPeriodLatticeOfBot N))) (c.symm y) := by
      have h := baseChange_naturality_equiv (A := K)
        (ModularCurve.PeriodDictionary.periodTateEquiv N p)
        (goodPsiAlg N p (a : Module.End ℚ (QPeriodLatticeOfBot N)))
        (LinearMap.baseChange ℚ_[p] (a : Module.End ℚ (QPeriodLatticeOfBot N)))
        (periodTateEquiv_goodPsiAlg N p
          (a : Module.End ℚ (QPeriodLatticeOfBot N))) (eT.symm (c.symm y))
      simpa [eT, tateBaseChange] using h
    have hbb : LinearMap.baseChange K (LinearMap.baseChange ℚ_[p]
          (a : Module.End ℚ (QPeriodLatticeOfBot N))) (c.symm y) =
        c.symm (LinearMap.baseChange K
          (a : Module.End ℚ (QPeriodLatticeOfBot N)) y) := by
      have h := LinearMap.baseChange_baseChange (R := ℚ) (A := ℚ_[p]) (B := K)
        (M := QPeriodLatticeOfBot N) (N := QPeriodLatticeOfBot N)
        (f := (a : Module.End ℚ (QPeriodLatticeOfBot N)))
      have h' := congrArg (fun T => T (c.symm y)) h
      simpa [c, cancelRationalPadicBaseChange, LinearMap.comp_apply] using h'
    calc
      eT (LinearMap.baseChange K (goodPsiAlg N p
          (a : Module.End ℚ (QPeriodLatticeOfBot N))) (eT.symm (c.symm y))) =
          c.symm (LinearMap.baseChange K
            (a : Module.End ℚ (QPeriodLatticeOfBot N)) y) := hnat.trans hbb
      _ = eT (eT.symm (c.symm (LinearMap.baseChange K
            (a : Module.End ℚ (QPeriodLatticeOfBot N)) y))) :=
          (eT.apply_symm_apply _).symm
  calc
    goodActionK M N p hMN a (periodTateEquivK N p (cancelIntegralRationalBaseChange N K y)) =
        goodActionK M N p hMN a (eT.symm (c.symm y)) :=
      congrArg (goodActionK M N p hMN a) (hcancel y)
    _ = LinearMap.baseChange K (goodPsiAlg N p
          (a : Module.End ℚ (QPeriodLatticeOfBot N))) (eT.symm (c.symm y)) := rfl
    _ = eT.symm (c.symm (LinearMap.baseChange K
          (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) := haux
    _ = periodTateEquivK N p (cancelIntegralRationalBaseChange N K
          (LinearMap.baseChange K
            (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) :=
      (hcancel (LinearMap.baseChange K
        (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)).symm

private theorem eigenspaceW_scalar_step
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (a : goodHeckeSubalgebra M N hMN)
    (y : K ⊗[ℚ] QPeriodLatticeOfBot N)
    (hy : y ∈ eigenspaceOf (QPeriodLatticeOfBot N)
      (goodHeckeSubalgebra M N hMN) K m₀) :
    goodActionK M N p hMN a (periodTateEquivK N p (cancelIntegralRationalBaseChange N K y)) =
      m₀ a • periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) := by
  have hy' := (mem_eigenspaceOf_iff (V := QPeriodLatticeOfBot N)
    (goodHeckeSubalgebra M N hMN) (L := K) m₀ y).mp hy a
  calc
    goodActionK M N p hMN a (periodTateEquivK N p (cancelIntegralRationalBaseChange N K y)) =
        periodTateEquivK N p (cancelIntegralRationalBaseChange N K
          (LinearMap.baseChange K
            (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) :=
      goodActionK_periodTateEquivK_cancel M N p hMN a y
    _ = periodTateEquivK N p (cancelIntegralRationalBaseChange N K (m₀ a • y)) :=
      congrArg (fun z => periodTateEquivK N p (cancelIntegralRationalBaseChange N K z)) hy'
    _ = m₀ a • periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) := by
      calc
        periodTateEquivK N p (cancelIntegralRationalBaseChange N K (m₀ a • y)) =
            periodTateEquivK N p (m₀ a • cancelIntegralRationalBaseChange N K y) :=
          congrArg (periodTateEquivK N p)
            (map_smul (cancelIntegralRationalBaseChange N K) (m₀ a) y)
        _ = m₀ a • periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) :=
          map_smul (periodTateEquivK N p) (m₀ a) (cancelIntegralRationalBaseChange N K y)

private theorem eigenspaceOf_mem_of_scalar
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
    (y : K ⊗[ℚ] QPeriodLatticeOfBot N)
    (hv_eq : periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) = v)
    (hscalar : ∀ a : goodHeckeSubalgebra M N hMN,
      goodActionK M N p hMN a v = m₀ a • v) :
    y ∈ eigenspaceOf (QPeriodLatticeOfBot N)
      (goodHeckeSubalgebra M N hMN) K m₀ := by
  rw [mem_eigenspaceOf_iff]
  intro a
  have hE : periodTateEquivK N p (cancelIntegralRationalBaseChange N K
      (LinearMap.baseChange K
        (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) =
      periodTateEquivK N p (cancelIntegralRationalBaseChange N K (m₀ a • y)) := by
    calc
      periodTateEquivK N p (cancelIntegralRationalBaseChange N K
          (LinearMap.baseChange K
            (a : Module.End ℚ (QPeriodLatticeOfBot N)) y)) =
          goodActionK M N p hMN a
            (periodTateEquivK N p (cancelIntegralRationalBaseChange N K y)) :=
        (goodActionK_periodTateEquivK_cancel M N p hMN a y).symm
      _ = goodActionK M N p hMN a v :=
        congrArg (goodActionK M N p hMN a) hv_eq
      _ = m₀ a • v := hscalar a
      _ = m₀ a • periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) :=
        congrArg (fun z => m₀ a • z) hv_eq.symm
      _ = periodTateEquivK N p (cancelIntegralRationalBaseChange N K (m₀ a • y)) := by
        calc
          m₀ a • periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) =
              periodTateEquivK N p (m₀ a • cancelIntegralRationalBaseChange N K y) :=
            (map_smul (periodTateEquivK N p) (m₀ a) (cancelIntegralRationalBaseChange N K y)).symm
          _ = periodTateEquivK N p (cancelIntegralRationalBaseChange N K (m₀ a • y)) :=
            congrArg (periodTateEquivK N p)
              (map_smul (cancelIntegralRationalBaseChange N K) (m₀ a) y).symm
  exact (cancelIntegralRationalBaseChange N K).injective ((periodTateEquivK N p).injective hE)

private theorem mem_eigenspaceW_forward
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
    (hv : v ∈ eigenspaceW M N p hMN K m₀) :
    ∀ a : goodHeckeSubalgebra M N hMN,
      goodActionK M N p hMN a v = m₀ a • v := by
  intro a
  rcases Submodule.mem_map.mp hv with ⟨w, hw, hEw⟩
  rcases Submodule.mem_map.mp hw with ⟨y, hy, hcy⟩
  have hstep := eigenspaceW_scalar_step M N p hMN K m₀ a y hy
  have hv_eq : v = periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) := by
    calc
      v = periodTateEquivK N p w := hEw.symm
      _ = periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) :=
        congrArg (periodTateEquivK N p) hcy.symm
  calc
    goodActionK M N p hMN a v =
        goodActionK M N p hMN a
          (periodTateEquivK N p (cancelIntegralRationalBaseChange N K y)) :=
      congrArg (goodActionK M N p hMN a) hv_eq
    _ = m₀ a • periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) := hstep
    _ = m₀ a • v := congrArg (fun z => m₀ a • z) hv_eq.symm

private theorem mem_eigenspaceW_backward
    (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
    (hscalar : ∀ a : goodHeckeSubalgebra M N hMN,
      goodActionK M N p hMN a v = m₀ a • v) :
    v ∈ eigenspaceW M N p hMN K m₀ := by
  let y : K ⊗[ℚ] QPeriodLatticeOfBot N :=
    (cancelIntegralRationalBaseChange N K).symm ((periodTateEquivK N p).symm v)
  have hv_eq : periodTateEquivK N p (cancelIntegralRationalBaseChange N K y) = v := by
    dsimp only [y]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hy_eig := eigenspaceOf_mem_of_scalar M N p hMN K m₀ v y hv_eq hscalar
  exact Submodule.mem_map.mpr ⟨cancelIntegralRationalBaseChange N K y,
    Submodule.mem_map.mpr ⟨y, hy_eig, rfl⟩, hv_eq⟩

/-- The minimal-level eigenspace is the joint eigenspace of the good Hecke action
on the `K`-base change of the rational Tate module. -/
theorem mem_eigenspaceW_iff (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    v ∈ eigenspaceW M N p hMN K m₀ ↔
      ∀ a : goodHeckeSubalgebra M N hMN,
        goodActionK M N p hMN a v = m₀ a • v :=
  ⟨mem_eigenspaceW_forward M N p hMN K m₀ v,
    mem_eigenspaceW_backward M N p hMN K m₀ v⟩

/-- Galois stability of the minimal-level eigenspace on the `K`-base change of
the rational Tate module. -/
theorem galois_stable_eigenspaceW (M N p : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    [Fact p.Prime] (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (K : Type*) [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]
    (m₀ : goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)}
    (hv : v ∈ eigenspaceW M N p hMN K m₀) :
    galoisRepK N p σ v ∈ eigenspaceW M N p hMN K m₀ := by
  classical
  apply (mem_eigenspaceW_iff M N p hMN K m₀ _).mpr
  intro a
  have hvscalar := (mem_eigenspaceW_iff M N p hMN K m₀ v).mp hv a
  let f := goodPsiAlg N p (a : Module.End ℚ (QPeriodLatticeOfBot N))
  let g := rationalGaloisRep p (JOne N)
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ
  have hf : goodActionK M N p hMN a = LinearMap.baseChange K f := rfl
  have hg : galoisRepK N p σ = LinearMap.baseChange K g := by
    apply LinearMap.ext
    intro w
    exact galoisRepK_apply N p σ w
  have hmem : f ∈ rationalHeckeAlgebraOne p (JOne N) :=
    goodPsiAlg_mem_rationalHeckeAlgebraOne_of_mem M N p hMN hcomm a.2
  have hcommfg : f * g = g * f := by
    simpa only [f, g] using
      (rationalGaloisRep_comm_rationalHeckeAlgebraOne N p hcomm σ
        ⟨goodPsiAlg N p (a : Module.End ℚ (QPeriodLatticeOfBot N)), hmem⟩).symm
  have hcommA : goodActionK M N p hMN a (galoisRepK N p σ v) =
      galoisRepK N p σ (goodActionK M N p hMN a v) := by
    calc
      goodActionK M N p hMN a (galoisRepK N p σ v) =
          (LinearMap.baseChange K f) ((LinearMap.baseChange K g) v) := by
            calc
              goodActionK M N p hMN a (galoisRepK N p σ v) =
                  goodActionK M N p hMN a ((LinearMap.baseChange K g) v) :=
                congrArg (goodActionK M N p hMN a)
                  (congrArg (fun T => T v) hg)
              _ = (LinearMap.baseChange K f) ((LinearMap.baseChange K g) v) :=
                congrArg (fun T => T ((LinearMap.baseChange K g) v)) hf
      _ = (LinearMap.baseChange K (f * g)) v :=
          congrArg (fun T => T v)
            (LinearMap.baseChange_mul
              (R := ℚ_[p]) (A := K) (M := RationalTateModule p (JOne N)) f g).symm
      _ = (LinearMap.baseChange K (g * f)) v :=
          congrArg (fun T => (LinearMap.baseChange K T) v) hcommfg
      _ = (LinearMap.baseChange K g) ((LinearMap.baseChange K f) v) :=
          congrArg (fun T => T v)
            (LinearMap.baseChange_mul
              (R := ℚ_[p]) (A := K) (M := RationalTateModule p (JOne N)) g f)
      _ = galoisRepK N p σ (goodActionK M N p hMN a v) := by
            calc
              (LinearMap.baseChange K g) ((LinearMap.baseChange K f) v) =
                  (LinearMap.baseChange K g) (goodActionK M N p hMN a v) :=
                congrArg (fun T => (LinearMap.baseChange K g) (T v)) hf
              _ = galoisRepK N p σ (goodActionK M N p hMN a v) :=
                (congrArg (fun T => T (goodActionK M N p hMN a v)) hg).symm
  calc
    goodActionK M N p hMN a (galoisRepK N p σ v) =
        galoisRepK N p σ (goodActionK M N p hMN a v) := hcommA
    _ = galoisRepK N p σ (m₀ a • v) := congrArg (galoisRepK N p σ) hvscalar
    _ = m₀ a • galoisRepK N p σ v := map_smul (galoisRepK N p σ) (m₀ a) v

end ModularCurve.Hecke

end

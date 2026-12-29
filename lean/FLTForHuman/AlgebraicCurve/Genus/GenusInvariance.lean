/-
The genus of a function field and the degree of a canonical divisor.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

spec-pin: Theorems/Thm_AlgebraicCurve_genusFF_eq_of_algEquiv.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_genusFF_eq_of_algEquiv.lean
spec-pin: Theorems/Thm_AlgebraicCurve_degree_canonicalDivisor_eq_of_isAlgClosed.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_degree_canonicalDivisor_eq_of_isAlgClosed.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.AdelicIndex
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.LocalResidue
public import FLTForHuman.AlgebraicCurve.Defs.RatFuncPlaces
public import FLTForHuman.AlgebraicCurve.Defs.Repartitions
public import FLTForHuman.AlgebraicCurve.Defs.RiemannRochRows
public import FLTForHuman.AlgebraicCurve.RiemannRoch.Assembly
-- the Riemann–Roch data the degree headline consumes: `degree_canonicalDivisor_eq_of_riemannRoch`
-- (`Canonical/PolarDifferentials.lean`), `functionFieldRiemannRoch_of_isAlgClosed` and
-- `constantsAreBase_of_isAlgClosed` (`ResidueTheorem/RRAssembly.lean`).
public import FLTForHuman.AlgebraicCurve.Canonical.PolarDifferentials
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

-- `overlappingInstances`: the redundant instance binders in the headline below are part of the
-- pin's statement (`IsCurveOver` already supplies `HasPrincipalDivisors` in this port), so they stay.
set_option linter.overlappingInstances false

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

/-! ## The `AlgEquiv` transport of the repartition space

The pin's `S_AlgebraicCurve_genusFF_eq_of_algEquiv.lean` builds a private `Place.congr` for the
`AlgEquiv` and transports repartitions along it.  The port already has that transport — the
`Place.congrEquiv` of `Defs/RatFuncPlaces.lean`, stated for a `RingEquiv` with the commutation
proof — so `pce` below is the `AlgEquiv` façade over it and everything else is the pin's. -/

namespace AlgebraicCurve

open WithZero

section GenusFFTransport

variable {K : Type*} [Field K]
variable {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]

/-- The `AlgEquiv`-transport of places, through the port's `Place.congrEquiv`. -/
private def pce (e : F₁ ≃ₐ[K] F₂) : Place K F₁ ≃ Place K F₂ :=
  Place.congrEquiv e.toRingEquiv fun a => e.commutes a

private theorem pce_toValuationSubring (e : F₁ ≃ₐ[K] F₂) (v : Place K F₁) :
    (pce e v).toValuationSubring = v.toValuationSubring.comap (e.symm : F₂ →+* F₁) := rfl

private theorem pce_symm_apply (e : F₁ ≃ₐ[K] F₂) (w : Place K F₂) :
    (pce e).symm w = pce e.symm w := by
  apply Place.ext
  rfl

private theorem pce_adicValuation_le_one (e : F₁ ≃ₐ[K] F₂) (v : Place K F₁) (x : F₁) :
    (pce e v).adicValuation (e x) ≤ 1 ↔ v.adicValuation x ≤ 1 := by
  rw [← (pce e v).mem_iff_adicValuation_le_one, ← v.mem_iff_adicValuation_le_one,
    pce_toValuationSubring, ValuationSubring.mem_comap]
  simp

private def piMap (e : F₁ ≃ₐ[K] F₂) : (Place K F₁ → F₁) →+* (Place K F₂ → F₂) :=
  RingHom.pi fun w : Place K F₂ => (e : F₁ →+* F₂).comp (Pi.evalRingHom _ ((pce e).symm w))

private theorem piMap_apply (e : F₁ ≃ₐ[K] F₂) (α : Place K F₁ → F₁) (w : Place K F₂) :
    piMap e α w = e (α ((pce e).symm w)) := rfl

private theorem piMap_symm_piMap (e : F₁ ≃ₐ[K] F₂) (α : Place K F₁ → F₁) :
    piMap e.symm (piMap e α) = α := by
  funext v
  simp only [piMap_apply, pce_symm_apply, AlgEquiv.symm_symm, Equiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]

private theorem piMap_algebraMap (e : F₁ ≃ₐ[K] F₂) (c : F₁) :
    piMap e (algebraMap F₁ (Place K F₁ → F₁) c) = algebraMap F₂ (Place K F₂ → F₂) (e c) := by
  funext w
  rw [piMap_apply]
  simp

private theorem piMap_mem_repartitions (e : F₁ ≃ₐ[K] F₂) :
    ∀ α ∈ (repartitions K F₁ : Set _), piMap e α ∈ repartitions K F₂ := by
  intro α hα
  change α ∈ (repartitions K F₁ : Subalgebra F₁ _) at hα
  induction hα using Algebra.adjoin_induction with
  | mem β hβ =>
    refine Algebra.subset_adjoin ?_
    have hsub : {w : Place K F₂ | ¬w.adicValuation (piMap e β w) ≤ 1}
        ⊆ (pce e) '' {v | ¬v.adicValuation (β v) ≤ 1} := by
      intro w hw
      refine ⟨(pce e).symm w, fun hle => hw ?_, (pce e).apply_symm_apply w⟩
      show w.adicValuation (piMap e β w) ≤ 1
      rw [piMap_apply]
      have key := pce_adicValuation_le_one e ((pce e).symm w) (β ((pce e).symm w))
      rw [(pce e).apply_symm_apply w] at key
      exact key.mpr hle
    exact (hβ.image _).subset hsub
  | algebraMap c => rw [piMap_algebraMap]; exact (repartitions K F₂).algebraMap_mem _
  | add x y _ _ hx' hy' => rw [map_add]; exact add_mem hx' hy'
  | mul x y _ _ hx' hy' => rw [map_mul]; exact mul_mem hx' hy'

private def repLinMap (e : F₁ ≃ₐ[K] F₂) : ↥(repartitions K F₁) →ₗ[K] ↥(repartitions K F₂) where
  toFun α := ⟨piMap e α, piMap_mem_repartitions e α α.2⟩
  map_add' α β := Subtype.ext (map_add _ _ _)
  map_smul' c α := by
    apply Subtype.ext
    ext w
    simp only [RingHom.id_apply, Subalgebra.coe_smul, piMap_apply, Pi.smul_apply,
      _root_.map_smul]

private theorem repLinMap_apply_coe (e : F₁ ≃ₐ[K] F₂) (α : ↥(repartitions K F₁)) :
    ((repLinMap e α : repartitions K F₂) : Place K F₂ → F₂) = piMap e ↑α := rfl

private theorem repLinMap_symm_repLinMap (e : F₁ ≃ₐ[K] F₂) (α : ↥(repartitions K F₁)) :
    repLinMap e.symm (repLinMap e α) = α :=
  Subtype.ext (piMap_symm_piMap e _)

private theorem repLinMap_mem_repartitionsOf_zero (e : F₁ ≃ₐ[K] F₂)
    (α : ↥(repartitions K F₁)) (hα : α ∈ repartitionsOf (0 : Divisor K F₁)) :
    repLinMap e α ∈ repartitionsOf (0 : Divisor K F₂) := by
  intro w
  simp only [Finsupp.coe_zero, Pi.zero_apply, exp_zero, repLinMap_apply_coe, piMap_apply]
  have key := pce_adicValuation_le_one e ((pce e).symm w)
    ((α : Place K F₁ → F₁) ((pce e).symm w))
  rw [(pce e).apply_symm_apply w] at key
  rw [key]
  simpa using hα ((pce e).symm w)

private theorem repLinMap_mem_principal (e : F₁ ≃ₐ[K] F₂) (α : ↥(repartitions K F₁))
    (hα : α ∈ principalRepartitions K F₁) :
    repLinMap e α ∈ principalRepartitions K F₂ := by
  rw [mem_principalRepartitions_iff] at hα ⊢
  obtain ⟨f, hf⟩ := hα
  refine ⟨e f, funext fun w => ?_⟩
  rw [repLinMap_apply_coe, piMap_apply, hf]

end GenusFFTransport

end AlgebraicCurve

theorem AlgebraicCurve.genusFF_eq_of_algEquiv
    {K F₁ F₂ : Type*} [Field K] [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    (e : F₁ ≃ₐ[K] F₂) :
    genusFF K F₁ = genusFF K F₂ := by
  let eRep : ↥(repartitions K F₁) ≃ₗ[K] ↥(repartitions K F₂) :=
    { AlgebraicCurve.repLinMap e with
      invFun := AlgebraicCurve.repLinMap e.symm
      left_inv := AlgebraicCurve.repLinMap_symm_repLinMap e
      right_inv := fun β => by
        simpa using AlgebraicCurve.repLinMap_symm_repLinMap e.symm β }
  have hmap :
      (repartitionsOf (0 : Divisor K F₁) ⊔ principalRepartitions K F₁).map
        (eRep : ↥(repartitions K F₁) →ₗ[K] ↥(repartitions K F₂))
      = repartitionsOf (0 : Divisor K F₂) ⊔ principalRepartitions K F₂ := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_sup, sup_le_iff]
      constructor
      · rw [Submodule.map_le_iff_le_comap]
        exact fun α hα => Submodule.mem_sup_left
          (AlgebraicCurve.repLinMap_mem_repartitionsOf_zero e α hα)
      · rw [Submodule.map_le_iff_le_comap]
        exact fun α hα => Submodule.mem_sup_right
          (AlgebraicCurve.repLinMap_mem_principal e α hα)
    · intro β hβ
      rw [Submodule.mem_map]
      refine ⟨eRep.symm β, ?_, eRep.apply_symm_apply β⟩
      show AlgebraicCurve.repLinMap e.symm β ∈ _
      rcases Submodule.mem_sup.mp hβ with ⟨β₀, hβ₀, βp, hβp, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup
        (AlgebraicCurve.repLinMap_mem_repartitionsOf_zero e.symm β₀ hβ₀)
        (AlgebraicCurve.repLinMap_mem_principal e.symm βp hβp)
  exact (Submodule.Quotient.equiv _ _ eRep hmap).finrank_eq

theorem AlgebraicCurve.degree_canonicalDivisor_eq_of_isAlgClosed
    {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    [Field F] [Algebra K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [AlgebraicCurve.HasLocalResidue K F]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [∀ u : AlgebraicCurve.Place K (RatFunc K), u.FiniteResidue]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
    [AlgebraicCurve.HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates]
    [FiniteDimensional (RatFunc K) F] [AlgebraicCurve.HasSeparableResidue K F]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    AlgebraicCurve.Divisor.degree (AlgebraicCurve.canonicalDivisorOf hω) = 2 * (AlgebraicCurve.genus K F : ℤ) - 2 :=
  AlgebraicCurve.degree_canonicalDivisor_eq_of_riemannRoch
    (AlgebraicCurve.functionFieldRiemannRoch_of_isAlgClosed (K := K) (F := F))
    (AlgebraicCurve.constantsAreBase_of_isAlgClosed K F) hω

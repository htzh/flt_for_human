/-
Field-valued transport of the minimal-level good character: given a number
field `E` with embeddings `φ : E ↪ ℂ` and `ψ : E → K`, a complex minimal-level
character whose values lie in `φ '' E` descends to an `E`-valued character, and
the complex period-lattice eigenspace dimension `2` base-changes to `K` along `ψ`.

This is the field-transport interface of the alternate WP2/WP3 route; no pin
row carries these exact statements.
-/
import FLTForHuman.Hecke.WeightTwoMinimalLevel
import FLTForHuman.Hecke.WeightTwoNumberField

set_option autoImplicit false

noncomputable section

namespace ModularCurve.Hecke

open Classical

/-- Transport a complex minimal-level good character through a number field `E`
with embeddings `φ : E ↪ ℂ` and `ψ : E → K`, and base-change its period-lattice
eigenspace dimension to `K`.  The returned character agrees with the complex one
under `φ`. -/
theorem exists_KCharacter_of_subrange_agree
    (M M₀ : ℕ) [NeZero M] [NeZero M₀] (hM₀M : M₀ ∣ M)
    {E K : Type*} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]
    (φ : E →ₐ[ℚ] ℂ) (ψ : E →ₐ[ℚ] K)
    (m₀ℂ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] ℂ)
    (hsub : ∀ a : goodHeckeSubalgebra M M₀ hM₀M,
      ∃ e : E, m₀ℂ a = φ e)
    (hdim : Module.finrank ℂ ↥(eigenspacePeriod M M₀ hM₀M ℂ m₀ℂ) = 2) :
    ∃ m₀ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] E,
      φ.comp m₀ = m₀ℂ ∧
      Module.finrank K ↥(eigenspacePeriod M M₀ hM₀M K (ψ.comp m₀)) = 2 := by
  classical
  let m₀range : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] φ.range :=
    AlgHom.codRestrict m₀ℂ φ.range (fun a => by
      rcases hsub a with ⟨e, he⟩
      exact ⟨e, he.symm⟩)
  let eφ : E ≃ₐ[ℚ] φ.range := AlgEquiv.ofInjectiveField φ
  let m₀ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] E :=
    eφ.symm.toAlgHom.comp m₀range
  have hm₀ℂ_eq : φ.comp m₀ = m₀ℂ := by
    apply AlgHom.ext
    intro a
    change φ (eφ.symm (m₀range a)) = m₀ℂ a
    have h := eφ.apply_symm_apply (m₀range a)
    have hcoe := congrArg (fun z : φ.range => (z : ℂ)) h
    exact hcoe.trans rfl
  let : Algebra E ℂ := φ.toAlgebra
  have : IsScalarTower ℚ E ℂ :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap ℚ ℂ r = φ (algebraMap ℚ E r)
      exact (φ.commutes r).symm)
  have hdim' : Module.finrank ℂ ↥(eigenspacePeriod M M₀ hM₀M ℂ
      ((IsScalarTower.toAlgHom ℚ E ℂ).comp m₀)) = 2 := by
    have hcompℂ : (IsScalarTower.toAlgHom ℚ E ℂ).comp m₀ = m₀ℂ := by
      rw [← hm₀ℂ_eq]
      rfl
    rw [hcompℂ]
    exact hdim
  let : Algebra E K := ψ.toAlgebra
  have hKtower : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap ℚ K r = ψ (algebraMap ℚ E r)
      exact (ψ.commutes r).symm)
  have hdimK := finrank_eigenspacePeriod_eq_two (E := E) (K := K) (ℂ' := ℂ)
    M M₀ hM₀M m₀ hdim'
  refine ⟨m₀, hm₀ℂ_eq, ?_⟩
  have hcompK : (IsScalarTower.toAlgHom ℚ E K).comp m₀ = ψ.comp m₀ := by
    apply AlgHom.ext
    intro a
    rfl
  have hdimK' := hdimK
  rw [hcompK] at hdimK'
  exact hdimK'

/-- Transport a complex minimal-level good character through a number field `E`
with embeddings `φ : E ↪ ℂ` and `ψ : E → K`, and base-change its period-lattice
eigenspace dimension to `K`. -/
theorem exists_KCharacter_of_subrange
    (M M₀ : ℕ) [NeZero M] [NeZero M₀] (hM₀M : M₀ ∣ M)
    {E K : Type*} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]
    (φ : E →ₐ[ℚ] ℂ) (ψ : E →ₐ[ℚ] K)
    (m₀ℂ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] ℂ)
    (hsub : ∀ a : goodHeckeSubalgebra M M₀ hM₀M,
      ∃ e : E, m₀ℂ a = φ e)
    (hdim : Module.finrank ℂ ↥(eigenspacePeriod M M₀ hM₀M ℂ m₀ℂ) = 2) :
    ∃ m₀ : goodHeckeSubalgebra M M₀ hM₀M →ₐ[ℚ] E,
      Module.finrank K ↥(eigenspacePeriod M M₀ hM₀M K (ψ.comp m₀)) = 2 := by
  obtain ⟨m₀, _, hdimK⟩ :=
    exists_KCharacter_of_subrange_agree M M₀ hM₀M φ ψ m₀ℂ hsub hdim
  exact ⟨m₀, hdimK⟩

end ModularCurve.Hecke

end

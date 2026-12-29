/-
  Factorisable test functions on `GL₂(𝔸_K)` are continuous and compactly
  supported.

  The proof splits `f` along the adelic projections
  (`NumberField.AdelicLevel.glArch`/`glFin`) into its archimedean and finite
  factors. Continuity is immediate once the archimedean coordinates are known
  continuous (`archEntries` is a matrix of `ringEquiv_mixedSpace`s, itself an
  isometry into the mixed space) and the finite factor is locally constant.
  Compact support is the substantive half: the two factor supports pull back to
  a closed subset of `GL₂(𝔸_K)` whose image under the unit embedding
  `g ↦ (g, g⁻¹)` is compact — the product of the two pullbacks and their
  inverses — and `Units.embedProduct` is a closed embedding, so the preimage is
  compact.

  Transcribed from
  `P2M/Sol/S_AutomorphicForm_continuous_and_hasCompactSupport_of_isFactorizableTestFn.lean`
  (pinned `aa2d8b3`); the statement is the `Theorems/` wrapper's. The two helpers
  `continuous_archEntries` and `continuous_of_isArchTestFactor` are public here because
  the pin declares them public in that source, and the cusp-subrepresentation row
  (`Cusp/RightConvSubrep.lean`) imports the second one; the rest of the pin
  development's helpers are `private`, so the statement checker diffs the three public
  declarations only. `open Topology` is the pin's own `p2m_open`, needed because
  `IsClosedEmbedding`/`IsInducing` live under `Topology` in the current mathlib.

  spec-pin: Theorems/Thm_AutomorphicForm_continuous_and_hasCompactSupport_of_isFactorizableTestFn.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_continuous_and_hasCompactSupport_of_isFactorizableTestFn.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.FactorizableTestFn
public import FLTForHuman.NumberTheory.AdelicHaar.GeneralLinear
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
open Topology
open scoped Classical

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

omit [NumberField F] in
private theorem continuous_ringEquiv_mixedSpace :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
  refine continuous_prodMk.2 ⟨continuous_pi fun v => ?_, continuous_pi fun v => ?_⟩
  · exact (isometry_extensionEmbeddingOfIsReal v.2).continuous.comp (continuous_apply _)
  · exact (isometry_extensionEmbedding v.1).continuous.comp (continuous_apply _)

omit [NumberField F] in
theorem continuous_archEntries : Continuous (archEntries F) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_ringEquiv_mixedSpace F).comp (Units.continuous_val.matrix_elem i j)

theorem continuous_of_isArchTestFactor
    {fa : GL (Fin 2) (InfiniteAdeleRing F) → ℂ} (h : IsArchTestFactor F fa) :
    Continuous fa := by
  obtain ⟨⟨Φ, hΦ, hfa⟩, -⟩ := h
  rw [show fa = Φ ∘ archEntries F from funext hfa]
  exact hΦ.continuous.comp (continuous_archEntries F)

private theorem continuous_of_isFactorizableTestFn
    {f : GL (Fin 2) (AdeleRing (𝓞 F) F) → ℂ}
    (hf : IsFactorizableTestFn F f) : Continuous f := by
  obtain ⟨fa, ff, hfa, hff, hfg⟩ := hf
  rw [show f = fun g => fa (AdelicLevel.glArch (𝓞 F) F g) * ff (AdelicLevel.glFin (𝓞 F) F g)
    from funext hfg]
  exact ((continuous_of_isArchTestFactor F hfa).comp (AdelicLevel.continuous_glArch (𝓞 F) F)).mul
    (hff.1.continuous.comp (AdelicLevel.continuous_glFin (𝓞 F) F))

private def zip (p : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F) ×
      Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
    Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F) :=
  Matrix.of fun i j => (p.1 i j, p.2 i j)

private theorem continuous_zip : Continuous (zip F) :=
  continuous_matrix fun i j => (continuous_fst.matrix_elem i j).prodMk (continuous_snd.matrix_elem i j)

private theorem zip_glArch_glFin (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) :
    zip F ((AdelicLevel.glArch (𝓞 F) F g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)),
      (AdelicLevel.glFin (𝓞 F) F g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)))
      = (g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) :=
  Matrix.ext fun _ _ => rfl

private theorem isCompact_preimage_glArch_inter_preimage_glFin
    {Ka : Set (GL (Fin 2) (InfiniteAdeleRing F))} {Kf : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))}
    (hKa : IsCompact Ka) (hKa' : IsClosed Ka) (hKf : IsCompact Kf) (hKf' : IsClosed Kf) :
    IsCompact (AdelicLevel.glArch (𝓞 F) F ⁻¹' Ka ∩ AdelicLevel.glFin (𝓞 F) F ⁻¹' Kf) := by
  set K := AdelicLevel.glArch (𝓞 F) F ⁻¹' Ka ∩ AdelicLevel.glFin (𝓞 F) F ⁻¹' Kf with hK
  have he : IsClosedEmbedding (Units.embedProduct (Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F))) :=
    Units.isClosedEmbedding_embedProduct
  have hKclosed : IsClosed K :=
    (hKa'.preimage (AdelicLevel.continuous_glArch (𝓞 F) F)).inter
      (hKf'.preimage (AdelicLevel.continuous_glFin (𝓞 F) F))

  let Ψ : (Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F) × Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) ×
      (Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F) × Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) →
      Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F) × (Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F))ᵐᵒᵖ :=
    fun q => (zip F q.1, MulOpposite.op (zip F q.2))
  have hΨ : Continuous Ψ :=
    ((continuous_zip F).comp continuous_fst).prodMk
      (MulOpposite.continuous_op.comp ((continuous_zip F).comp continuous_snd))
  have hC : IsCompact (Ψ '' (((Units.val '' Ka) ×ˢ (Units.val '' Kf)) ×ˢ
      (((fun u => ((u⁻¹ : GL (Fin 2) (InfiniteAdeleRing F)) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F))) '' Ka) ×ˢ
       ((fun u => ((u⁻¹ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))) '' Kf)))) :=
    (((hKa.image Units.continuous_val).prod (hKf.image Units.continuous_val)).prod
      ((hKa.image Units.continuous_coe_inv).prod (hKf.image Units.continuous_coe_inv))).image hΨ
  have hsub : Units.embedProduct _ '' K ⊆ Ψ '' (((Units.val '' Ka) ×ˢ (Units.val '' Kf)) ×ˢ
      (((fun u => ((u⁻¹ : GL (Fin 2) (InfiniteAdeleRing F)) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F))) '' Ka) ×ˢ
       ((fun u => ((u⁻¹ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))) '' Kf))) := by
    rintro _ ⟨g, ⟨hga, hgf⟩, rfl⟩
    refine ⟨(((AdelicLevel.glArch (𝓞 F) F g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)),
        (AdelicLevel.glFin (𝓞 F) F g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))),
        (((AdelicLevel.glArch (𝓞 F) F g)⁻¹ : GL (Fin 2) (InfiniteAdeleRing F)),
         (((AdelicLevel.glFin (𝓞 F) F g)⁻¹ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
            Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)))),
      ⟨⟨⟨_, hga, rfl⟩, ⟨_, hgf, rfl⟩⟩, ⟨⟨_, hga, rfl⟩, ⟨_, hgf, rfl⟩⟩⟩, ?_⟩
    show (zip F _, MulOpposite.op (zip F _)) = _
    rw [Units.embedProduct_apply, zip_glArch_glFin, ← map_inv, ← map_inv, zip_glArch_glFin]
  exact he.isInducing.isCompact_iff.mpr (hC.of_isClosed_subset (he.isClosedMap K hKclosed) hsub)

private theorem hasCompactSupport_of_isFactorizableTestFn
    {f : GL (Fin 2) (AdeleRing (𝓞 F) F) → ℂ}
    (hf : IsFactorizableTestFn F f) : HasCompactSupport f := by
  obtain ⟨fa, ff, hfa, hff, hfg⟩ := hf
  refine HasCompactSupport.intro'
    (isCompact_preimage_glArch_inter_preimage_glFin F hfa.2.isCompact (isClosed_tsupport fa)
      hff.2.isCompact (isClosed_tsupport ff))
    (((isClosed_tsupport fa).preimage (AdelicLevel.continuous_glArch (𝓞 F) F)).inter
      ((isClosed_tsupport ff).preimage (AdelicLevel.continuous_glFin (𝓞 F) F))) fun g hg => ?_
  rw [hfg]
  rcases not_and_or.mp hg with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

end AutomorphicForm

end

open NumberField IsDedekindDomain

/-- **Factorisable test functions are continuous and compactly supported.**
The pin's `AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn`,
with the statement of the `Theorems/` wrapper. -/
theorem AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn (F : Type)
    [Field F] [NumberField F]
    (f : GL (Fin 2) (AdeleRing (𝓞 F) F) → ℂ) (hf : AutomorphicForm.IsFactorizableTestFn F f) :
    Continuous f ∧ HasCompactSupport f :=
  ⟨AutomorphicForm.continuous_of_isFactorizableTestFn F hf,
    AutomorphicForm.hasCompactSupport_of_isFactorizableTestFn F hf⟩

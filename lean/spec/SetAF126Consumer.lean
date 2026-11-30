/-
SET-AF126's consumer zone: the set's rows composed across modules and with the ported layer they were
homed above.  Not wired (no statement wire); it is elaborated by hand:

  cd lean && lake env lean spec/SetAF126Consumer.lean     -- exit 0, no output

Zone 1 — the core hypotheses of a pure-weight cut vector (order A) and the diagonal-torus decay
(order C) are two bounds on the same quantity: for every finite-trivial row-isometry `k` and every
adèlic unit `a` with trivial archimedean part of second component, the Whittaker coefficient at
`diagOne a * k * g` is bounded both by `C₀ · ideleNorm (det ·) ^ (w₀/2)` and by the product decay
`C · ∏_w (‖a_w‖ ^ (w.mult · w₀ / 2) · (min 1 ‖a_w‖) ^ δ)`, hence by their minimum.  Every
hypothesis is the pin's; neither row states the conjunction.

Zone 2 — order D's arithmetic row produces a non-zero isotypic cut vector carried by a cusp
constituent, and order D's `iSup` row places that same vector in the supremum of the constituents
that meet it.  The two rows of the module are composed at one vector, through the isotypic-membership
bridge `IsIsotypicCuspFormAt.mem_isotypicCuspSubmodule`.
-/
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutCoreHypotheses
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWhittakerTorusDecay
import FLTForHuman.AutomorphicForm.Adelic.Cusp.IsotypicConstituentDetermination

set_option autoImplicit false

open MeasureTheory NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent

noncomputable section

namespace SetAF126Consumer

/-- Zone 1: the two bounds at the same argument, hence the minimum.  Order A's core hypotheses give
the `C₀ · ideleNorm (det g') ^ (w₀/2)` bound for every `g'`; order C's unconditional decay gives the
product bound at `diagOne a * k * g`. -/
example (K : Type) [Field K] [NumberField K] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (nw : ∀ v : InfinitePlace K, v.IsReal → ℤ)
    (hyn : ∀ (v : InfinitePlace K) (hv : v.IsReal), HasArchCharacterAt₀ K v (archWeightCharAt hv (nw v hv)) y)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ (δ C C₀ : ℝ), 0 < δ ∧
      ∀ (k : AdelicGL2 (𝓞 K) K), glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
              (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
              (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
                (diagOne a * k * g)‖ ≤
            min (C₀ * NumberField.TateGlobal.ideleNorm K
                  (Matrix.GeneralLinearGroup.det (diagOne a * k * g)) ^ (w₀ / 2))
              (C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ)) := by
  obtain ⟨-, -, -, -, ⟨C₀, hC₀⟩, -⟩ :=
    AutomorphicForm.CuspidalConstituent.coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt K c u d₁ d₂ T
      hc hd₁ hd hcov ξ V hV N hN tys y hy w₀ hξ nw hyn
  obtain ⟨δ, hδ, C, hC⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy w₀ hξ g hg
  exact ⟨δ, C, C₀, hδ, fun k hk hrow a ha => le_min (hC₀ _) (hC k hk hrow a ha)⟩

/-- Zone 2: order D's arithmetic row, then its `iSup` row at the vector it produces — the isotypic
cut vector lies in the supremum of the constituents that meet it. -/
example (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
      (S : Finset (HeightOneSpectrum (𝓞 K))) (tys : AutomorphicForm.ArchTypeFamily K)
      (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ)) (φ : AdelicGL2 (𝓞 K) K → ℂ),
      IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V ∧ φ ∈ V ∧ φ ≠ 0 ∧
        IsIsotypicCuspFormAt K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ Θ.level S Θ φ ∧ φ ∈ archCutSubmodule K tys ∧
        φ ∈ ⨆ (W : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
          (_ : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
              (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
              (adelicBox K)) ξ W ∧ CuspConstituentMeets K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
              (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
              (adelicBox K)) ξ Θ.level S Θ W ∧
            W ⊓ archCutSubmodule K tys ≠ ⊥), W := by
  obtain ⟨ξ, S, tys, V, φ, hV, hφV, hφ0, hiso, hφT⟩ :=
    AutomorphicForm.exists_isCuspConstituent_isIsotypicCuspFormAt_mem_archCutSubmodule_of_isArithGenuineCuspRealizable
      K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ
  have hφI : φ ∈ isotypicCuspSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      (adelicBox K)) ξ Θ.level S Θ :=
    hiso.mem_isotypicCuspSubmodule
  exact ⟨ξ, S, tys, V, φ, hV, hφV, hφ0, hiso, hφT,
    AutomorphicForm.isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent K c u d₁ d₂ T hd hcov ξ
      Θ.level S tys Θ (Submodule.mem_inf.2 ⟨hφI, hφT⟩)⟩

end SetAF126Consumer

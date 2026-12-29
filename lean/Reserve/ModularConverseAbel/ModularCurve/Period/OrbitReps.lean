/-
  Finiteness of the non-vanishing locus of the divisor of a meromorphic function with a
  period multiplier.

  Let `Γ ≤ SL(2, ℤ)` have finite index and let `F : ℍ → ℂ` be meromorphic with a nonzero
  multiplier under `Γ` and a nonzero cusp limit at every cusp.  Then the points where the
  meromorphic order of `F ∘ ofComplex` is nonzero have finitely many `Γ`-orbits, and there
  is a finite set of representatives `S ⊂ ℍ`, injective modulo `Γ`, covering every
  non-vanishing point.

  The proof imports the shared `SlashOrder` order calculus, the order finiteness of
  `MeromorphicOrder`, and the fundamental-domain truncation of `Gamma0FundamentalSet`.
  All row-specific helpers are private; `check_port` diffs only the headline.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.SlashOrder
public import Reserve.ModularConverseAbel.ModularCurve.Period.MeromorphicOrder
public import FLTForHuman.AutomorphicForm.UpperHalfPlane.Gamma0FundamentalSet
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import Mathlib.Analysis.Meromorphic.Divisor

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology

namespace ModularCurve
namespace FiniteDivisorProofOf

open ModularCurve.SlashOrder

private theorem meromorphicOrderAt_eq_zero_of_tendsto (G : ℍ → ℂ) {L : ℂ} (hL : L ≠ 0)
    (h : Tendsto G atImInfty (𝓝 L)) :
    ∃ A : ℝ, ∀ w : ℍ, A < w.im → MeromorphicAt (fun z : ℂ => G (ofComplex z)) (w : ℂ) →
      meromorphicOrderAt (fun z : ℂ => G (ofComplex z)) (w : ℂ) = 0 := by
  have hL2 : 0 < ‖L‖ / 2 := by positivity
  have hev : ∀ᶠ τ in atImInfty, dist (G τ) L < ‖L‖ / 2 := h (Metric.ball_mem_nhds L hL2)
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hev
  refine ⟨A, fun w hw hGw => ?_⟩
  set g : ℂ → ℂ := fun z => G (ofComplex z) with hg
  have hnear : ∀ᶠ z in 𝓝[≠] (w : ℂ), dist (g z) L < ‖L‖ / 2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hc : ContinuousAt Complex.im (w : ℂ) := Complex.continuous_im.continuousAt
    have h1 : ∀ᶠ z in 𝓝 (w : ℂ), A < z.im := hc.eventually (lt_mem_nhds hw)
    have h2 : ∀ᶠ z in 𝓝 (w : ℂ), 0 < z.im := hc.eventually (lt_mem_nhds w.im_pos)
    filter_upwards [h1, h2] with z hzA hz0
    have := hA ⟨z, hz0⟩ hzA.le
    simpa [hg, ofComplex_apply_of_im_pos hz0] using this
  have hntop : meromorphicOrderAt g (w : ℂ) ≠ ⊤ := by
    intro htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz0, hzL⟩ := (htop.and hnear).exists
    rw [hz0, dist_zero_left] at hzL
    linarith [norm_nonneg L]
  have hnneg : 0 ≤ meromorphicOrderAt g (w : ℂ) := by
    by_contra hneg
    rw [not_le] at hneg
    have hcb := tendsto_cobounded_of_meromorphicOrderAt_neg hneg
    have hbig : ∀ᶠ z in 𝓝[≠] (w : ℂ), 2 * ‖L‖ < ‖g z‖ := by
      have := hcb.eventually (eventually_cobounded_le_norm (2 * ‖L‖ + 1))
      exact this.mono fun z hz => by linarith
    obtain ⟨z, hz1, hz2⟩ := (hbig.and hnear).exists
    have : ‖g z‖ ≤ ‖g z - L‖ + ‖L‖ := norm_le_norm_sub_add _ _
    rw [dist_eq_norm] at hz2
    linarith [norm_nonneg L]
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hGw hnneg
  have hcL : dist c L ≤ ‖L‖ / 2 := by
    have h1 : Tendsto (fun z => dist (g z) L) (𝓝[≠] (w : ℂ)) (𝓝 (dist c L)) :=
      hc.dist tendsto_const_nhds
    exact le_of_tendsto h1 (hnear.mono fun z hz => hz.le)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, dist_zero_left] at hcL
    linarith [norm_pos_iff.2 hL]
  exact (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hGw).1 ⟨c, hc0, hc⟩

private theorem finite_setOf_order_ne_zero (f : ℂ → ℂ) (hf : MeromorphicOn f {z : ℂ | 0 < z.im})
    {K : Set ℍ} (hK : IsCompact K) :
    {τ : ℍ | τ ∈ K ∧ meromorphicOrderAt f τ ≠ 0 ∧ meromorphicOrderAt f τ ≠ ⊤}.Finite := by
  classical
  set V : Set ℂ := ((↑) : ℍ → ℂ) '' K with hV
  have hVH : V ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  have hVc : IsCompact V := hK.image UpperHalfPlane.continuous_coe
  have hfin := ((MeromorphicOn.divisor f {z : ℂ | 0 < z.im}).restrict hVH).finiteSupport hVc
  have hsub : {τ : ℍ | τ ∈ K ∧ meromorphicOrderAt f τ ≠ 0 ∧ meromorphicOrderAt f τ ≠ ⊤} ⊆
      ((↑) : ℍ → ℂ) ⁻¹' Function.support
        ((MeromorphicOn.divisor f {z : ℂ | 0 < z.im}).restrict hVH) := by
    rintro τ ⟨hτK, h0, htop⟩
    have hτV : (τ : ℂ) ∈ V := ⟨τ, hτK, rfl⟩
    change ((MeromorphicOn.divisor f {z : ℂ | 0 < z.im}).restrict hVH) τ ≠ 0
    rw [Function.locallyFinsuppWithin.restrict_apply, ite_eq_left hτV,
      MeromorphicOn.divisor_apply hf (hVH hτV)]
    simp [WithTop.untop₀_eq_zero, h0, htop]
  exact (hfin.preimage (UpperHalfPlane.coe_injective.injOn)).subset hsub

private theorem exists_finset_inequiv {G X : Type*} [Group G] [MulAction G X] (S : Finset X) :
    ∃ S' : Finset X, (∀ σ ∈ S', ∀ σ' ∈ S', ∀ g : G, g • σ = σ' → σ = σ') ∧
      ∀ σ ∈ S, ∃ σ' ∈ S', ∃ g : G, g • σ' = σ := by
  classical
  let π : X → Quotient (MulAction.orbitRel G X) := fun x => Quotient.mk _ x
  refine ⟨(S.image π).image Quotient.out, ?_, ?_⟩
  · intro σ hσ σ' hσ' g hg
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hσ'
    have hab : a = b := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq b]
      apply Quotient.sound
      change a.out ∈ MulAction.orbit G b.out
      exact ⟨g⁻¹, by simp [← hg]⟩
    rw [hab]
  · intro σ hσ
    refine ⟨(π σ).out, Finset.mem_image.2 ⟨π σ, Finset.mem_image.2 ⟨σ, hσ, rfl⟩, rfl⟩, ?_⟩
    have h : (π σ).out ∈ MulAction.orbit G σ := by
      have := Quotient.mk_out (s := MulAction.orbitRel G X) σ
      exact this
    obtain ⟨g, hg⟩ := h
    exact ⟨g⁻¹, by simp [← hg]⟩

open scoped Modular in
private theorem exists_finset_orbitReps (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (χ : Γ → ℂ) (hχ0 : ∀ γ, χ γ ≠ 0)
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    ∃ S : Finset ℍ, ∀ τ : ℍ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) ≠ 0 →
      ∃ σ ∈ S, ∃ γ : Γ, (γ : SL(2, ℤ)) • σ = τ := by
  classical
  set f : ℂ → ℂ := fun z => F (ofComplex z) with hfdef
  have hA : ∀ q : SL(2, ℤ) ⧸ Γ, ∃ A : ℝ, ∀ w : ℍ, A < w.im →
      meromorphicOrderAt f (((Quotient.out q)⁻¹ • w : ℍ) : ℂ) = 0 := by
    intro q
    obtain ⟨L, hL, hT⟩ := hcusp (Quotient.out q)⁻¹
    obtain ⟨A, hA⟩ :=
      meromorphicOrderAt_eq_zero_of_tendsto (fun τ => F ((Quotient.out q)⁻¹ • τ)) hL hT
    refine ⟨A, fun w hw => ?_⟩
    rw [hfdef, meromorphicOrderAt_smul]
    exact hA w hw (meromorphicAt_smul F hF _ w)
  choose A hA using hA
  obtain ⟨M, hM⟩ := Finite.bddAbove_range A
  set K : Set ℍ := FLT.Gamma0FundamentalSet.truncatedGammaFundamentalSet Γ M with hKdef
  have hK : IsCompact K := FLT.Gamma0FundamentalSet.isCompact_truncatedGammaFundamentalSet Γ M
  have hfH : MeromorphicOn f {z : ℂ | 0 < z.im} := fun z hz => by
    simpa [hfdef] using hF ⟨z, hz⟩
  obtain ⟨L₁, hL₁, hT₁⟩ := hcusp 1
  simp only [one_smul] at hT₁
  have hntop : ∀ τ : ℍ, meromorphicOrderAt f τ ≠ ⊤ := by
    intro τ
    exact ModularCurve.OrderFiniteProof.meromorphicOrderAt_ne_top F hF hL₁ hT₁ τ
  refine ⟨(finite_setOf_order_ne_zero f hfH hK).toFinset, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, hmem⟩ :=
    FLT.Gamma0FundamentalSet.exists_smul_mem_gammaFundamentalSet Γ τ
  obtain ⟨q, hq⟩ := FLT.Gamma0FundamentalSet.mem_gammaFundamentalSet_iff.1 hmem
  have hord : meromorphicOrderAt f ((γ • τ : ℍ) : ℂ) = meromorphicOrderAt f τ :=
    meromorphicOrderAt_smul_of_mul F γ (hχ0 ⟨γ, hγ⟩) (fun w => hχ ⟨γ, hγ⟩ w) τ
  set w : ℍ := Quotient.out q • γ • τ with hwdef
  have hγτ : γ • τ = (Quotient.out q)⁻¹ • w := (inv_smul_smul _ _).symm
  have him : w.im ≤ M := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 := hA q w (lt_of_le_of_lt (hM ⟨q, rfl⟩) hlt)
    rw [← hγτ, hord] at h0
    exact hτ h0
  have hKmem : γ • τ ∈ K := by
    rw [hγτ, hKdef]
    exact Set.mem_iUnion.2 ⟨q, Set.smul_mem_smul_set ⟨hq, him⟩⟩
  refine ⟨γ • τ, (Set.Finite.mem_toFinset _).2 ⟨hKmem, by rwa [hord], hntop _⟩, ⟨γ, hγ⟩⁻¹, ?_⟩
  simp

end FiniteDivisorProofOf
end ModularCurve

open UpperHalfPlane
open scoped MatrixGroups Topology

theorem ModularCurve.exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (F : ℍ → ℂ) (k : CuspForm (Γ) 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    ∃ S : Finset ℍ,
      (∀ s ∈ S, ∀ t ∈ S,
        (∃ γ : Γ, (γ : SL(2, ℤ)) • s = t) → s = t) ∧
      ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) ≠ 0 →
        ∃ s ∈ S, ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ := by
  obtain ⟨S₀, hS₀⟩ := ModularCurve.FiniteDivisorProofOf.exists_finset_orbitReps Γ F hF
    (fun γ => Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)))
    (fun _ => Complex.exp_ne_zero _) hχ hcusp
  obtain ⟨S, hS1, hS2⟩ := ModularCurve.FiniteDivisorProofOf.exists_finset_inequiv (G := Γ) S₀
  refine ⟨S, fun s hs t ht ⟨γ, hγ⟩ => hS1 s hs t ht γ hγ, fun τ hτ => ?_⟩
  obtain ⟨σ, hσ, γ, hγ⟩ := hS₀ τ hτ
  obtain ⟨s, hs, δ, hδ⟩ := hS2 σ hσ
  refine ⟨s, hs, γ * δ, ?_⟩
  rw [← hγ, ← hδ, Subgroup.coe_mul, mul_smul]
  rfl

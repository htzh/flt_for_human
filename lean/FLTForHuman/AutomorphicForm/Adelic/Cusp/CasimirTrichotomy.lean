/-
  The Casimir eigenvalue's trichotomy at a cuspidal constituent (Bargmann's classification).

    For a real archimedean place `w` at which the Casimir acts on the constituent `V` by the scalar
    `lam`, unitarity forces one of three alternatives: `lam` is positive (principal, complementary or
    limit-of-discrete-series), or `lam = k₀/2 · (1 - k₀/2)` for an integer `k₀ ≥ 2` with the attendant
    weight gap and parity (discrete series), or `lam = 0` and the constituent is right-invariant under
    `SL₂(ℝ)`.  The statement is proved twice — once assuming reality at every archimedean place, once
    assuming a single complex place exists — and the two are combined into the unconditional form.
    This is the spectral input of the core hypotheses attached to cut vectors, and it consumes the
    engine of `CasimirReality` (the imaginary part, non-negativity and the raising/lowering
    membership) together with the archimedean weight-set classification.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent.lean`.

  ## Port deltas

  * **The weight set is the pin's `_of_exists_isComplex` one, in both variants** (pin
    `S_…_of_exists_isComplex.lean:72-78` versus `S_…_of_forall_isReal.lean:72-77`): the set of `n` for
    which *some* non-zero cut vector is pure of weight `n` at `w`.  The pin gives the `isReal` variant
    the other spelling (a family of characters `χ'` with `χ' w = archWeightCharAt hw n`), and only
    because of that spelling does it need `mem_archCutSubmodule_ofChar_iff` to convert (`:92-98`) and
    the `ofChar` engine of `CasimirReality` for `posS` (`:103`).  The two sets are equal — one
    direction is the conversion the pin performs, the other is the character family
    `fun v => archWeightCharAt (hreal v) (if v = w then n else mv v)` it builds — so the port reads
    the weight set once, and the `isReal` row uses the `_of_forall_hasArchCharacterAt` engine at the
    two places where the pin uses an `ofChar` one (pin `:103` `casimir_im_eq_zero_…_ofChar_…` →
    the port's `…_of_forall_hasArchCharacterAt`, pin `:113` `iterate_lower_mem_cut_ofChar_…` → the
    port's `exists_iterate_lower_mem_cut_…_of_hasArchCharacterAt`).  Both are public port
    declarations over the same mathematical input, so the route is shorter, not weaker.
  * Consequently the pin's two 199/191-line proofs (`core` `posS` and the trivial branch) are one
    `private main_engine` here, and the two rows differ only in which archimedean hypothesis they
    carry: `hreal` (row 1) and `hcx` (row 2) are unused by the argument — the pin's `_of_exists_isComplex`
    proof does not use `hcx` either — so each row discharges its own binder with `have _ :=`, the
    remedy of `TOPIC-mathlib-drift.md` for an unused statement binder (no binder, name or conclusion
    is touched).
  * The pin's `attribute [-instance]`/`attribute [-simp]` prelude and its `P2M/Util` import are not
    transcribed (the pin's own build hygiene; not needed at `v4.34.0`).

  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirReality
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightIterate
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.ArchCasimir
public import FLTForHuman.LanglandsTunnell.TorusSystemGrowth

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent

noncomputable section

namespace CasimirTrichotomy

/-- The pin's production pins at the covering set of the cut. -/
private abbrev pinsOf (K : Type) [Field K] [NumberField K] (D : Set (AdelicGL2 (𝓞 K) K)) :=
  productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (fun v => heckeGen (𝓞 K) K v) (adelicBox K)

/-- The pin's finite union of right translates of a centre-cut Siegel set. -/
private abbrev coverSet (K : Type) [Field K] [NumberField K] (c u d₁ d₂ : ℝ)
    (T : Finset (AdelicGL2 (𝓞 K) K)) : Set (AdelicGL2 (𝓞 K) K) :=
  ⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂

/-- The cut of the constituent: the level-invariant vectors of `V` carrying the archimedean type
`tys`. -/
private abbrev cutOf (K : Type) [Field K] [NumberField K] (D : Set (AdelicGL2 (𝓞 K) K))
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ)) (N : Ideal (𝓞 K)) (tys : ArchTypeFamily K) :
    Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
  V ⊓ levelInvariantSubmodule K (pinsOf K D) N ⊓ archCutSubmodule K tys

/-- **Bargmann's trichotomy at a cusp constituent.**  The archimedean Casimir's eigenvalue `lam` on
the constituent `V` at the real place `w` is real, and either strictly positive, or the discrete
series value `k₀/2 * (1 - k₀/2)` with the weight gap `k₀ ≤ |n|` and the parity `(n - k₀) % 2 = 0` on
every pure weight `n` of the cut, or `0` with the whole constituent right-`SL₂(ℝ)`-invariant.

The weight set `S` (pin `S_…_of_exists_isComplex.lean:72`) is the set of weights that occur on a
non-zero vector of the cut; `posS` (pin `:88`) is `CasimirReality`'s reality/non-negativity together
with the lowering and raising membership of `CutWeightIterate`, and the classification of the weight
set (`LanglandsTunnell.casimir_pos_or_discrete_or_zero_of_weightSet`) turns `S` into the trichotomy.
The trivial branch (pin `:137-191`) reads the `E`- and `F⁻`-vanishing of the lowest weight vector off
the two vanishing integrals and rebuilds the invariance through the constituent. -/
private theorem main_engine
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (ξ : (pinsOf K (coverSet K c u d₁ d₂ T)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (pinsOf K (coverSet K c u d₁ d₂ T)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : ArchTypeFamily K)
    (hX : cutOf K (coverSet K c u d₁ d₂ T) V N tys ≠ ⊥)
    (w : InfinitePlace K) (hw : w.IsReal)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x) :
    lam.im = 0 ∧
      (0 < lam.re ∨
        (∃ k₀ : ℕ, 2 ≤ k₀ ∧ lam = ((k₀ : ℂ) / 2) * (1 - (k₀ : ℂ) / 2) ∧
          ∀ (n : ℤ) (N' : Ideal (𝓞 K)) (tys' : AutomorphicForm.ArchTypeFamily K)
            (x : AdelicGL2 (𝓞 K) K → ℂ),
            N' ≠ ⊥ → x ∈ cutOf K (coverSet K c u d₁ d₂ T) V N' tys' →
            (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x) →
            HasArchCharacterAt₀ K w (archWeightCharAt hw n) x → x ≠ 0 → (k₀ : ℤ) ≤ |n| ∧ (n - k₀) % 2 = 0) ∨
        (lam = 0 ∧ ∀ x ∈ V, ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → x (g * archRealGLAt hw h) = x g)) := by
  classical

  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  obtain ⟨m, ys, hys, hyspure, hysum⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_eq_sum_hasArchCharacterAt_archWeightCharAt_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy
  obtain ⟨j₀, hj₀⟩ : ∃ j, ys j ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0
    rw [hysum]
    exact Finset.sum_eq_zero fun j _ => h j

  let S : Set ℤ := {n | ∃ (N' : Ideal (𝓞 K)) (tys' : ArchTypeFamily K)
      (x : AdelicGL2 (𝓞 K) K → ℂ), N' ≠ ⊥ ∧
        x ∈ cutOf K (coverSet K c u d₁ d₂ T) V N' tys' ∧
        (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x) ∧
        HasArchCharacterAt₀ K w (archWeightCharAt hw n) x ∧ x ≠ 0}

  have memS : ∀ (n : ℤ) (N' : Ideal (𝓞 K)) (tys' : AutomorphicForm.ArchTypeFamily K)
      (x : AdelicGL2 (𝓞 K) K → ℂ),
      N' ≠ ⊥ → x ∈ cutOf K (coverSet K c u d₁ d₂ T) V N' tys' →
      (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x) →
      HasArchCharacterAt₀ K w (archWeightCharAt hw n) x → x ≠ 0 → n ∈ S :=
    fun n N' tys' x hN' hx hpure hxw hx0 => ⟨N', tys', x, hN', hx, hpure, hxw, hx0⟩

  have posS : ∀ n ∈ S, lam.im = 0 ∧ 0 ≤ 4 * lam.re + n * (n - 2) ∧ 0 ≤ 4 * lam.re + n * (n + 2) ∧
      (0 < 4 * lam.re + n * (n - 2) → n - 2 ∈ S) ∧ (0 < 4 * lam.re + n * (n + 2) → n + 2 ∈ S) := by
    rintro n ⟨N', tys', x, hN', hx, hxp, hxw, hx0⟩
    have hP := AutomorphicForm.CuspidalConstituent.casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_of_forall_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N' hN' tys' w hw lam hlam x hx hxp n hxw hx0
    obtain ⟨him, hm, hp, hlow, hrai⟩ := hP
    have hG := AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N' hN' tys' w hw x hx hxp n hxw
    obtain ⟨hGL, hGR⟩ := hG
    refine ⟨him, hm, hp, fun hpos => ?_, fun hpos => ?_⟩
    · have hne := hlow.2 hpos
      obtain ⟨⟨tys'', hmem⟩, htr, hwt⟩ := hGL 1
      simp only [Function.iterate_one, Nat.cast_one, mul_one] at hmem htr hwt
      have hpure' : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m)
          (archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)) := by
        intro v hv
        by_cases hvw : v = w
        · subst hvw; exact ⟨n - 2, hwt⟩
        · obtain ⟨m', hm'⟩ := hxp v hv
          exact ⟨m', htr v hv m' hvw hm'⟩
      exact ⟨N', tys'', _, hN', hmem, hpure', hwt, hne⟩
    · have hne := hrai.2 hpos
      obtain ⟨⟨tys'', hmem⟩, htr, hwt⟩ := hGR 1
      simp only [Function.iterate_one, Nat.cast_one, mul_one] at hmem htr hwt
      have hpure' : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m)
          (archDerivAt hw .H x + Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)) := by
        intro v hv
        by_cases hvw : v = w
        · subst hvw; exact ⟨n + 2, hwt⟩
        · obtain ⟨m', hm'⟩ := hxp v hv
          exact ⟨m', htr v hv m' hvw hm'⟩
      exact ⟨N', tys'', _, hN', hmem, hpure', hwt, hne⟩

  have hz := memS _ N tys (ys j₀) hN (hys j₀) (hyspure j₀) (Classical.choose_spec (hyspure j₀ w hw)) hj₀
  have him : lam.im = 0 := (posS _ hz).1
  have hSne : S.Nonempty := ⟨_, hz⟩

  have hcl := LanglandsTunnell.casimir_pos_or_discrete_or_zero_of_weightSet lam.re S hSne
    (fun n hn => (posS n hn).2.1) (fun n hn => (posS n hn).2.2.1)
    (fun n hn h => (posS n hn).2.2.2.1 h) (fun n hn h => (posS n hn).2.2.2.2 h)
  have hlamre : lam = ((lam.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨him, ?_⟩
  rcases hcl with hA | ⟨k₀, hk₀, hlamk, hgap⟩ | ⟨hlam0, h0S⟩
  · exact Or.inl hA
  · refine Or.inr (Or.inl ⟨k₀, hk₀, ?_, ?_⟩)
    · rw [hlamre, hlamk]; push_cast; ring
    · intro n N' tys' x hN' hx hpure hxw hx0
      exact hgap n (memS n N' tys' x hN' hx hpure hxw hx0)
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [hlamre, hlam0]; simp
    · obtain ⟨N', tys', z, hN', hzcut, hzp, hzw, hz0⟩ := h0S
      have hzV : z ∈ V := hzcut.1.1
      have hzs : IsArchSmoothAt hw z := (hlam z hzV).1
      have hP := AutomorphicForm.CuspidalConstituent.casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_of_forall_hasArchCharacterAt
        K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N' hN' tys' w hw lam hlam z hzcut hzp 0 hzw hz0
      obtain ⟨-, -, -, hlow, hrai⟩ := hP
      have hre0 : lam.re = 0 := hlam0
      have hL : archDerivAt hw .H z - Complex.I • (archDerivAt hw .E z + archDerivAt hw .Fm z) = 0 := by
        by_contra h
        have := hlow.1 h
        rw [hre0] at this; push_cast at this; linarith
      have hR : archDerivAt hw .H z + Complex.I • (archDerivAt hw .E z + archDerivAt hw .Fm z) = 0 := by
        by_contra h
        have := hrai.1 h
        rw [hre0] at this; push_cast at this; linarith
      have hK := AutomorphicForm.archDerivAt_E_sub_archDerivAt_Fm_eq_smul_of_hasArchCharacterAt K w hw 0 z hzs hzw
      have hE : archDerivAt hw .E z = 0 := by
        funext g
        show archDerivAt hw .E z g = 0
        have h1 := congrFun hL g
        have h2 := congrFun hR g
        have h3 := congrFun hK g
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero,
          mul_zero, zero_mul] at h1 h2 h3
        have h4 : archDerivAt hw .E z g + archDerivAt hw .Fm z g = 0 := by
          have h5 : (2 * Complex.I) * (archDerivAt hw .E z g + archDerivAt hw .Fm z g) = 0 := by
            linear_combination h2 - h1
          rcases mul_eq_zero.1 h5 with h6 | h6
          · exfalso; apply Complex.I_ne_zero; simp at h6
          · exact h6
        linear_combination (h4 + h3) / 2
      have hF : archDerivAt hw .Fm z = 0 := by
        funext g
        show archDerivAt hw .Fm z g = 0
        have h1 := congrFun hL g
        have h2 := congrFun hR g
        have h3 := congrFun hK g
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero,
          mul_zero, zero_mul] at h1 h2 h3
        have h4 : archDerivAt hw .E z g + archDerivAt hw .Fm z g = 0 := by
          have h5 : (2 * Complex.I) * (archDerivAt hw .E z g + archDerivAt hw .Fm z g) = 0 := by
            linear_combination h2 - h1
          rcases mul_eq_zero.1 h5 with h6 | h6
          · exfalso; apply Complex.I_ne_zero; simp at h6
          · exact h6
        linear_combination (h4 - h3) / 2
      have hinv : ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ), Matrix.GeneralLinearGroup.det h = 1 →
          z (g * archRealGLAt hw h) = z g :=
        fun g h hh => AutomorphicForm.apply_mul_archRealGLAt_eq_of_archDerivAt_E_eq_zero_of_archDerivAt_Fm_eq_zero
          K w hw z hzs hE hF g h hh
      intro x hx g h hh
      exact AutomorphicForm.CuspidalConstituent.forall_apply_mul_archRealGLAt_eq_of_isCuspConstituent_of_exists
        K _ ξ V hV w hw z hzV hz0 hinv x hx g h hh

end CasimirTrichotomy

theorem AutomorphicForm.CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (w : InfinitePlace K) (hw : w.IsReal)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x) :
    lam.im = 0 ∧
      (0 < lam.re ∨
        (∃ k₀ : ℕ, 2 ≤ k₀ ∧ lam = ((k₀ : ℂ) / 2) * (1 - (k₀ : ℂ) / 2) ∧
          ∀ (n : ℤ) (N' : Ideal (𝓞 K)) (tys' : AutomorphicForm.ArchTypeFamily K) (x : AdelicGL2 (𝓞 K) K → ℂ),
            N' ≠ ⊥ → x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
              (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
              (adelicBox K)) N' ⊓ archCutSubmodule K tys' →
            (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x) →
            HasArchCharacterAt₀ K w (archWeightCharAt hw n) x → x ≠ 0 → (k₀ : ℤ) ≤ |n| ∧ (n - k₀) % 2 = 0) ∨
        (lam = 0 ∧ ∀ x ∈ V, ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → x (g * archRealGLAt hw h) = x g)) := by
  -- `hreal` is a hypothesis the statement carries and no proof step needs: the weight set is read
  -- off pure vectors, not off a family of characters (see `## Port deltas`).
  have _ := hreal
  exact CasimirTrichotomy.main_engine K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys hX w hw lam hlam

theorem AutomorphicForm.CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (hcx : ∃ v : InfinitePlace K, v.IsComplex)
    (w : InfinitePlace K) (hw : w.IsReal)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x) :
    lam.im = 0 ∧
      (0 < lam.re ∨
        (∃ k₀ : ℕ, 2 ≤ k₀ ∧ lam = ((k₀ : ℂ) / 2) * (1 - (k₀ : ℂ) / 2) ∧
          ∀ (n : ℤ) (N' : Ideal (𝓞 K)) (tys' : AutomorphicForm.ArchTypeFamily K) (x : AdelicGL2 (𝓞 K) K → ℂ),
            N' ≠ ⊥ → x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
              (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
              (adelicBox K)) N' ⊓ archCutSubmodule K tys' →
            (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x) →
            HasArchCharacterAt₀ K w (archWeightCharAt hw n) x → x ≠ 0 → (k₀ : ℤ) ≤ |n| ∧ (n - k₀) % 2 = 0) ∨
        (lam = 0 ∧ ∀ x ∈ V, ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → x (g * archRealGLAt hw h) = x g)) := by
  -- `hcx` is a hypothesis the statement carries and no proof step needs — the pin's own
  -- `_of_exists_isComplex` proof does not use it either (see `## Port deltas`).
  have _ := hcx
  exact CasimirTrichotomy.main_engine K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys hX w hw lam hlam

theorem AutomorphicForm.CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (w : InfinitePlace K) (hw : w.IsReal)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x) :
    lam.im = 0 ∧
      (0 < lam.re ∨
        (∃ k₀ : ℕ, 2 ≤ k₀ ∧ lam = ((k₀ : ℂ) / 2) * (1 - (k₀ : ℂ) / 2) ∧
          ∀ (n : ℤ) (N' : Ideal (𝓞 K)) (tys' : AutomorphicForm.ArchTypeFamily K) (x : AdelicGL2 (𝓞 K) K → ℂ),
            N' ≠ ⊥ → x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
              (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
              (adelicBox K)) N' ⊓ archCutSubmodule K tys' →
            (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x) →
            HasArchCharacterAt₀ K w (archWeightCharAt hw n) x → x ≠ 0 → (k₀ : ℤ) ≤ |n| ∧ (n - k₀) % 2 = 0) ∨
        (lam = 0 ∧ ∀ x ∈ V, ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → x (g * archRealGLAt hw h) = x g)) := by
  by_cases hreal : ∀ v : InfinitePlace K, v.IsReal
  · exact AutomorphicForm.CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys hX hreal w hw lam hlam
  · push Not at hreal
    obtain ⟨v, hv⟩ := hreal
    exact AutomorphicForm.CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys hX
      ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 hv⟩ w hw lam hlam

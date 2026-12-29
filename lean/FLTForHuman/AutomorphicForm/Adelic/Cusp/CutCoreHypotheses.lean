/-
  The archimedean core hypotheses of a pure-weight vector in a cuspidal constituent's cut.

    For a vector `y` of `V ⊓ levelInvariantSubmodule N ⊓ archCutSubmodule tys` carrying a pure weight
    `nw v` at every real place, this packages the whole real-place input list used for the torus decay
    of its Whittaker coefficient: continuity, left `GL₂(K)`-invariance, the central character, the
    smoothness and continuity of every iterated flow derivative, the Whittaker growth bound, and the
    per-place real Casimir eigenvalues subject to Bargmann's trichotomy.  Two variants: a character
    hypothesis at each real place, and a pure-weight hypothesis (`HasArchCharacterAt₀`); the second is
    derived from the first through the archimedean weight decomposition and the trichotomy of
    `CasimirTrichotomy`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt_of_forall_isReal.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt_of_forall_isReal.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt.lean`.

  ## Port deltas

  * **One engine, no variant argument.**  The pin's two `main`s
    (`S_…_of_forall_isReal.lean:78`, `S_…_of_forall_hasArchCharacterAt.lean:78`) differ exactly in
    the `hreal` binder (`:78`, `:90`), in the `χ`/`χ'` family it builds to reach the two `ofChar`
    lemmas (`_of_forall_isReal:185-203` versus the pure-weight call at `:201`), and in the two
    premise calls that family feeds (`_of_forall_isReal:156`, `:202`, `:230`, `:241` versus the
    pure-weight form at `:155`, `:185`, `:218`, `:232`).  The pin's `_of_forall_isReal` row carries
    **all** of its twin's hypotheses and one more (`hreal`), so the twin's proof proves it verbatim:
    the port states the engine once, `main_engine`, with no variant argument at all, and both rows
    call it.  `hreal` is therefore not needed by any step of the proof — the trichotomy is applied
    in its unconditional form, the iteration in its pure-weight form — and row 4 discharges the
    binder with `have _ := hreal` (the `TOPIC-mathlib-drift` remedy for an unused statement binder;
    no binder, name, hypothesis or conclusion is touched).  This is the same read the order's
    trichotomy module applies to its own twin pair.
  * `rightTranslate_one` (pin `:34`) is **imported**, not restated: it is public in the port at
    `Cusp/CasimirBounds.lean:77` with the same statement.
  * `isLsXi_of_mem_cuspKFiniteSubmodule` (pin `:37`) is declared **public** here at the pin's
    `D`-indexed statement, on the manager's ruling: it is a pin-public declaration on this module's
    wire (`check_port` now reads `3 ok`, `scaffold_audit` `complete`).  The port's existing copy
    (`Cusp/CutSu2StringDecomposition.lean:78`) is `private` and is a *different, more general*
    statement over an abstract `(pins : CarrierPins K)`, so the two are not duplicates by statement
    and that file is not touched.  Its statement is written against the section `variable (K)`, the
    pin's own spelling: the checker extracts the statement without the section prefix, so inlining
    the `K` binder would report a `MISMATCH` (the `TOPIC-mathlib-drift` `variable … in` row).
  * The pin's two locals are `let`, not `set` (`n`, `Lop`): `set` abstracts every occurrence in the
    goal, which `TOPIC-mathlib-drift` records as a `whnf` blow-up on an `∃`-pack; `let` is
    transparent and the operators stay reducible, and the two `hfun` rewrites of the pin's `core`
    call sites then match the local `Lop` syntactically instead of through a `set` equation.
  * `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right` (the `v4.34` rename, `TOPIC-mathlib-drift`).
  * The pin's `core` hypothesis is stated in one "all places" form
    (`∀ v' hv', HasArchCharacterAt₀ K v' (archWeightCharAt hv' (if v' = v then n - 2 * εz * j else nw v' hv')) …`)
    instead of the pin's three conjuncts (membership, the other-place transport, the character at
    `w`): `core` only ever reads the transport at `m = nw v' hv'`, which is precisely what both
    variants supply, so the two `hmem` shapes of the pin collapse into one.  The pin's `core`
    conclusion, its `hq` parity contradiction, and the sign split at `lt_or_gt_of_ne` are
    transcribed unchanged.
  * The pin's `attribute [-instance]`/`attribute [-simp]` prelude, its `p2m_open`/`p2m_export`
    lines and its `P2M/Util` import are not transcribed (the pin's own build hygiene; not needed at
    `v4.34.0`).

  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt_of_forall_isReal.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt_of_forall_isReal.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutArchDerivatives
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightIterate
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutDerivBounds
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirEigenvalue
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirTrichotomy
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimir

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent

noncomputable section

namespace CutCoreHypotheses

/-- The pin's production pins at a compact set. -/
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

section LsXi

variable (K : Type) [Field K] [NumberField K]

/-- **Left invariance, the central character and continuity of a finite cusp vector.**  A vector of
`cuspKFiniteSubmodule` (the span of the right translates of the smooth cusp forms of the pins) is
`GL₂(K)`-left-invariant, transforms by `ξ` under the centre, and is continuous.

The pin states this `private` inside its `AutomorphicForm.CoreSupply25Cut` section
(`S_…_coreHypotheses_…_of_forall_isReal.lean:37`), but it is a pin-**public** declaration on this
module's wire, so the port declares it public at the pin's `D`-indexed statement.  The port's
existing copy (`private` in `Cusp/CutSu2StringDecomposition.lean`) is a *different, more general*
statement over an abstract `(pins : CarrierPins K)`, so the two are not duplicates: this one is the
production-pins form the two rows of this module consume. -/
theorem isLsXi_of_mem_cuspKFiniteSubmodule
    (D : Set (AdelicGL2 (𝓞 K) K))
    (ξ : (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
        (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).Z →* ℂˣ)
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : φ ∈ cuspKFiniteSubmodule K (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
        (fun v => heckeGen (𝓞 K) K v) (adelicBox K)) ξ) :
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g) ∧
    (∀ (z : (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
        (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).Z) (g : AdelicGL2 (𝓞 K) K),
        φ (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g) = ((ξ z : ℂˣ) : ℂ) * φ g) ∧
    Continuous φ := by
  refine Submodule.span_induction (p := fun φ _ =>
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g) ∧
    (∀ (z : (pinsOf K D).Z) (g : AdelicGL2 (𝓞 K) K),
        φ (centralScalar (𝓞 K) K (z : (AdeleRing (𝓞 K) K)ˣ) * g) = ((ξ z : ℂˣ) : ℂ) * φ g) ∧
    Continuous φ) ?_ ?_ ?_ ?_ hφ
  · rintro φ ⟨hsat, hcont, -⟩
    have h1 := hsat 1
    rw [AutomorphicForm.CuspidalConstituent.CasimirBounds.rightTranslate_one] at h1
    have hls := ((@AutomorphicForm.lsXiMemberAt_iff (𝓞 K) K _ _ _ _ _
      (pinsOf K D).mS (pinsOf K D).μ (pinsOf K D).Z ξ (pinsOf K D).D φ).mp h1.1.1).1
    exact ⟨hls.left_invariant, hls.central_transform, hcont⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => by simp, continuous_zero⟩
  · rintro u w - - ⟨hu1, hu2, hu3⟩ ⟨hw1, hw2, hw3⟩
    refine ⟨fun γ g => by simp only [Pi.add_apply, hu1, hw1], fun z g => ?_, hu3.add hw3⟩
    simp only [Pi.add_apply, hu2, hw2]; ring
  · rintro r u - ⟨hu1, hu2, hu3⟩
    refine ⟨fun γ g => by simp only [Pi.smul_apply, hu1], fun z g => ?_, hu3.const_smul r⟩
    simp only [Pi.smul_apply, smul_eq_mul, hu2]; ring

end LsXi

/-- The real-`SL₂(ℝ)` lowering operator `H - i(E + F⁻)` at a real place, with the sign `ε` of its
imaginary part kept as a parameter (`ε = 1` is the lowering, `ε = -1` the raising operator). -/
private abbrev Lop (K : Type) [Field K] [NumberField K] (v : InfinitePlace K) (hv : v.IsReal) (ε : ℝ) :
    (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
  fun z => archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z)

/-- **The archimedean core hypotheses of a pure-weight cut vector.**  For a vector `y` of the cut
`V ⊓ levelInvariantSubmodule N ⊓ archCutSubmodule tys` carrying the pure weight `nw v` at every real
place, this packages continuity, left `GL₂(K)`-invariance, the central character, the smoothness and
continuity of every iterated flow derivative, the Whittaker growth bound, and the per-place real
Casimir eigenvalues with Bargmann's trichotomy.

The positive branch of the trichotomy is the eigenvalue itself; the discrete branch runs the
`lower`/`raise` iteration of `CutWeightIterate` up to the lowest weight `M`, contradicts the weight
gap `k₀ ≤ |n|` if the `M + 1`-st iterate were non-zero, and bounds the `M`-th iterate by
`CutDerivBounds`; the trivial branch is the invariance the trichotomy supplies (pin `main`, `:78`,
and its twin `S_…_of_forall_isReal.lean:78`, which differ only in the `hreal` binder and in the
`ofChar`/pure-weight spelling of the same three premises — see `## Port deltas`). -/
private theorem main_engine
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (ξ : (pinsOf K (coverSet K c u d₁ d₂ T)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (pinsOf K (coverSet K c u d₁ d₂ T)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : ArchTypeFamily K)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ cutOf K (coverSet K c u d₁ d₂ T) V N tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (nw : ∀ v : InfinitePlace K, v.IsReal → ℤ)
    (hyn : ∀ (v : InfinitePlace K) (hv : v.IsReal), HasArchCharacterAt₀ K v (archWeightCharAt hv (nw v hv)) y) :
    Continuous y ∧
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), y (globalPoints (𝓞 K) K γ * g) = y g) ∧
    (∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      y (centralScalar (𝓞 K) K z * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y g) ∧
    (∀ (v : InfinitePlace K) (hv : v.IsReal) (l : List ArchDir),
      IsArchSmoothAt hv (l.foldr (archDerivAt hv) y) ∧ Continuous (l.foldr (archDerivAt hv) y)) ∧
    (∃ C₀ : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      ‖whittakerCoefficient K (pinsOf K (coverSet K c u d₁ d₂ T))
        (NumberField.StandardAddChar.stdAddChar K) y 1 g‖ ≤
        C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∧
    ∃ lam : ∀ v : InfinitePlace K, v.IsReal → ℝ,
      (∀ (v : InfinitePlace K) (hv : v.IsReal), archCasimirAt hv y = ((lam v hv : ℝ) : ℂ) • y) ∧
      ∀ (v : InfinitePlace K) (hv : v.IsReal),
        0 < lam v hv ∨
        (∃ (ε : ℝ) (k₀ M : ℕ), (ε = 1 ∨ ε = -1) ∧ 2 ≤ k₀ ∧
          lam v hv = ((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) ∧
          ((nw v hv : ℤ) : ℝ) = ε * (k₀ + 2 * M) ∧ (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M + 1] y = 0 ∧
          ∃ Mgr : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
            ‖whittakerCoefficient K (pinsOf K (coverSet K c u d₁ d₂ T))
              (NumberField.StandardAddChar.stdAddChar K) ((fun z : AdelicGL2 (𝓞 K) K → ℂ =>
              archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M] y) 1
              g‖ ≤
              Mgr * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∨
        (lam v hv = 0 ∧ ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → y (g * archRealGLAt hv h) = y g) := by
  classical
  have hyV : y ∈ V := hy.1.1
  obtain ⟨hleft, hcent, hcontY⟩ :=
    isLsXi_of_mem_cuspKFiniteSubmodule K (coverSet K c u d₁ d₂ T) ξ (hV.1.le hyV)
  refine ⟨hcontY, hleft, fun z g => hcent ⟨z, Subgroup.mem_top z⟩ g, fun v hv l =>
    AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys y hy v hv l,
    AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy w₀ hξ, ?_⟩

  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨fun _ _ => 1, fun v hv => ?_, fun v hv => Or.inl one_pos⟩
    have h0 : archCasimirAt hv (0 : AdelicGL2 (𝓞 K) K → ℂ) = 0 := archCasimirAt_const hv 0
    rw [h0, smul_zero]

  have hX : cutOf K (coverSet K c u d₁ d₂ T) V N tys ≠ ⊥ := by
    intro h; apply hy0; have h' := hy; rw [h] at h'; exact (Submodule.mem_bot ℂ).1 h'
  have hCAS := fun (v : InfinitePlace K) (hv : v.IsReal) =>
    AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX v hv
  choose lamC hlamC using hCAS
  have hlam' : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∀ x ∈ V,
      IsArchSmoothAt hv x ∧ archCasimirAt hv x = lamC v hv • x :=
    fun v hv x hx => ⟨(hlamC v hv x hx).1, (hlamC v hv x hx).2.2.2⟩
  have hUNIT := fun (v : InfinitePlace K) (hv : v.IsReal) =>
    AutomorphicForm.CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys hX v hv (lamC v hv) (hlam' v hv)
  have hreC : ∀ (v : InfinitePlace K) (hv : v.IsReal), lamC v hv = (((lamC v hv).re : ℝ) : ℂ) :=
    fun v hv => Complex.ext (by simp) (by simp [(hUNIT v hv).1])
  refine ⟨fun v hv => (lamC v hv).re, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← hreC]; exact (hlamC v hv y hyV).2.2.2

  rcases (hUNIT v hv).2 with hA | ⟨k₀, hk₀, hlamB, hwt⟩ | ⟨hlam0, hinv⟩
  · exact Or.inl hA
  · right; left
    let n : ℤ := nw v hv
    obtain ⟨hk₀n, hpar⟩ := hwt n N tys y hN hy (fun v' hv' => ⟨nw v' hv', hyn v' hv'⟩) (hyn v hv) hy0
    obtain ⟨M, hM⟩ : ∃ mm : ℕ, (|n| : ℤ) = k₀ + 2 * (mm : ℤ) := by
      have hev : (2 : ℤ) ∣ (|n| - k₀) := by
        have h2 : (2 : ℤ) ∣ (n - k₀) := Int.dvd_of_emod_eq_zero hpar
        rcases abs_choice n with h | h
        · rwa [h]
        · rw [h]; have : -n - (k₀ : ℤ) = -(n - k₀) - 2 * k₀ := by ring
          rw [this]; exact dvd_sub (dvd_neg.2 h2) (dvd_mul_right 2 _)
      obtain ⟨q, hq⟩ := hev
      refine ⟨q.toNat, ?_⟩
      have hq0 : 0 ≤ q := by omega
      rw [Int.toNat_of_nonneg hq0]; omega
    have hn0 : n ≠ 0 := by intro h; rw [h] at hk₀n; simp at hk₀n; omega
    have hlamR : (lamC v hv).re = ((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) := by
      have : lamC v hv = ((((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) : ℝ) : ℂ) := by
        rw [hlamB]; push_cast; ring
      rw [this, Complex.ofReal_re]
    have hynv : HasArchCharacterAt₀ K v (archWeightCharAt hv (nw v hv)) y := hyn v hv
    have hG := AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys v hv y hy
      (fun v' hv' => ⟨nw v' hv', hyn v' hv'⟩) (nw v hv) hynv
    -- the lowest weight of the discrete series, in the two signs of `n`
    have core : ∀ (ε : ℝ) (εz : ℤ), (εz : ℝ) = ε → (ε = 1 ∨ ε = -1) → (εz = 1 ∨ εz = -1) →
        n = εz * ((k₀ : ℤ) + 2 * (M : ℤ)) →
        (∀ j : ℕ,
          (∃ tys' : ArchTypeFamily K, (Lop K v hv ε)^[j] y ∈ cutOf K (coverSet K c u d₁ d₂ T) V N tys') ∧
          ∀ (v' : InfinitePlace K) (hv' : v'.IsReal),
            HasArchCharacterAt₀ K v' (archWeightCharAt hv'
              (if v' = v then n - 2 * εz * (j : ℤ) else nw v' hv')) ((Lop K v hv ε)^[j] y)) →
        ∃ (ε : ℝ) (k₀ M : ℕ), (ε = 1 ∨ ε = -1) ∧ 2 ≤ k₀ ∧
          (lamC v hv).re = ((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) ∧
          ((nw v hv : ℤ) : ℝ) = ε * (k₀ + 2 * M) ∧ (Lop K v hv ε)^[M + 1] y = 0 ∧
          ∃ Mgr : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
            ‖whittakerCoefficient K (pinsOf K (coverSet K c u d₁ d₂ T))
              (NumberField.StandardAddChar.stdAddChar K) ((Lop K v hv ε)^[M] y) 1 g‖ ≤
              Mgr * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2) := by
      intro ε εz hεε hε hεz hnz hmem
      have hnR : (n : ℝ) = ε * (k₀ + 2 * M) := by rw [← hεε]; exact_mod_cast hnz
      have hlow : (Lop K v hv ε)^[M + 1] y = 0 := by
        by_contra hx
        obtain ⟨⟨tys₁, hmem₁⟩, hchar⟩ := hmem (M + 1)
        have hxχ : HasArchCharacterAt₀ K v
            (archWeightCharAt hv (n - 2 * εz * ((M + 1 : ℕ) : ℤ))) ((Lop K v hv ε)^[M + 1] y) := by
          have h := hchar v hv
          rwa [ite_eq_left rfl] at h
        have h := (hwt (n - 2 * εz * ((M + 1 : ℕ) : ℤ)) N tys₁ _ hN hmem₁
          (fun v' hv' => ⟨if v' = v then n - 2 * εz * ((M + 1 : ℕ) : ℤ) else nw v' hv', hchar v' hv'⟩)
          hxχ hx).1
        have hq : n - 2 * εz * ((M + 1 : ℕ) : ℤ) = εz * ((k₀ : ℤ) - 2) := by
          rw [hnz]; push_cast; ring
        rw [hq] at h
        have hk2 : (0 : ℤ) ≤ (k₀ : ℤ) - 2 := by omega
        rcases hεz with h1 | h1 <;> subst h1
        · rw [one_mul, abs_of_nonneg hk2] at h; omega
        · rw [neg_one_mul, abs_neg, abs_of_nonneg hk2] at h; omega
      obtain ⟨tysM, hmemM⟩ := (hmem M).1
      obtain ⟨MW, hMW⟩ :=
        AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
          K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tysM V hV ((Lop K v hv ε)^[M] y) hmemM w₀ hξ
      exact ⟨ε, k₀, M, hε, hk₀, hlamR, hnR, hlow, MW, hMW⟩

    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have habs : |n| = -n := abs_of_neg hneg
      have hfun : Lop K v hv (-1) = (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z + Complex.I • (archDerivAt hv .E z + archDerivAt hv .Fm z)) := by
        funext z
        simp only [Lop]
        push_cast
        rw [neg_one_mul, neg_smul, sub_neg_eq_add]
      exact core (-1) (-1) (by norm_num) (Or.inr rfl) (Or.inr rfl)
        (by rw [habs] at hM; omega) (by
          intro j
          obtain ⟨⟨tys₁, hmem₁⟩, hoth, hxat⟩ := hG.2 j
          refine ⟨⟨tys₁, ?_⟩, ?_⟩
          · rw [hfun]; exact hmem₁
          · intro v' hv'
            by_cases hvv : v' = v
            · subst hvv
              rw [ite_eq_left rfl, show n - 2 * (-1 : ℤ) * (j : ℤ) = n + 2 * (j : ℤ) by ring, hfun]
              exact hxat
            · rw [ite_eq_right hvv, hfun]
              exact hoth v' hv' (nw v' hv') hvv (hyn v' hv'))
    · have habs : |n| = n := abs_of_pos hpos
      have hfun : Lop K v hv 1 = (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - Complex.I • (archDerivAt hv .E z + archDerivAt hv .Fm z)) := by
        funext z
        simp only [Lop]
        push_cast
        rw [one_mul]
      exact core 1 1 (by norm_num) (Or.inl rfl) (Or.inl rfl)
        (by rw [habs] at hM; omega) (by
          intro j
          obtain ⟨⟨tys₁, hmem₁⟩, hoth, hxat⟩ := hG.1 j
          refine ⟨⟨tys₁, ?_⟩, ?_⟩
          · rw [hfun]; exact hmem₁
          · intro v' hv'
            by_cases hvv : v' = v
            · subst hvv
              rw [ite_eq_left rfl, show n - 2 * (1 : ℤ) * (j : ℤ) = n - 2 * (j : ℤ) by ring, hfun]
              exact hxat
            · rw [ite_eq_right hvv, hfun]
              exact hoth v' hv' (nw v' hv') hvv (hyn v' hv'))
  · right; right
    refine ⟨?_, fun g h hh => hinv y hyV g h hh⟩
    show (lamC v hv).re = 0
    rw [hlam0]; simp

end CutCoreHypotheses

theorem AutomorphicForm.CuspidalConstituent.coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt_of_forall_isReal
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
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (nw : ∀ v : InfinitePlace K, v.IsReal → ℤ)
    (hyn : ∀ (v : InfinitePlace K) (hv : v.IsReal), HasArchCharacterAt₀ K v (archWeightCharAt hv (nw v hv)) y) :
    Continuous y ∧
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), y (globalPoints (𝓞 K) K γ * g) = y g) ∧
    (∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      y (centralScalar (𝓞 K) K z * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y g) ∧
    (∀ (v : InfinitePlace K) (hv : v.IsReal) (l : List ArchDir),
      IsArchSmoothAt hv (l.foldr (archDerivAt hv) y) ∧ Continuous (l.foldr (archDerivAt hv) y)) ∧
    (∃ C₀ : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              g‖ ≤
        C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∧
    ∃ lam : ∀ v : InfinitePlace K, v.IsReal → ℝ,
      (∀ (v : InfinitePlace K) (hv : v.IsReal), archCasimirAt hv y = ((lam v hv : ℝ) : ℂ) • y) ∧
      ∀ (v : InfinitePlace K) (hv : v.IsReal),
        0 < lam v hv ∨
        (∃ (ε : ℝ) (k₀ M : ℕ), (ε = 1 ∨ ε = -1) ∧ 2 ≤ k₀ ∧ lam v hv = ((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) ∧
          ((nw v hv : ℤ) : ℝ) = ε * (k₀ + 2 * M) ∧ (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M + 1] y = 0 ∧
          ∃ Mgr : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
            ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) ((fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M] y) 1
              g‖ ≤
              Mgr * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∨
        (lam v hv = 0 ∧ ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → y (g * archRealGLAt hv h) = y g) := by
  -- `hreal` is a hypothesis the statement carries and no proof step needs: the pure-weight data
  -- of `hyn` already supplies every premise (see `## Port deltas`).
  have _ := hreal
  exact CutCoreHypotheses.main_engine K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys y hy w₀ hξ nw hyn

theorem AutomorphicForm.CuspidalConstituent.coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt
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
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (nw : ∀ v : InfinitePlace K, v.IsReal → ℤ)
    (hyn : ∀ (v : InfinitePlace K) (hv : v.IsReal), HasArchCharacterAt₀ K v (archWeightCharAt hv (nw v hv)) y) :
    Continuous y ∧
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), y (globalPoints (𝓞 K) K γ * g) = y g) ∧
    (∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      y (centralScalar (𝓞 K) K z * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y g) ∧
    (∀ (v : InfinitePlace K) (hv : v.IsReal) (l : List ArchDir),
      IsArchSmoothAt hv (l.foldr (archDerivAt hv) y) ∧ Continuous (l.foldr (archDerivAt hv) y)) ∧
    (∃ C₀ : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              g‖ ≤
        C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∧
    ∃ lam : ∀ v : InfinitePlace K, v.IsReal → ℝ,
      (∀ (v : InfinitePlace K) (hv : v.IsReal), archCasimirAt hv y = ((lam v hv : ℝ) : ℂ) • y) ∧
      ∀ (v : InfinitePlace K) (hv : v.IsReal),
        0 < lam v hv ∨
        (∃ (ε : ℝ) (k₀ M : ℕ), (ε = 1 ∨ ε = -1) ∧ 2 ≤ k₀ ∧ lam v hv = ((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) ∧
          ((nw v hv : ℤ) : ℝ) = ε * (k₀ + 2 * M) ∧ (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M + 1] y = 0 ∧
          ∃ Mgr : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
            ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) ((fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M] y) 1
              g‖ ≤
              Mgr * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∨
        (lam v hv = 0 ∧ ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
          Matrix.GeneralLinearGroup.det h = 1 → y (g * archRealGLAt hv h) = y g) := by
  exact CutCoreHypotheses.main_engine K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys y hy w₀ hξ nw hyn

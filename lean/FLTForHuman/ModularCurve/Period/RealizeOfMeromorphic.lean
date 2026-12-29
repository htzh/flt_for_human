/-
The `realizeOf` engine shared by the `ℍ`-rows behind the last consumer: the bridge to the
ported `Pres` calculus, and the two meromorphic facts the `realizeOf · deriv` row needs that no
ported module states.

The pin re-states the `qL`/`Pres`/`realize_*` prelude inside every `ℍ`-row file, so each of those
rows looked like a fresh transcription.  The port already has that prelude, public, in
`ModularCurve.UnramifiedGamma` (`ModularCurve/X1/JqRamification.lean`), stated for the choice
function `UnramifiedGamma.realizeG`; `realizeOf_eq_realizeG` below records that `realizeG` **is**
`realizeOf` (the same `if H : ∃ p, …` term, so the identity is `rfl`).  Every `UnramifiedGamma`
prelude row is therefore usable verbatim at `realizeOf`, with no adapter: the only difference in
the hypotheses is the pin's `[Fact (ModularGroup.T ∈ Γ)]`, discharged by `Fact.out`.

What is *not* in the tree, and is landed here:

* `eventually_differentiableAt_of_realizeOf` — `realizeOf Γ x` is differentiable in a punctured
  neighbourhood of `τ` as soon as `x` has a presentation, the pin's `eventually_differentiableAt_rz`;
* `exists_eventuallyEq_zpow_mul` — the `(z - τ) ^ n * g` form of a finite meromorphic order, the
  pin's `exists_eventuallyEq_zpow_mul`, stated at an arbitrary meromorphic function (the pin's is
  the special case `f = rz Γ y` and `n = ramification τ * ord y`, through
  `ComplexPlaceDictionaryOf.meromorphicOrderAt_realizeOf`).

`rz`, `pres` and `meromorphicAt_rz` are the pin's spellings of rows that already exist: `rz` is
`realizeOf Γ · (ofComplex ·)` by definition, `pres` is the port's `UnramifiedGamma.exists_pres`
under the cast `F₀ = qExpFunctionFieldC ℚ Γ`, and `meromorphicAt_rz` is
`UnramifiedGamma.meromorphicAt_realize`.  The germ-ring block (`Gm`, `germ`, `φ`, `δ`) is not
stated here either: it is one filter-generic engine, `ModularCurve.GermRing` in
`ModularCurve/LevelN/Differentials.lean`, instantiated by `HolDiff` at `codiscreteWithin 𝕌` and by
`Period/RealizeOfDerivResidue.lean` at `𝓝[≠] τ`.

FLT provenance, pinned `aa2d8b3`:
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH.lean>

spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH.lean
-/
module

public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.X1.JqRamification
public import FLTForHuman.ModularCurve.LevelN.Differentials
public import FLTForHuman.ModularCurve.RamificationEqCardStabilizer

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold

namespace ModularCurve

namespace ComplexPlaceDictionaryOf

namespace RealizeDerivOfAux

variable {Γ : Subgroup SL(2, ℤ)}

/-- `realizeOf` is the port's `UnramifiedGamma.realizeG`: both are the same choice term, with the
presentation predicate written through the abbreviation `qL`. -/
theorem realizeOf_eq_realizeG (x : LaurentSeries ℂ) (τ : ℍ) :
    ModularCurve.realizeOf Γ x τ = UnramifiedGamma.realizeG (Γ := Γ) x τ := rfl

/-- A Laurent series with a presentation is differentiable at every point near `τ`.  The pin's
`eventually_differentiableAt_rz`, at the presentation instead of at the field element. -/
theorem eventually_differentiableAt_of_realizeOf [hT : Fact (ModularGroup.T ∈ Γ)]
    {x : LaurentSeries ℂ} (P : UnramifiedGamma.Pres Γ x) (τ : ℍ) :
    ∀ᶠ z in 𝓝[≠] (τ : ℂ),
      DifferentiableAt ℂ (fun w : ℂ => ModularCurve.realizeOf Γ x (ofComplex w)) z := by
  have h1 : ∀ᶠ z in 𝓝[≠] (τ : ℂ),
      (fun w : ℂ => ModularCurve.realizeOf Γ x (ofComplex w)) =ᶠ[𝓝 z]
        fun w : ℂ => (P.g : ℍ → ℂ) (ofComplex w) / (P.h : ℍ → ℂ) (ofComplex w) :=
    LevelN.HolDiff.eventually_eventuallyEq_nhds (UnramifiedGamma.realize_eventuallyEq hT.out P τ)
  have h2 : ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im :=
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  filter_upwards [h1, h2,
    UnramifiedGamma.eventually_ne_zero_ofComplex P.h P.h_ne τ] with z hz him hh
  have hτ' : ((ofComplex z : ℍ) : ℂ) = z := by rw [ofComplex_apply_of_im_pos him]
  have hg := UnramifiedGamma.analyticAt_comp_ofComplex P.g (ofComplex z)
  have hh' := UnramifiedGamma.analyticAt_comp_ofComplex P.h (ofComplex z)
  rw [hτ'] at hg hh'
  exact (hg.div hh' hh).differentiableAt.congr_of_eventuallyEq hz

/-- A meromorphic function of finite order `n` at `τ` is `(z - τ) ^ n * g` near `τ` with `g`
analytic and non-vanishing.  The pin's `exists_eventuallyEq_zpow_mul`, at a general function. -/
theorem exists_eventuallyEq_zpow_mul_of_meromorphicOrderAt {f : ℂ → ℂ} {τ : ℂ} {n : ℤ}
    (hm : MeromorphicAt f τ)
    (h : meromorphicOrderAt f τ = (n : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ ∧ g τ ≠ 0 ∧
      f =ᶠ[𝓝[≠] τ] fun z : ℂ => (z - τ) ^ n * g z := by
  obtain ⟨g, hg, hg0, heq⟩ := (meromorphicOrderAt_eq_int_iff hm).mp h
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [heq] with z hz
  rwa [smul_eq_mul] at hz

section Presentation

local notation "CF" => RamEqCard.CF

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
  [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)] [hT : Fact (ModularGroup.T ∈ Γ)]

/-- The pin's `rz`: `realizeOf` read at the point `ofComplex z`. -/
abbrev rz (x : CF F₀) : ℂ → ℂ :=
  fun z : ℂ => ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)

/-- The pin's `pres`, taken from the port's existence row: a presentation of `x` as a ratio of
two `q`-expansions of modular forms at the base-changed field `F₀`. -/
def pres (x : CF F₀) : UnramifiedGamma.Pres Γ (x : LaurentSeries ℂ) :=
  Classical.choice (UnramifiedGamma.exists_pres hT.out (x : LaurentSeries ℂ) (hF₀.out ▸ x.2))

omit [Γ.FiniteIndex] in
/-- Every element of the function field is meromorphic at every point of `ℍ`, through its
presentation; the pin's `meromorphicAt_rz`. -/
theorem meromorphicAt_rz (x : CF F₀) (τ : ℍ) : MeromorphicAt (rz Γ x) (τ : ℂ) :=
  UnramifiedGamma.meromorphicAt_realize hT.out (pres Γ x) τ

omit [Γ.FiniteIndex] in
/-- The order law of the dictionary, in `(z - τ) ^ n * g` form: the pin's
`exists_eventuallyEq_zpow_mul`. -/
theorem exists_eventuallyEq_zpow_mul (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) {y : CF F₀}
    (hy : y ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧ g τ ≠ 0 ∧
      rz Γ y =ᶠ[𝓝[≠] (τ : ℂ)]
        fun z => (z - τ) ^ ((D.ramification τ : ℤ) * (D.pt τ).ord y) * g z := by
  have h := (meromorphicOrderAt_eq_int_iff (meromorphicAt_rz Γ y τ)).mp
    (D.meromorphicOrderAt_realizeOf τ y hy)
  obtain ⟨g, hg, hg0, heq⟩ := h
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [heq] with z hz
  rwa [smul_eq_mul] at hz

end Presentation

end RealizeDerivOfAux

end ComplexPlaceDictionaryOf

end ModularCurve

end

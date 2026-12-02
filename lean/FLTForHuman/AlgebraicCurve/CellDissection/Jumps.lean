/-
The jump family of the dissection: the jump of a primitive across an edge, the path-integral
correction it produces, and the Kirchhoff/Dirichlet vanishing on the dual tree.

The statements are transcribed verbatim from the pinned FLT proof (`anthropics/fermats-last-theorem`,
`aa2d8b3`); only the proof bodies are the port's.

Both pin `S_` files are carried whole (2,307 lines), their helpers `private` under the namespace
`JumpsProof`: the arc/edge prelude, the chart-patch lemma `sub_sub_mem_of_atlas`, the local-primitive
comparison `hasDerivAt_coordPrimitive` / `eventually_sub_eq_of_hasDerivAt`, the cell bookkeeping
(`badSet`, `cellOf`, `gvec`, `Gchart`, `PrimData`, `IsJump`), the cell residue identity
`cell_residue_identity`, the book identity `book`, and the normalisation engine `exists_primData` /
`exists_isJump` / `exists_normalising_const` feeding `exists_normalised`.  Only the two headlines are
public.

Reused, not re-proved (the premises of the set):

* `AlgebraicCurve.coeffIn_local_calculus` (`CellDissection/LocalCalculus.lean`) — the chart law the
  pin's `coeff_comp_mul_deriv` (file 1) is a one-line corollary of, and the source of the four
  `coeffIn` facts below;
* `Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue` (`CellDissection/Residue.lean`) — the
  radial residue theorem, which is what `cell_residue_identity` splits (`2πi·Σ res` of the poles in a
  cell);
* the arc/edge prelude of the same pin family, landed by the `Z2` set in
  `CellDissection/Residue.lean` as public `CellPeriods.{loop_eq, loop'_eq, loop_mem_K, arc_lt, gθ,
  gθd, gθ_eq_gθd, bdry_mem, arc_twin, coeff_apply_self, coeff_mul_deriv, analyticAt_transition,
  continuousAt_coeff, continuousOn_gθd, edge_pair}` — the pin's shared prelude, transcribed there
  from `S_AlgebraicCurve_CellDissection_exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt`; this
  module carries no second copy of it (notably `edge_pair`, the edge computation the second row is
  built on);
* `AlgebraicCurve.RadialRegion.exists_isOpen_starConvex_subset` (`RadialRegion/IsOpenStarConvex.lean`)
  and the engine lemmas `CellPeriods.{periodic_apply_arg, isCompact_K}`
  (`RadialRegion/Engine/IsOpenStarConvex.lean`) — the star-convex chart neighbourhood `exists_primData`
  integrates over, and the compactness/boundary facts;
* `Complex.exists_hasDerivAt_of_starConvex` (`ModularForms/Analytic/StarConvexPrimitive.lean`) — the
  primitive on the star-convex chart image;
* `Cell.hKt` (`Defs/CellDissection.lean`) is the pin's `Cell.hKU`, and its `Cell.hUt` is the identity,
  so the pin's `Cell.U`/`hU`/`hKU`/`hUt` prelude is not carried here (per the `Y4` note it belongs to
  `exists_pairedCellFamily`); `Cell.analytic` / `Cell.deriv_ne` / `Cell.interior'` / `Cell.bdry` /
  `Cell.bdryIntegrand`, `CellDissection.{arcOf, edgeInt, side_bij, arc_rev, inter, cover}` are the
  definition file's.

Promotions (authorised by the work order, `private` dropped in place, names kept, in
`CellDissection/LocalCalculus.lean`): `CellCoeffProof.local_inverse`, `CellCoeffProof.coeff_eq_near`,
`CellCoeffProof.coeff_simple_pole`, `CellCoeffProof.coeff_comp_mul_deriv`, and the root-level
`analyticAt_dslope`.  Every one of them is a row of that module's own pin file
(`S_AlgebraicCurve_coeffIn_local_calculus.lean`) with the pin's statement, so the checker reads them
as five more `ok` rows there.  The pin's own `coeff_comp_mul_deriv` of file 1 is that lemma.

The pin's `analyticAt_of_hasDerivAt` is not declared here: its two uses in
`cell_residue_identity` are inlined (`CellDissection/Crossing.lean` already carries that row
publicly, so a private second copy would only be a `dedup` cluster).  The one remaining `dedup`
overlap with a landed module is the pin's `arcOf` pair `side_arcOf`/`arcOf_side`, which
`CellDissection/ArcValues.lean` holds `private`: promoting those two would mismatch, because the
pin spells them `arcOf 𝒟 …` through its own abbrev and the port spells them `𝒟.arcOf …`, so the
`arcOf`-spelling decision is the wave-close `dedup` pass, not this module's.

Adapted to Lean `v4.34.0`: the pin's `dif_pos`/`if_neg`/`if_true` are `dite_eq_left`/`ite_eq_right`/
`ite_true` (deprecated in this toolchain); the pin's `γ`-based norm identities are read off
`RadialRegion.loop` directly (`norm_loop_sub`, `r_arg_loop`).  Neither pin file contains a `π` binder,
so the `π`→`pi` rename does not arise here.  Nothing else in the two bodies needed changing.

The third row (`S_AlgebraicCurve_CellDissection_jump_kirchhoff_and_wordFormula_of_primitives`,
1,314 pin lines) is carried below the two landed ones, in a second `JumpsProof` block: the per-arc
fundamental theorem `arc_ftc`, the Kirchhoff law `jump_kirchhoff` / `jumps_kirchhoff`, the span
forms `closure_jumps_le` / `closure_jumps_le_zv`, the arc values `Avec` / `Bvec` / `Ivec` with
`Bvec_sub_Avec` / `jump_eq_Bvec_sub_Avec`, the linking lemmas `gvec_eq_of_link` /
`Bvec_eq_gvec` / `Avec_eq_gvec` / `corner`, the word identity `word_identity`, and the chord
counting matrix `wordChain` / `wordMatrix` with `sum_chain_smul` /
`sum_word_eq_sum_wordChain` / `jump_formula`; the span lemma `image_finset_eq_range_jc` is the one
row of it that sits at the root, because the headline's second conjunct consumes it.  Every new
helper is `private`, like the 45 above.

Reused instead of re-ported: the pin's whole `Arc` / `Edge` / `Global` prelude, which is here
already (rows 1–2: `loop_eq`, `loop'_eq`, `loop_mem_K`, `arc_lt`, `bdry_mem`, `gθ`, `gθd`,
`gθ_eq_gθd`, `arc_twin`, `continuousOn_gθd`, `side_arcOf` / `arcOf_side`, `arcInt`,
`minusArc_integral`) or in the shared prelude module `CellDissection/Prelude.lean`
(`hasDerivAt_γ`, `exp_mul_I_add_two_pi`).  So this row adds exactly one prelude lemma (`arc_ftc`)
and no second copy of the rest; the pin's `loop_add_two_pi` / `bdry_add_two_pi` are inlined at
their single use site in `jump_kirchhoff` rather than re-declared.  **No promotion was needed for
this row.**  The pin's `FlowDecomp` is not declared either: both of its instantiations are spelled
out (`∀ f, (∀ w, …) → ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j`), which is how the frozen statement
spells them, so no name is re-used and no generic `AddCommGroup` copy appears.

`dedup` overlap of this row, for the wave-close pass: `wordChain`, `wordMatrix`, `zv` and
`sum_chain_smul` / `sum_word_eq_sum_wordChain` carry the same mathematics as the `private` family
of `CellDissection/ArcValues.lean` (`wordChain`, `wordChain_of_mem`, `wordMatrix`,
`wordMatrix_of_not_mem`, `FlowDecomp`, `zvA`, `sum_chain_smulA`, `sum_word_eq_sum_wordChainA`), and
`endV` / `startV` are ArcValues' `cellEndV` / `cellStartV` (and, under those names, the public
`endV` / `startV` of `CellDissection/PeriodsResidues.lean` — the pin declares the pair in both
files).
That family is generic over ArcValues' abstract `ArcValues` package, whose instantiation at
this row's concrete `Avec` / `Bvec` / `Ivec` would need hypotheses (a rotation bijection `rot`
with `ev ⟨C, k⟩ = sv ⟨C, rot k⟩`, and injectivity of the start vertices inside a cell) that the pin does not prove anywhere and that this row does not
need — its proof runs the telescoping sum over the cell boundary instead.  Sharing the two bodies
therefore needs a promotion pass over `ArcValues.lean` plus those two hypotheses, not a copy of the
row.  `image_finset_eq_range_jc` has the same-shape twin `image_finset_eq_range_comb` there for the
same reason.

Adapted for this row: `dif_pos` → `dite_eq_left` in the headline's span step; `if_true` →
`ite_true` in `jump_kirchhoff` / `gvec_eq_of_link`; `CellPeriods.arcInt` is named explicitly where
`minusArc_integral`'s statement is unfolded (`this`'s `arcInt` is the prelude's, not this module's
`private` twin).

spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_exists_int_pathIntegral_sub_primitive_eq_sum_jump.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_exists_int_pathIntegral_sub_primitive_eq_sum_jump.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_exists_primitives_jump_eq_zero_of_dualTree.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_exists_primitives_jump_eq_zero_of_dualTree.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_jump_kirchhoff_and_wordFormula_of_primitives.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_jump_kirchhoff_and_wordFormula_of_primitives.lean
-/

import FLTForHuman.AlgebraicCurve.CellDissection.Combinatorics
import FLTForHuman.AlgebraicCurve.CellDissection.LocalCalculus
import FLTForHuman.AlgebraicCurve.CellDissection.Residue
import FLTForHuman.AlgebraicCurve.Defs.CellDissection
import FLTForHuman.AlgebraicCurve.RadialRegion.IsOpenStarConvex
import FLTForHuman.ModularForms.Analytic.StarConvexPrimitive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Complex MeasureTheory Set Filter intervalIntegral
open scoped Manifold ContDiff Topology Real Interval

universe u v

open CellPeriods

namespace JumpsProof

/-! ## Compactness of carriers and arcs -/

section CellTop

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

private theorem continuous_loop (R : RadialRegion) : Continuous R.loop := by
  have hcont := R.hcont
  unfold RadialRegion.loop
  fun_prop

private theorem isCompact_arcSet (R : RadialRegion) (k : Fin R.N) : IsCompact (R.arcSet k) :=
  isCompact_Icc.image (continuous_loop R)

private theorem isCompact_carrier (C : Cell F) : IsCompact C.carrier :=
  (RadialRegion.CellPeriods.isCompact_K C.R).image_of_continuousOn
    (C.ζ.continuousOn_symm.mono fun _ hz => C.hKt hz)

private theorem isCompact_arc (C : Cell F) (k : Fin C.R.N) : IsCompact (C.arc k) :=
  (isCompact_arcSet C.R k).image_of_continuousOn
    (C.ζ.continuousOn_symm.mono fun _ ⟨s, _, hs⟩ => hs ▸ C.hKt (loop_mem_K C.R s))

private theorem isClosed_carrier [T2Space (Place ℂ F)] (C : Cell F) : IsClosed C.carrier :=
  (isCompact_carrier C).isClosed

private theorem isClosed_arc [T2Space (Place ℂ F)] (C : Cell F) (k : Fin C.R.N) :
    IsClosed (C.arc k) :=
  (isCompact_arc C k).isClosed

end CellTop

/-! ## The side/arc bookkeeping -/

section Sides

variable {F : Type u} [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)]
  [ChartedSpace ℂ (Place ℂ F)]

private theorem side_arcOf (𝒟 : CellDissection F) (q : 𝒟.ιE × Bool) :
    𝒟.side (𝒟.arcOf q).1 (𝒟.arcOf q).2 = q :=
  Function.surjInv_eq (f := fun p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) => 𝒟.side p.1 p.2)
    𝒟.side_bij.surjective q

private theorem arcOf_side (𝒟 : CellDissection F) (p : Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) :
    𝒟.arcOf (𝒟.side p.1 p.2) = p :=
  Function.leftInverse_surjInv 𝒟.side_bij p

end Sides

/-! ## Two arcs that are the same edge have the same carrier -/

section Link

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

private theorem arc_subset_of_arc_rev (𝒟 : CellDissection F) (C : 𝒟.ιC)
    (k : Fin (𝒟.cell C).R.N) (C' : 𝒟.ιC) (k' : Fin (𝒟.cell C').R.N)
    (he : (𝒟.side C k).1 = (𝒟.side C' k').1) (h1 : (𝒟.side C k).2 = true)
    (h2 : (𝒟.side C' k').2 = false) : (𝒟.cell C').arc k' = (𝒟.cell C).arc k := by
  obtain ⟨ψ, hanti, hC1, hψa, hψb, hbd⟩ := 𝒟.arc_rev C k C' k' he h1 h2
  have hab := arc_lt (𝒟.cell C).R k
  have hab' := arc_lt (𝒟.cell C').R k'
  have hcont : ContinuousOn ψ ((𝒟.cell C').R.arcIcc k') := hC1.continuousOn

  have hmaps : ∀ t ∈ (𝒟.cell C').R.arcIcc k', ψ t ∈ (𝒟.cell C).R.arcIcc k := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [← hψb]; exact hanti.antitoneOn ht (right_mem_Icc.2 hab'.le) ht.2
    · rw [← hψa]; exact hanti.antitoneOn (left_mem_Icc.2 hab'.le) ht ht.1
  have hsurj : ∀ s ∈ (𝒟.cell C).R.arcIcc k, ∃ t ∈ (𝒟.cell C').R.arcIcc k', ψ t = s := by
    intro s hs
    have := intermediate_value_Icc' hab'.le hcont
    rw [hψa, hψb] at this
    exact this hs
  apply Subset.antisymm
  · rintro x ⟨z, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨(𝒟.cell C).R.loop (ψ t), ⟨ψ t, hmaps t ht, rfl⟩, ?_⟩
    exact (hbd t ht).symm
  · rintro x ⟨z, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hsurj s hs
    exact ⟨(𝒟.cell C').R.loop t, ⟨t, ht, rfl⟩, hbd t ht⟩

private theorem arc_eq_of_side (𝒟 : CellDissection F) (C : 𝒟.ιC) (k : Fin (𝒟.cell C).R.N)
    (C' : 𝒟.ιC) (k' : Fin (𝒟.cell C').R.N) (he : (𝒟.side C k).1 = (𝒟.side C' k').1) :
    (𝒟.cell C).arc k = (𝒟.cell C').arc k' := by
  by_cases hs : (𝒟.side C k).2 = (𝒟.side C' k').2
  · have heq : 𝒟.side C k = 𝒟.side C' k' := Prod.ext he hs
    have := 𝒟.side_bij.injective (a₁ := ⟨C, k⟩) (a₂ := ⟨C', k'⟩) heq
    cases this
    rfl
  · cases h : (𝒟.side C k).2
    · have h' : (𝒟.side C' k').2 = true := by
        cases h'' : (𝒟.side C' k').2
        · exact absurd (h.trans h''.symm) hs
        · rfl
      exact arc_subset_of_arc_rev 𝒟 C' k' C k he.symm h' h
    · have h' : (𝒟.side C' k').2 = false := by
        cases h'' : (𝒟.side C' k').2
        · rfl
        · exact absurd (h.trans h''.symm) hs
      exact (arc_subset_of_arc_rev 𝒟 C k C' k' he h h').symm

private def LinkedAt (𝒟 : CellDissection F) (x : Place ℂ F) (A B : 𝒟.ιC) : Prop :=
  ∃ (k : Fin (𝒟.cell A).R.N) (k' : Fin (𝒟.cell B).R.N),
    (𝒟.side A k).1 = (𝒟.side B k').1 ∧ x ∈ (𝒟.cell A).arc k

variable [T2Space (Place ℂ F)]

omit [T2Space (Place ℂ F)] in
private theorem link (𝒟 : CellDissection F) (x : Place ℂ F) {A B : 𝒟.ιC}
    (hA : x ∈ (𝒟.cell A).carrier) (hB : x ∈ (𝒟.cell B).carrier) :
    Relation.ReflTransGen (LinkedAt 𝒟 x) A B :=
  𝒟.inter A B x hA hB

end Link

/-! ## The chart-patching lemma for a quotient by the jump group -/

section Atlas

private theorem sub_sub_mem_of_atlas {X V ι : Type*} [TopologicalSpace X] [AddCommGroup V]
    (Λ : AddSubgroup V) (U : ι → Set X) (G : ι → X → V)
    (hΛ : ∀ i j, ∀ x ∈ U i ∩ U j, G i x - G j x ∈ Λ)
    {γ : unitInterval → X} (hγ : Continuous γ) (g : unitInterval → V)
    (hloc : ∀ t₀, ∃ i, IsOpen (U i) ∧ γ t₀ ∈ U i ∧ ∃ c : V, ∀ᶠ t in 𝓝 t₀, g t = G i (γ t) + c)
    {j₀ j₁ : ι} (hj₀ : γ 0 ∈ U j₀) (hj₁ : γ 1 ∈ U j₁) :
    g 1 - g 0 - (G j₁ (γ 1) - G j₀ (γ 0)) ∈ Λ := by
  classical
  choose i hio hiγ c hc using hloc
  set q : unitInterval → V ⧸ Λ := fun t => QuotientAddGroup.mk (g t - G (i t) (γ t)) with hq
  have hlc : IsLocallyConstant q := by
    refine (IsLocallyConstant.iff_eventually_eq q).2 fun t₀ => ?_
    have hin : ∀ᶠ t in 𝓝 t₀, γ t ∈ U (i t₀) :=
      hγ.continuousAt.preimage_mem_nhds ((hio t₀).mem_nhds (hiγ t₀))
    filter_upwards [hin, hc t₀] with t ht hgt
    simp only [hq]
    rw [QuotientAddGroup.eq]
    have h0 : g t₀ = G (i t₀) (γ t₀) + c t₀ := (hc t₀).self_of_nhds
    have h1 : G (i t) (γ t) - G (i t₀) (γ t) ∈ Λ := hΛ _ _ _ ⟨hiγ t, ht⟩
    have : -(g t - G (i t) (γ t)) + (g t₀ - G (i t₀) (γ t₀)) =
        G (i t) (γ t) - G (i t₀) (γ t) := by rw [hgt, h0]; abel
    rw [this]
    exact h1
  have hconst : q 1 = q 0 := hlc.apply_eq_of_preconnectedSpace (x := 1) (y := 0)
  simp only [hq] at hconst
  rw [QuotientAddGroup.eq] at hconst

  have h1 : G (i 1) (γ 1) - G j₁ (γ 1) ∈ Λ := hΛ _ _ _ ⟨hiγ 1, hj₁⟩
  have h0 : G (i 0) (γ 0) - G j₀ (γ 0) ∈ Λ := hΛ _ _ _ ⟨hiγ 0, hj₀⟩
  have h3 := Λ.sub_mem (Λ.add_mem hconst h0) h1
  have : -(g 1 - G (i 1) (γ 1)) + (g 0 - G (i 0) (γ 0)) + (G (i 0) (γ 0) - G j₀ (γ 0)) -
      (G (i 1) (γ 1) - G j₁ (γ 1)) = -(g 1 - g 0 - (G j₁ (γ 1) - G j₀ (γ 0))) := by abel
  rw [this] at h3
  simpa using Λ.neg_mem h3

end Atlas

end JumpsProof

namespace JumpsProof

/-! ## The chart primitives of the cells, and their local differences -/

section Main

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
private theorem hasDerivAt_coordPrimitive (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    {y : Place ℂ F}
    (hy : y ∈ ζ.source)
    (hζa : AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm) (extChartAt 𝓘(ℂ, ℂ) y y))
    (hζd : deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm) (extChartAt 𝓘(ℂ, ℂ) y y) ≠ 0)
    {W : Set ℂ} (hW : IsOpen W) (hyW : ζ y ∈ W) {θ : Ω[F⁄ℂ]} {Ψ : ℂ → ℂ}
    (hΨ : ∀ w ∈ W, HasDerivAt Ψ (coeffIn ζ θ w) w) (hθ : 0 ≤ y.ordDifferential θ) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) y y),
      HasDerivAt (Ψ ∘ ζ ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm) (y.readDifferential θ z) z := by
  set τ : ℂ → ℂ := ζ ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm with hτ
  have hlaw := AlgebraicCurve.CellCoeffProof.coeff_comp_mul_deriv hfg hF ζ hy hζa hζd hθ
  have hτc : τ (extChartAt 𝓘(ℂ, ℂ) y y) = ζ y := by
    show ζ ((extChartAt 𝓘(ℂ, ℂ) y).symm (extChartAt 𝓘(ℂ, ℂ) y y)) = ζ y
    rw [(extChartAt 𝓘(ℂ, ℂ) y).left_inv (mem_extChartAt_source y)]
  have hτnear : Tendsto τ (𝓝 (extChartAt 𝓘(ℂ, ℂ) y y)) (𝓝 (ζ y)) := by
    rw [← hτc]; exact hζa.continuousAt
  have hWnear : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) y y), τ z ∈ W :=
    hτnear.eventually (hW.mem_nhds hyW)
  filter_upwards [hlaw, hWnear, hζa.eventually_analyticAt] with z hz hzW hτz
  have h1 : HasDerivAt (Ψ ∘ τ) (coeffIn ζ θ (τ z) * deriv τ z) z :=
    (hΨ _ hzW).comp z hτz.differentiableAt.hasDerivAt
  rw [hz] at h1
  exact h1

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem eventually_sub_eq_of_hasDerivAt {y : Place ℂ F} {θ : Ω[F⁄ℂ]}
    {Φ₁ Φ₂ : ℂ → ℂ}
    (h₁ : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) y y), HasDerivAt Φ₁ (y.readDifferential θ z) z)
    (h₂ : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) y y), HasDerivAt Φ₂ (y.readDifferential θ z) z) :
    ∀ᶠ x in 𝓝 y, Φ₁ (extChartAt 𝓘(ℂ, ℂ) y x) - Φ₂ (extChartAt 𝓘(ℂ, ℂ) y x) =
      Φ₁ (extChartAt 𝓘(ℂ, ℂ) y y) - Φ₂ (extChartAt 𝓘(ℂ, ℂ) y y) := by
  set c := extChartAt 𝓘(ℂ, ℂ) y y with hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
  have hconst : ∀ z ∈ Metric.ball c ε, Φ₁ z - Φ₂ z = Φ₁ c - Φ₂ c := by
    intro z hz
    refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c ε).isPreconnected
      (f := fun z => Φ₁ z - Φ₂ z) (fun w hw => ?_) (fun w hw => ?_) hz (Metric.mem_ball_self hε)
    · exact ((hball w hw).1.sub (hball w hw).2).differentiableAt.differentiableWithinAt
    · have := ((hball w hw).1.sub (hball w hw).2).deriv
      rw [sub_self] at this
      exact this
  have hin : ∀ᶠ x in 𝓝 y, extChartAt 𝓘(ℂ, ℂ) y x ∈ Metric.ball c ε :=
    (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) y).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  filter_upwards [hin] with x hx
  exact hconst _ hx

variable {κ : Type v} [Finite κ] (𝒟 : CellDissection F) (η : κ → Ω[F⁄ℂ])
    (V : 𝒟.ιC → Set ℂ) (Ψ : κ → 𝒟.ιC → ℂ → ℂ)

private noncomputable def gvec (y : Place ℂ F) (C : 𝒟.ιC) : κ → ℂ := fun i => Ψ i C ((𝒟.cell C).ζ y)

private structure PrimData : Prop where
  hVo : ∀ C, IsOpen (V C)
  hKV : ∀ C, (𝒟.cell C).R.K ⊆ V C
  hVt : ∀ C, V C ⊆ (𝒟.cell C).ζ.target
  hΨ : ∀ i C, ∀ w ∈ V C, HasDerivAt (Ψ i C) (coeffIn (𝒟.cell C).ζ (η i) w) w
  hη : ∀ i (Q : Place ℂ F), 0 ≤ Q.ordDifferential (η i)

variable {𝒟 η V Ψ}

include hfg hF in
private theorem eventually_gvec_sub (hP : PrimData 𝒟 η V Ψ) {y : Place ℂ F} {D D' : 𝒟.ιC}
    (hD : y ∈ (𝒟.cell D).carrier) (hD' : y ∈ (𝒟.cell D').carrier) :
    ∀ᶠ x in 𝓝 y, gvec 𝒟 Ψ x D - gvec 𝒟 Ψ x D' = gvec 𝒟 Ψ y D - gvec 𝒟 Ψ y D' := by
  have key : ∀ i, ∀ᶠ x in 𝓝 y, Ψ i D ((𝒟.cell D).ζ x) - Ψ i D' ((𝒟.cell D').ζ x) =
      Ψ i D ((𝒟.cell D).ζ y) - Ψ i D' ((𝒟.cell D').ζ y) := by
    intro i
    have hsrc : ∀ {E : 𝒟.ιC}, y ∈ (𝒟.cell E).carrier →
        y ∈ (𝒟.cell E).ζ.source ∧ (𝒟.cell E).ζ y ∈ V E := by
      rintro E ⟨z, hz, rfl⟩
      have ht := (𝒟.cell E).hKt hz
      exact ⟨(𝒟.cell E).ζ.map_target ht, by rw [(𝒟.cell E).ζ.right_inv ht]; exact hP.hKV E hz⟩
    have h1 := hasDerivAt_coordPrimitive hfg hF (𝒟.cell D).ζ (hsrc hD).1
      ((𝒟.cell D).analytic y (hsrc hD).1) ((𝒟.cell D).deriv_ne y (hsrc hD).1) (hP.hVo D)
      (hsrc hD).2 (hP.hΨ i D) (hP.hη i y)
    have h2 := hasDerivAt_coordPrimitive hfg hF (𝒟.cell D').ζ (hsrc hD').1
      ((𝒟.cell D').analytic y (hsrc hD').1) ((𝒟.cell D').deriv_ne y (hsrc hD').1) (hP.hVo D')
      (hsrc hD').2 (hP.hΨ i D') (hP.hη i y)
    have h3 := eventually_sub_eq_of_hasDerivAt h1 h2

    have hin : ∀ᶠ x in 𝓝 y, x ∈ (extChartAt 𝓘(ℂ, ℂ) y).source := extChartAt_source_mem_nhds y
    filter_upwards [h3, hin] with x hx hxs
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ, ℂ) y).left_inv hxs,
      (extChartAt 𝓘(ℂ, ℂ) y).left_inv (mem_extChartAt_source y)] at hx
    exact hx
  filter_upwards [Filter.eventually_all.2 key] with x hx
  funext i
  exact hx i

private def badSet (𝒟 : CellDissection F) (x : Place ℂ F) : Set (Place ℂ F) :=
  (⋃ D ∈ {D : 𝒟.ιC | x ∉ (𝒟.cell D).carrier}, (𝒟.cell D).carrier) ∪
    ⋃ p ∈ {p : (Σ D : 𝒟.ιC, Fin (𝒟.cell D).R.N) | x ∉ (𝒟.cell p.1).arc p.2},
      (𝒟.cell p.1).arc p.2

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem isClosed_badSet (𝒟 : CellDissection F) (x : Place ℂ F) :
    IsClosed (badSet 𝒟 x) := by
  refine (Set.Finite.isClosed_biUnion (Set.toFinite _) fun D _ => isClosed_carrier _).union ?_
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun p _ => isClosed_arc _ _

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem not_mem_badSet_self (𝒟 : CellDissection F) (x : Place ℂ F) :
    x ∉ badSet 𝒟 x := by
  rintro (h | h)
  · rw [mem_iUnion₂] at h
    obtain ⟨D, hD, hx⟩ := h
    exact hD hx
  · rw [mem_iUnion₂] at h
    obtain ⟨p, hp, hx⟩ := h
    exact hp hx

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem mem_carrier_of_not_mem_badSet (𝒟 : CellDissection F) {x y : Place ℂ F}
    (hy : y ∉ badSet 𝒟 x) {D : 𝒟.ιC} (hyD : y ∈ (𝒟.cell D).carrier) :
    x ∈ (𝒟.cell D).carrier := by
  by_contra h
  refine hy (Or.inl ?_)
  rw [mem_iUnion₂]
  exact ⟨D, h, hyD⟩

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem exists_mem_carrier (𝒟 : CellDissection F) (y : Place ℂ F) :
    ∃ D : 𝒟.ιC, y ∈ (𝒟.cell D).carrier := by
  have : y ∈ ⋃ D, (𝒟.cell D).carrier := by rw [𝒟.cover]; exact mem_univ y
  exact mem_iUnion.1 this

private noncomputable def cellOf (𝒟 : CellDissection F) (y : Place ℂ F) : 𝒟.ιC :=
  (exists_mem_carrier 𝒟 y).choose

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem mem_cellOf (𝒟 : CellDissection F) (y : Place ℂ F) :
    y ∈ (𝒟.cell (cellOf 𝒟 y)).carrier :=
  (exists_mem_carrier 𝒟 y).choose_spec

end Main

end JumpsProof

/-! ## The jumps of the primitive across the dissection's edges -/

namespace JumpsProof

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

variable {κ : Type v} [Finite κ] (𝒟 : CellDissection F) (η : κ → Ω[F⁄ℂ])
    (V : 𝒟.ιC → Set ℂ) (Ψ : κ → 𝒟.ιC → ℂ → ℂ)

variable {𝒟 η V Ψ}

variable (J : 𝒟.ιE → κ → ℂ)

variable (𝒟 Ψ) in
private def IsJump : Prop :=
  ∀ i (e : 𝒟.ιE), ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
      ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
    Ψ i (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
      Ψ i (𝒟.arcOf (e, false)).1
        ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e i

variable {J}

omit [Finite κ] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem gvec_sub_mem_of_linkedAt (hJ : IsJump 𝒟 Ψ J) {x : Place ℂ F} {D E : 𝒟.ιC}
    (h : LinkedAt 𝒟 x D E) :
    gvec 𝒟 Ψ x D - gvec 𝒟 Ψ x E ∈ AddSubgroup.closure (Set.range J) := by
  obtain ⟨k, k', he, hx⟩ := h
  set e := (𝒟.side D k).1 with hedef
  by_cases hs : (𝒟.side D k).2 = (𝒟.side E k').2
  · have heq : 𝒟.side D k = 𝒟.side E k' := Prod.ext he hs
    have := 𝒟.side_bij.injective (a₁ := ⟨D, k⟩) (a₂ := ⟨E, k'⟩) heq
    cases this
    rw [sub_self]
    exact zero_mem _

  have hDk : ∀ (σ : Bool), (𝒟.side D k).2 = σ → 𝒟.arcOf (e, σ) = ⟨D, k⟩ := by
    intro σ hσ
    have : 𝒟.side D k = (e, σ) := Prod.ext rfl hσ
    rw [← this]; exact arcOf_side 𝒟 ⟨D, k⟩
  have hEk : ∀ (σ : Bool), (𝒟.side E k').2 = σ → 𝒟.arcOf (e, σ) = ⟨E, k'⟩ := by
    intro σ hσ
    have : 𝒟.side E k' = (e, σ) := Prod.ext he.symm hσ
    rw [← this]; exact arcOf_side 𝒟 ⟨E, k'⟩

  have hjump : gvec 𝒟 Ψ x (𝒟.arcOf (e, true)).1 - gvec 𝒟 Ψ x (𝒟.arcOf (e, false)).1 = J e := by
    have hx' : x ∈ (𝒟.cell (𝒟.arcOf (e, true)).1).arc (𝒟.arcOf (e, true)).2 := by
      have hside : (𝒟.side D k).1 =
          (𝒟.side (𝒟.arcOf (e, true)).1 (𝒟.arcOf (e, true)).2).1 := by
        rw [side_arcOf]
      rwa [arc_eq_of_side 𝒟 D k _ _ hside] at hx
    obtain ⟨z, ⟨s, hs, rfl⟩, rfl⟩ := hx'
    funext i
    have h := hJ i e s hs
    simp only [gvec, Pi.sub_apply]
    have ht : (𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s ∈
        (𝒟.cell (𝒟.arcOf (e, true)).1).ζ.target :=
      (𝒟.cell _).hKt (loop_mem_K _ s)
    rw [(𝒟.cell (𝒟.arcOf (e, true)).1).ζ.right_inv ht]
    exact h
  cases hD2 : (𝒟.side D k).2
  · have hE2 : (𝒟.side E k').2 = true := by
      cases h' : (𝒟.side E k').2
      · exact absurd (hD2.trans h'.symm) hs
      · rfl
    have h1 := hDk false hD2
    have h2 := hEk true hE2
    rw [h1, h2] at hjump
    have : gvec 𝒟 Ψ x D - gvec 𝒟 Ψ x E = -J e := by rw [← hjump]; abel
    rw [this]
    exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨e, rfl⟩)
  · have hE2 : (𝒟.side E k').2 = false := by
      cases h' : (𝒟.side E k').2
      · rfl
      · exact absurd (hD2.trans h'.symm) hs
    have h1 := hDk true hD2
    have h2 := hEk false hE2
    rw [h1, h2] at hjump
    rw [hjump]
    exact AddSubgroup.subset_closure ⟨e, rfl⟩

omit [Finite κ] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem gvec_sub_mem (hJ : IsJump 𝒟 Ψ J) {x : Place ℂ F} {D E : 𝒟.ιC}
    (hD : x ∈ (𝒟.cell D).carrier) (hE : x ∈ (𝒟.cell E).carrier) :
    gvec 𝒟 Ψ x D - gvec 𝒟 Ψ x E ∈ AddSubgroup.closure (Set.range J) := by
  have hlink := link 𝒟 x hD hE
  clear hD hE
  induction hlink with
  | refl => rw [sub_self]; exact zero_mem _
  | tail _ hbc ih =>
    have := add_mem ih (gvec_sub_mem_of_linkedAt hJ hbc)
    rwa [sub_add_sub_cancel] at this

variable (𝒟 Ψ) in
private noncomputable def Gchart (x y : Place ℂ F) : κ → ℂ :=
  gvec 𝒟 Ψ y (cellOf 𝒟 y) - gvec 𝒟 Ψ x (cellOf 𝒟 y) + gvec 𝒟 Ψ x (cellOf 𝒟 x)

include hfg hF in
private theorem path_sub_mem_closure_jumps (hP : PrimData 𝒟 η V Ψ) (hJ : IsJump 𝒟 Ψ J)
    {P P' : Place ℂ F} (δ : Path P P') (g : κ → unitInterval → ℂ)
    (hg : ∀ i, IsPrimitiveAlong (η i) δ (g i)) :
    (fun i => g i 1 - g i 0) - (gvec 𝒟 Ψ P' (cellOf 𝒟 P') - gvec 𝒟 Ψ P (cellOf 𝒟 P)) ∈
      AddSubgroup.closure (Set.range J) := by
  set Λ := AddSubgroup.closure (Set.range J) with hΛ
  have key := sub_sub_mem_of_atlas Λ (fun x : Place ℂ F => (badSet 𝒟 x)ᶜ) (Gchart 𝒟 Ψ)
    ?_ δ.continuous (fun t i => g i t) ?_ (j₀ := P) (j₁ := P')
    (by rw [δ.source]; exact not_mem_badSet_self 𝒟 P)
    (by rw [δ.target]; exact not_mem_badSet_self 𝒟 P')
  · have h0 : Gchart 𝒟 Ψ P (δ 0) = gvec 𝒟 Ψ P (cellOf 𝒟 P) := by
      rw [δ.source]; simp only [Gchart]; abel
    have h1 : Gchart 𝒟 Ψ P' (δ 1) = gvec 𝒟 Ψ P' (cellOf 𝒟 P') := by
      rw [δ.target]; simp only [Gchart]; abel
    rw [h0, h1] at key
    convert key using 1
  · rintro x x' y ⟨hy, hy'⟩
    have hcy : x ∈ (𝒟.cell (cellOf 𝒟 y)).carrier :=
      mem_carrier_of_not_mem_badSet 𝒟 hy (mem_cellOf 𝒟 y)
    have hcy' : x' ∈ (𝒟.cell (cellOf 𝒟 y)).carrier :=
      mem_carrier_of_not_mem_badSet 𝒟 hy' (mem_cellOf 𝒟 y)
    have h1 := gvec_sub_mem hJ (mem_cellOf 𝒟 x) hcy
    have h2 := gvec_sub_mem hJ hcy' (mem_cellOf 𝒟 x')
    have : Gchart 𝒟 Ψ x y - Gchart 𝒟 Ψ x' y =
        (gvec 𝒟 Ψ x (cellOf 𝒟 x) - gvec 𝒟 Ψ x (cellOf 𝒟 y)) +
          (gvec 𝒟 Ψ x' (cellOf 𝒟 y) - gvec 𝒟 Ψ x' (cellOf 𝒟 x')) := by
      simp only [Gchart]; abel
    rw [this]
    exact add_mem h1 h2
  · intro t₀
    refine ⟨δ t₀, (isClosed_badSet 𝒟 (δ t₀)).isOpen_compl, not_mem_badSet_self 𝒟 (δ t₀), ?_⟩
    have hev1 : ∀ᶠ t in 𝓝 t₀, δ t ∈ (badSet 𝒟 (δ t₀))ᶜ :=
      δ.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_badSet 𝒟 (δ t₀)).isOpen_compl.mem_nhds (not_mem_badSet_self 𝒟 (δ t₀)))
    have hev2 : ∀ᶠ t in 𝓝 t₀, ∀ E : 𝒟.ιC, (δ t₀) ∈ (𝒟.cell E).carrier →
        gvec 𝒟 Ψ (δ t) E - gvec 𝒟 Ψ (δ t) (cellOf 𝒟 (δ t₀)) =
          gvec 𝒟 Ψ (δ t₀) E - gvec 𝒟 Ψ (δ t₀) (cellOf 𝒟 (δ t₀)) := by
      refine Filter.eventually_all.2 fun E => ?_
      by_cases hE : (δ t₀) ∈ (𝒟.cell E).carrier
      · have := eventually_gvec_sub hfg hF hP hE (mem_cellOf 𝒟 (δ t₀))
        have h' := δ.continuous.continuousAt (x := t₀) |>.eventually this
        filter_upwards [h'] with t ht _
        exact ht
      · exact Filter.Eventually.of_forall fun t h => absurd h hE
    have hG : ∀ᶠ t in 𝓝 t₀, Gchart 𝒟 Ψ (δ t₀) (δ t) = gvec 𝒟 Ψ (δ t) (cellOf 𝒟 (δ t₀)) := by
      filter_upwards [hev1, hev2] with t ht1 ht2
      have hE : (δ t₀) ∈ (𝒟.cell (cellOf 𝒟 (δ t))).carrier :=
        mem_carrier_of_not_mem_badSet 𝒟 ht1 (mem_cellOf 𝒟 (δ t))
      have := ht2 _ hE
      simp only [Gchart]
      linear_combination this

    have hsrc : (δ t₀) ∈ (𝒟.cell (cellOf 𝒟 (δ t₀))).ζ.source ∧
        (𝒟.cell (cellOf 𝒟 (δ t₀))).ζ (δ t₀) ∈ V (cellOf 𝒟 (δ t₀)) := by
      have hgen : ∀ (E : 𝒟.ιC) (y : Place ℂ F), y ∈ (𝒟.cell E).carrier →
          y ∈ (𝒟.cell E).ζ.source ∧ (𝒟.cell E).ζ y ∈ V E := by
        rintro E y ⟨z, hz, rfl⟩
        have ht := (𝒟.cell E).hKt hz
        exact ⟨(𝒟.cell E).ζ.map_target ht, by rw [(𝒟.cell E).ζ.right_inv ht]; exact hP.hKV E hz⟩
      exact hgen _ _ (mem_cellOf 𝒟 (δ t₀))
    have hcomp : ∀ i, ∃ c : ℂ, ∀ᶠ t in 𝓝 t₀,
        g i t = Ψ i (cellOf 𝒟 (δ t₀)) ((𝒟.cell (cellOf 𝒟 (δ t₀))).ζ (δ t)) + c := by
      intro i
      obtain ⟨Φ₁, hΦ₁, hgΦ⟩ := hg i t₀
      have hΦ := hasDerivAt_coordPrimitive hfg hF (𝒟.cell (cellOf 𝒟 (δ t₀))).ζ hsrc.1
        ((𝒟.cell (cellOf 𝒟 (δ t₀))).analytic (δ t₀) hsrc.1)
        ((𝒟.cell (cellOf 𝒟 (δ t₀))).deriv_ne (δ t₀) hsrc.1)
        (hP.hVo (cellOf 𝒟 (δ t₀))) hsrc.2
        (hP.hΨ i (cellOf 𝒟 (δ t₀))) (hP.hη i (δ t₀))
      have hdiff := eventually_sub_eq_of_hasDerivAt hΦ₁ hΦ
      refine ⟨Φ₁ (extChartAt 𝓘(ℂ, ℂ) (δ t₀) (δ t₀)) -
        Ψ i (cellOf 𝒟 (δ t₀)) ((𝒟.cell (cellOf 𝒟 (δ t₀))).ζ (δ t₀)), ?_⟩
      have h1 := δ.continuous.continuousAt (x := t₀) |>.eventually hdiff
      have h2 : ∀ᶠ t in 𝓝 t₀, δ t ∈ (extChartAt 𝓘(ℂ, ℂ) (δ t₀)).source :=
        δ.continuous.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) (δ t₀))
      filter_upwards [h1, h2, hgΦ] with t ht hts hgt
      rw [hgt]
      simp only [Function.comp_apply, (extChartAt 𝓘(ℂ, ℂ) (δ t₀)).left_inv hts,
        (extChartAt 𝓘(ℂ, ℂ) (δ t₀)).left_inv (mem_extChartAt_source (δ t₀))] at ht
      linear_combination ht
    choose c hc using hcomp
    refine ⟨c, ?_⟩
    filter_upwards [hG, Filter.eventually_all.2 hc] with t htG htc
    rw [htG]
    funext i
    exact htc i

end JumpsProof

theorem AlgebraicCurve.CellDissection.exists_int_pathIntegral_sub_primitive_eq_sum_jump
    (F : Type u) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : CellDissection F) (κ : Type*) [Finite κ] (η : κ → Ω[F⁄ℂ])
    (hη : ∀ i (Q : Place ℂ F), 0 ≤ Q.ordDifferential (η i))
    (V : 𝒟.ιC → Set ℂ) (hV : ∀ C, IsOpen (V C)) (hKV : ∀ C, (𝒟.cell C).R.K ⊆ V C)
    (hVt : ∀ C, V C ⊆ (𝒟.cell C).ζ.target)
    (Ψ : κ → 𝒟.ιC → ℂ → ℂ)
    (hΨ : ∀ i C, ∀ w ∈ V C, HasDerivAt (Ψ i C) (coeffIn (𝒟.cell C).ζ (η i) w) w)
    (J : 𝒟.ιE → κ → ℂ)
    (hJ : ∀ i (e : 𝒟.ιE),
      ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
        Ψ i (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
          Ψ i (𝒟.arcOf (e, false)).1
            ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e i)
    {P P' : Place ℂ F} (δ : Path P P') (g : κ → unitInterval → ℂ)
    (hg : ∀ i, IsPrimitiveAlong (η i) δ (g i))
    (C C' : 𝒟.ιC) (hC : P ∈ (𝒟.cell C).carrier) (hC' : P' ∈ (𝒟.cell C').carrier) :
    ∃ n : 𝒟.ιE → ℤ, ∀ i,
      (g i 1 - g i 0) - (Ψ i C' ((𝒟.cell C').ζ P') - Ψ i C ((𝒟.cell C).ζ P)) =
        ∑ e, (n e : ℂ) * J e i := by
  classical
  have hP : JumpsProof.PrimData 𝒟 η V Ψ := ⟨hV, hKV, hVt, hΨ, hη⟩
  have h1 := JumpsProof.path_sub_mem_closure_jumps hfg hF hP hJ δ g hg
  have h2 := JumpsProof.gvec_sub_mem hJ (JumpsProof.mem_cellOf 𝒟 P') hC'
  have h3 := JumpsProof.gvec_sub_mem hJ (JumpsProof.mem_cellOf 𝒟 P) hC
  have hmem : (fun i => g i 1 - g i 0) -
      (JumpsProof.gvec 𝒟 Ψ P' C' - JumpsProof.gvec 𝒟 Ψ P C) ∈
        AddSubgroup.closure (Set.range J) := by
    have := add_mem (sub_mem h1 h3) h2
    convert this using 1
    abel
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨n, hn⟩ := hmem
  refine ⟨n, fun i => ?_⟩
  have := congrFun hn i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, JumpsProof.gvec] at this
  simp only [zsmul_eq_mul] at this
  rw [← this]
namespace JumpsProof

/-! ## The residue identity of one cell -/

section CellIdentity

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

private theorem Kint_subset_K (R : RadialRegion) : R.Kint ⊆ R.K := fun z hz =>
  show ‖z - R.q‖ ≤ R.r (arg (z - R.q)) from le_of_lt hz

include hfg hF in
private theorem cell_residue_identity (C : Cell F) {V : Set ℂ} (hV : IsOpen V)
    (hKV : C.R.K ⊆ V) (hVt : V ⊆ C.ζ.target)
    {η θ : Ω[F⁄ℂ]} {Ψ : ℂ → ℂ} (hΨ : ∀ w ∈ V, HasDerivAt Ψ (coeffIn C.ζ η w) w)
    (poles : Finset (Place ℂ F)) (hpol : ∀ v ∈ poles, v ∈ C.interior')
    (hθpol : ∀ v ∈ poles, -1 ≤ v.ordDifferential θ)
    (hθreg : ∀ Q ∈ C.ζ.source, C.ζ Q ∈ C.R.K → Q ∉ poles → 0 ≤ Q.ordDifferential θ) :
    (∫ φ in (0 : ℝ)..(2 * π),
        Ψ (C.R.loop φ) * coeffIn C.ζ θ (C.R.loop φ) * C.R.loop' φ) =
      2 * π * I * ∑ v ∈ poles,
        Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ (C.ζ v) := by
  classical
  set ζ := C.ζ with hζdef

  have hpol' : ∀ v ∈ poles, v ∈ ζ.source ∧ ζ v ∈ C.R.Kint := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hpol v hv
    have hwt : w ∈ ζ.target := hVt (hKV (Kint_subset_K _ hw))
    exact ⟨ζ.map_target hwt, by rw [ζ.right_inv hwt]; exact hw⟩
  set P : Finset ℂ := poles.image ζ with hP
  set res : ℂ → ℂ := fun p =>
    Place.evalAt (ζ.symm p) ((ζ.symm p).dCoordFn * (ζ.symm p).differentialCoeff θ) * Ψ p with hres
  set f : ℂ → ℂ := fun w => Ψ w * coeffIn ζ θ w with hf
  have hinj : Set.InjOn ζ (poles : Set (Place ℂ F)) := fun v hv v' hv' h =>
    ζ.injOn (hpol' v hv).1 (hpol' v' hv').1 h

  have hE1 := Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue C.R.q C.R.r C.R.hcont
    C.R.hper C.R.hpos C.R.N C.R.φs C.R.hφ0 C.R.hφN C.R.hmono C.R.hC2 f P res ?_ ?_ ?_
  rotate_left
  ·
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    exact (hpol' v hv).2
  ·
    intro z hz hzP
    have hzV : z ∈ V := hKV hz
    have hzt : z ∈ ζ.target := hVt hzV
    set Q := ζ.symm z with hQ
    have hQs : Q ∈ ζ.source := ζ.map_target hzt
    have hzQ : ζ Q = z := ζ.right_inv hzt
    have hQp : Q ∉ poles := by
      intro hQp
      exact hzP (Finset.mem_image.2 ⟨Q, hQp, hzQ⟩)
    have hθQ : 0 ≤ Q.ordDifferential θ := hθreg Q hQs (hzQ ▸ hz) hQp
    have hca : AnalyticAt ℂ (coeffIn ζ θ) z := by
      rw [← hzQ]
      exact (AlgebraicCurve.CellCoeffProof.coeff_eq_near hfg hF ζ hQs (C.analytic Q hQs)
        (C.deriv_ne Q hQs) hθQ).2
    have hΨa : AnalyticAt ℂ Ψ z := by
      have hd : DifferentiableOn ℂ Ψ V :=
        fun u hu => (hΨ u hu).differentiableAt.differentiableWithinAt
      exact hd.analyticAt (hV.mem_nhds hzV)
    exact hΨa.mul hca
  ·
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hvs, hvK⟩ := hpol' v hv
    have hvV : ζ v ∈ V := hKV (Kint_subset_K _ hvK)
    obtain ⟨G, hGa, hG⟩ :=
      AlgebraicCurve.CellCoeffProof.coeff_simple_pole hfg hF ζ hvs (C.analytic v hvs)
        (C.deriv_ne v hvs) (hθpol v hv)
    have hΨa : AnalyticAt ℂ Ψ (ζ v) := by
      have hd : DifferentiableOn ℂ Ψ V :=
        fun u hu => (hΨ u hu).differentiableAt.differentiableWithinAt
      exact hd.analyticAt (hV.mem_nhds hvV)
    set r : ℂ := Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) with hr
    refine ⟨fun w => r * dslope Ψ (ζ v) w + Ψ w * G w, ?_, ?_⟩
    · exact (analyticAt_const.mul (analyticAt_dslope hΨa)).add
        (hΨa.mul hGa)
    · filter_upwards [hG, self_mem_nhdsWithin] with w hw hwne
      have hwne' : w - ζ v ≠ 0 := sub_ne_zero.2 hwne
      have hres_v : res (ζ v) = r * Ψ (ζ v) := by
        simp only [hres, hr, ζ.left_inv hvs]
      have hds : Ψ w = Ψ (ζ v) + (w - ζ v) * dslope Ψ (ζ v) w := by
        have := sub_smul_dslope Ψ (ζ v) w
        rw [smul_eq_mul] at this
        rw [this]; ring
      simp only [hf]
      rw [hw, hres_v]
      field_simp
      rw [hds]
      ring

  have hlhs : (∫ φ in (0 : ℝ)..(2 * π),
      f (C.R.q + C.R.r φ * exp (φ * I)) * ((((deriv C.R.r φ : ℝ) : ℂ) + C.R.r φ * I) *
        exp (φ * I))) =
      ∫ φ in (0 : ℝ)..(2 * π), Ψ (C.R.loop φ) * coeffIn ζ θ (C.R.loop φ) * C.R.loop' φ := by
    rfl
  have hrhs : ∑ p ∈ P, res p =
      ∑ v ∈ poles, Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ (ζ v) := by
    rw [hP, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [hres, ζ.left_inv (hpol' v hv).1]
  rw [← hlhs, hE1, hrhs]

end CellIdentity

end JumpsProof

/-! ## The book identity: the residue sum of the cells is the edge sum of the jumps -/

namespace JumpsProof

section Global

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

private noncomputable def arcInt (𝒟 : CellDissection F) (H : (C : 𝒟.ιC) → ℝ → ℂ)
    (p : Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) : ℂ :=
  ∫ s in ((𝒟.cell p.1).R.φs p.2.castSucc)..((𝒟.cell p.1).R.φs p.2.succ), H p.1 s

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem integral_eq_sum_arcInt (𝒟 : CellDissection F) (H : (C : 𝒟.ιC) → ℝ → ℂ)
    (C : 𝒟.ιC)
    (hint : ∀ k : Fin (𝒟.cell C).R.N, IntervalIntegrable (H C) volume
      ((𝒟.cell C).R.φs k.castSucc) ((𝒟.cell C).R.φs k.succ)) :
    (∫ s in (0 : ℝ)..(2 * π), H C s) = ∑ k : Fin (𝒟.cell C).R.N, arcInt 𝒟 H ⟨C, k⟩ := by
  set R := (𝒟.cell C).R with hR
  set N := R.N with hN
  set aN : ℕ → ℝ := fun k => if hk : k < N + 1 then R.φs ⟨k, hk⟩ else 2 * π with haN
  have haN0 : aN 0 = 0 := by
    have h0 : 0 < N + 1 := Nat.succ_pos N
    have : aN 0 = R.φs ⟨0, h0⟩ := by simp only [haN, dite_eq_left h0]
    rw [this, show (⟨0, h0⟩ : Fin (N + 1)) = 0 from rfl, R.hφ0]
  have haNN : aN N = 2 * π := by
    have hN' : N < N + 1 := Nat.lt_succ_self N
    have : aN N = R.φs ⟨N, hN'⟩ := by simp only [haN, dite_eq_left hN']
    rw [this, show (⟨N, hN'⟩ : Fin (N + 1)) = Fin.last N from rfl, R.hφN]
  have hk1 : ∀ k (hk : k < N), aN k = R.φs (⟨k, hk⟩ : Fin N).castSucc := by
    intro k hk
    have h : k < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hk2 : ∀ k (hk : k < N), aN (k + 1) = R.φs (⟨k, hk⟩ : Fin N).succ := by
    intro k hk
    have h : k + 1 < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  rw [← haN0, ← haNN, ← sum_integral_adjacent_intervals]
  · rw [← Fin.sum_univ_eq_sum_range (fun k => ∫ x in aN k..aN (k + 1), H C x) N]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [arcInt]
    rw [hk1 k k.2, hk2 k k.2]
  · intro k hk
    rw [hk1 k hk, hk2 k hk]
    exact hint _

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

private theorem norm_loop_sub (R : RadialRegion) (s : ℝ) : ‖R.loop s - R.q‖ = R.r s := by
  rw [RadialRegion.loop, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (R.hpos s).le]

private theorem r_arg_loop (R : RadialRegion) (s : ℝ) : R.r (arg (R.loop s - R.q)) = R.r s := by
  rw [RadialRegion.loop, add_sub_cancel_left]
  exact AlgebraicCurve.RadialRegion.CellPeriods.periodic_apply_arg R.hper (R.hpos s) s

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem bdry_not_mem_interior (C : Cell F) (s : ℝ) : C.bdry s ∉ C.interior' := by
  rintro ⟨w, hw, hw'⟩
  have hwt : w ∈ C.ζ.target := C.hKt (Kint_subset_K _ hw)
  have hlt : C.R.loop s ∈ C.ζ.target := C.hKt (loop_mem_K C.R s)
  have : w = C.R.loop s := C.ζ.symm.injOn hwt hlt hw'
  rw [this] at hw
  have h1 : ‖C.R.loop s - C.R.q‖ = C.R.r s := norm_loop_sub C.R s
  have h2 : C.R.r (arg (C.R.loop s - C.R.q)) = C.R.r s := r_arg_loop C.R s
  have h3 : ‖C.R.loop s - C.R.q‖ < C.R.r (arg (C.R.loop s - C.R.q)) := hw
  rw [h1, h2] at h3
  exact lt_irrefl _ h3

open scoped Classical in
include hfg hF in
private theorem book (𝒟 : CellDissection F) {η θ : Ω[F⁄ℂ]} (poles : Finset (Place ℂ F))
    (hpolK : ∀ (C : 𝒟.ιC), ∀ v ∈ poles, v ∈ (𝒟.cell C).carrier → v ∈ (𝒟.cell C).interior')
    (hθpol : ∀ v ∈ poles, -1 ≤ v.ordDifferential θ)
    (hθreg : ∀ Q : Place ℂ F, Q ∉ poles → 0 ≤ Q.ordDifferential θ)
    (V : 𝒟.ιC → Set ℂ) (hV : ∀ C, IsOpen (V C)) (hKV : ∀ C, (𝒟.cell C).R.K ⊆ V C)
    (hVt : ∀ C, V C ⊆ (𝒟.cell C).ζ.target)
    (Ψ : 𝒟.ιC → ℂ → ℂ) (hΨ : ∀ C, ∀ w ∈ V C, HasDerivAt (Ψ C) (coeffIn (𝒟.cell C).ζ η w) w) :
    ∃ J : 𝒟.ιE → ℂ,
      (∀ e : 𝒟.ιE, ∀ s ∈ Icc
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
        Ψ (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
          Ψ (𝒟.arcOf (e, false)).1
            ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e) ∧
      2 * π * I * ∑ C : 𝒟.ιC, ∑ v ∈ poles.filter (fun v => v ∈ (𝒟.cell C).interior'),
          Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ C ((𝒟.cell C).ζ v) =
        ∑ e : 𝒟.ιE, J e * 𝒟.edgeInt θ e := by
  have hreg_bdry : ∀ (C : 𝒟.ιC) (s : ℝ), 0 ≤ ((𝒟.cell C).bdry s).ordDifferential θ := by
    intro C s
    refine hθreg _ fun hp => bdry_not_mem_interior (𝒟.cell C) s ?_
    exact hpolK C _ hp ⟨_, loop_mem_K _ s, rfl⟩

  have hedge : ∀ e : 𝒟.ιE, ∃ J : ℂ,
      (∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
        Ψ (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
          Ψ (𝒟.arcOf (e, false)).1
            ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J) ∧
      arcInt 𝒟 (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s)
          (𝒟.arcOf (e, true)) +
          arcInt 𝒟 (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s)
            (𝒟.arcOf (e, false)) =
        J * 𝒟.edgeInt θ e := by
    intro e
    set C := (𝒟.arcOf (e, true)).1 with hC
    set k := (𝒟.arcOf (e, true)).2 with hk
    set C' := (𝒟.arcOf (e, false)).1 with hC'
    set k' := (𝒟.arcOf (e, false)).2 with hk'
    have hs1 : 𝒟.side C k = (e, true) := side_arcOf 𝒟 (e, true)
    have hs2 : 𝒟.side C' k' = (e, false) := side_arcOf 𝒟 (e, false)
    obtain ⟨ψ, hψanti, hψC1, hψa, hψb, hbd⟩ := 𝒟.arc_rev C k C' k' (by simp only [hs1, hs2])
      (by simp only [hs1]) (by simp only [hs2])
    obtain ⟨J, hJ, hsum⟩ := edge_pair hfg hF (𝒟.cell C) (𝒟.cell C') k k' ψ hψanti hψC1 hψa hψb
      hbd (hKV C) (hKV C') (hΨ C) (hΨ C') (fun s _ => hreg_bdry C s)
    exact ⟨J, hJ, hsum⟩
  choose J hJ hJsum using hedge
  refine ⟨J, hJ, ?_⟩

  have hcell : ∀ C : 𝒟.ιC,
      2 * π * I * ∑ v ∈ poles.filter (fun v => v ∈ (𝒟.cell C).interior'),
          Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ C ((𝒟.cell C).ζ v) =
        ∑ k : Fin (𝒟.cell C).R.N,
          arcInt 𝒟 (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s) ⟨C, k⟩ := by
    intro C
    have h1 := cell_residue_identity hfg hF (𝒟.cell C) (hV C) (hKV C) (hVt C) (hΨ C)
      (poles.filter (fun v => v ∈ (𝒟.cell C).interior'))
      (fun v hv => (Finset.mem_filter.1 hv).2)
      (fun v hv => hθpol v (Finset.mem_filter.1 hv).1)
      (fun Q hQs hQK hQp => by
        by_cases hp : Q ∈ poles
        · have hK : Q ∈ (𝒟.cell C).carrier :=
            ⟨(𝒟.cell C).ζ Q, hQK, (𝒟.cell C).ζ.left_inv hQs⟩
          exact absurd (Finset.mem_filter.2 ⟨hp, hpolK C Q hp hK⟩) hQp
        · exact hθreg Q hp)
    have h1' : (∫ s in (0 : ℝ)..(2 * π), Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s) =
        2 * π * I * ∑ v ∈ poles.filter (fun v => v ∈ (𝒟.cell C).interior'),
          Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ C ((𝒟.cell C).ζ v) := by
      rw [← h1]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [gθ, Cell.bdryIntegrand]
      ring
    rw [← h1']
    refine integral_eq_sum_arcInt 𝒟
      (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s) C fun k => ?_
    have hθk : ∀ s ∈ Icc ((𝒟.cell C).R.φs k.castSucc) ((𝒟.cell C).R.φs k.succ),
        0 ≤ ((𝒟.cell C).bdry s).ordDifferential θ := fun s _ => hreg_bdry C s
    have hgd := continuousOn_gθd hfg hF (𝒟.cell C) k hθk
    have hΨl : ContinuousOn (fun s => Ψ C ((𝒟.cell C).R.loop s))
        (Icc ((𝒟.cell C).R.φs k.castSucc) ((𝒟.cell C).R.φs k.succ)) := by
      intro s hs
      exact ((hΨ C _ (hKV C (loop_mem_K _ s))).continuousAt.comp
        (continuous_loop (𝒟.cell C).R).continuousAt).continuousWithinAt
    exact (arc_twin (arc_lt _ k) (hΨl.mul hgd) (H := fun s =>
      Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s) fun s hs => by
        show Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s =
          Ψ C ((𝒟.cell C).R.loop s) * gθd (𝒟.cell C) k θ s
        rw [gθ_eq_gθd _ k θ hs]).1

  rw [Finset.mul_sum]
  simp_rw [hcell]
  set X : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) → ℂ :=
    arcInt 𝒟 (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s) with hX
  have hsig : ∑ C : 𝒟.ιC, ∑ k : Fin (𝒟.cell C).R.N, X ⟨C, k⟩ =
      ∑ p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N), X p := (Fintype.sum_sigma X).symm
  rw [hsig]
  have hbij : ∑ p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N), X p =
      ∑ q : 𝒟.ιE × Bool, X (𝒟.arcOf q) := by
    rw [← 𝒟.side_bij.sum_comp (fun q => X (𝒟.arcOf q))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [arcOf_side]
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, ← hJsum e]

end Global

end JumpsProof

/-! ## Existence and normalisation of the primitives -/

namespace JumpsProof

section Prims

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
private theorem analyticAt_coeff (C : Cell F) {η : Ω[F⁄ℂ]} {w : ℂ} (hw : w ∈ C.ζ.target)
    (hη : 0 ≤ (C.ζ.symm w).ordDifferential η) : AnalyticAt ℂ (coeffIn C.ζ η) w := by
  have hs : C.ζ.symm w ∈ C.ζ.source := C.ζ.map_target hw
  have := (AlgebraicCurve.CellCoeffProof.coeff_eq_near hfg hF C.ζ hs (C.analytic _ hs)
    (C.deriv_ne _ hs) hη).2
  rwa [C.ζ.right_inv hw] at this

end Prims

/-! ## The Dirichlet principle on the dual tree -/

section Norm

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

variable {κ : Type v}

include hfg hF in
private theorem exists_primData (𝒟 : CellDissection F) (η : κ → Ω[F⁄ℂ])
    (hη : ∀ i (Q : Place ℂ F), 0 ≤ Q.ordDifferential (η i)) :
    ∃ (V : 𝒟.ιC → Set ℂ) (Ψ : κ → 𝒟.ιC → ℂ → ℂ), PrimData 𝒟 η V Ψ ∧
      (∀ C, StarConvex ℝ (𝒟.cell C).R.q (V C)) ∧ ∀ i C, Ψ i C (𝒟.cell C).R.q = 0 := by
  have hV : ∀ C : 𝒟.ιC, ∃ V : Set ℂ, IsOpen V ∧ StarConvex ℝ (𝒟.cell C).R.q V ∧
      (𝒟.cell C).R.K ⊆ V ∧ V ⊆ (𝒟.cell C).ζ.target ∧
      ∀ i, ∃ Ψ : ℂ → ℂ, Ψ (𝒟.cell C).R.q = 0 ∧
        ∀ w ∈ V, HasDerivAt Ψ (coeffIn (𝒟.cell C).ζ (η i) w) w := by
    intro C
    obtain ⟨W, hWo, hWq, hWstar, hKW, hsub⟩ :=
      AlgebraicCurve.RadialRegion.exists_isOpen_starConvex_subset (𝒟.cell C).R
        (𝒟.cell C).ζ.target (𝒟.cell C).ζ.open_target (fun z hz => (𝒟.cell C).hKt hz)
    refine ⟨W, hWo, hWstar, hKW, hsub, fun i => ?_⟩
    have hdiff : DifferentiableOn ℂ (coeffIn (𝒟.cell C).ζ (η i)) W :=
      fun w hw => (analyticAt_coeff hfg hF (𝒟.cell C) (hsub hw)
        (hη i _)).differentiableAt.differentiableWithinAt
    obtain ⟨Ψ, hΨ0, hΨ⟩ := Complex.exists_hasDerivAt_of_starConvex hWo hWq hWstar hdiff
    exact ⟨Ψ, hΨ0, hΨ⟩
  choose V hVo hVstar hKV hVt hΨex using hV
  choose Ψ hΨ0 hΨ using hΨex
  exact ⟨V, fun i C => Ψ C i, ⟨hVo, hKV, hVt, fun i C => hΨ C i, hη⟩, hVstar,
    fun i C => hΨ0 C i⟩

include hfg hF in
private theorem exists_isJump {𝒟 : CellDissection F} {η : κ → Ω[F⁄ℂ]} {V : 𝒟.ιC → Set ℂ}
    {Ψ : κ → 𝒟.ιC → ℂ → ℂ} (hP : PrimData 𝒟 η V Ψ) :
    ∃ J : 𝒟.ιE → κ → ℂ, IsJump 𝒟 Ψ J := by
  classical
  have h : ∀ i, ∃ Ji : 𝒟.ιE → ℂ, ∀ e, ∀ s ∈ Icc
      ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
      ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
      Ψ i (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
        Ψ i (𝒟.arcOf (e, false)).1
          ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = Ji e := by
    intro i
    obtain ⟨Ji, hJi, -⟩ := book hfg hF 𝒟 (θ := η i) ∅
      (fun C v hv _ => absurd hv (Finset.notMem_empty v))
      (fun v hv => absurd hv (Finset.notMem_empty v)) (fun Q _ => hP.hη i Q)
      V hP.hVo hP.hKV hP.hVt (Ψ i) (hP.hΨ i)
    exact ⟨Ji, hJi⟩
  choose J hJ using h
  exact ⟨fun e i => J i e, fun i e s hs => hJ i e s hs⟩

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem primData_add_const {𝒟 : CellDissection F} {η : κ → Ω[F⁄ℂ]}
    {V : 𝒟.ιC → Set ℂ} {Ψ : κ → 𝒟.ιC → ℂ → ℂ} (hP : PrimData 𝒟 η V Ψ)
    (c : 𝒟.ιC → κ → ℂ) : PrimData 𝒟 η V (fun i C w => Ψ i C w + c C i) :=
  ⟨hP.hVo, hP.hKV, hP.hVt, fun i C w hw => by simpa using (hP.hΨ i C w hw).add_const (c C i),
    hP.hη⟩

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem isJump_add_const {𝒟 : CellDissection F} {Ψ : κ → 𝒟.ιC → ℂ → ℂ}
    {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J) (c : 𝒟.ιC → κ → ℂ) :
    IsJump 𝒟 (fun i C w => Ψ i C w + c C i)
      (fun e => J e + c (𝒟.arcOf (e, true)).1 - c (𝒟.arcOf (e, false)).1) := by
  intro i e s hs
  have := hJ i e s hs
  simp only [Pi.add_apply, Pi.sub_apply]
  linear_combination this

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem exists_normalising_const (𝒟 : CellDissection F) (𝒯s : Finset 𝒟.ιE)
    (h𝒯s : ∀ C C' : 𝒟.ιC, ∃! c : 𝒟.ιE → ℤ, (∀ e ∉ 𝒯s, c e = 0) ∧
      ∀ D, (∑ e with (𝒟.arcOf (e, true)).1 = D, c e) -
          (∑ e with (𝒟.arcOf (e, false)).1 = D, c e) =
        (if D = C' then (1 : ℤ) else 0) - (if D = C then 1 else 0))
    (J : 𝒟.ιE → κ → ℂ) (C₀ : 𝒟.ιC) (a₀ : κ → ℂ) :
    ∃ c : 𝒟.ιC → κ → ℂ, c C₀ = -a₀ ∧
      ∀ e ∈ 𝒯s, J e + c (𝒟.arcOf (e, true)).1 - c (𝒟.arcOf (e, false)).1 = 0 := by
  classical
  choose ch hch huniq using fun C => h𝒯s C₀ C
  refine ⟨fun C => -(∑ e, (ch C e : ℂ) • J e) - a₀, ?_, ?_⟩
  ·
    have h0 : ch C₀ = 0 := (huniq C₀ 0 ⟨fun _ _ => rfl, fun D => by simp⟩).symm
    simp [h0]
  · intro e he
    have hkey : ch (𝒟.arcOf (e, true)).1 =
        fun f => ch (𝒟.arcOf (e, false)).1 f + if f = e then 1 else 0 := by
      refine (huniq (𝒟.arcOf (e, true)).1 _ ⟨fun f hf => ?_, fun D => ?_⟩).symm
      · show ch (𝒟.arcOf (e, false)).1 f + (if f = e then 1 else 0) = 0
        rw [(hch (𝒟.arcOf (e, false)).1).1 f hf, ite_eq_right (fun h => hf (by rw [h]; exact he)),
          add_zero]
      · have hb := (hch (𝒟.arcOf (e, false)).1).2 D
        have h1 : (∑ f with (𝒟.arcOf (f, true)).1 = D,
            (ch (𝒟.arcOf (e, false)).1 f + if f = e then (1 : ℤ) else 0)) =
            (∑ f with (𝒟.arcOf (f, true)).1 = D, ch (𝒟.arcOf (e, false)).1 f) +
              if (𝒟.arcOf (e, true)).1 = D then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 : (∑ f with (𝒟.arcOf (f, false)).1 = D,
            (ch (𝒟.arcOf (e, false)).1 f + if f = e then (1 : ℤ) else 0)) =
            (∑ f with (𝒟.arcOf (f, false)).1 = D, ch (𝒟.arcOf (e, false)).1 f) +
              if (𝒟.arcOf (e, false)).1 = D then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show (∑ f with (𝒟.arcOf (f, true)).1 = D,
            (ch (𝒟.arcOf (e, false)).1 f + if f = e then (1 : ℤ) else 0)) -
          (∑ f with (𝒟.arcOf (f, false)).1 = D,
            (ch (𝒟.arcOf (e, false)).1 f + if f = e then (1 : ℤ) else 0)) = _
        rw [h1, h2]
        simp only [@eq_comm _ (𝒟.arcOf (e, true)).1 D,
          @eq_comm _ (𝒟.arcOf (e, false)).1 D]
        split_ifs at hb ⊢ <;> linarith
    have hsum : ∑ f, (ch (𝒟.arcOf (e, true)).1 f : ℂ) • J f =
        (∑ f, (ch (𝒟.arcOf (e, false)).1 f : ℂ) • J f) + J e := by
      rw [hkey]
      have : ∀ f, (((ch (𝒟.arcOf (e, false)).1 f + if f = e then (1 : ℤ) else 0 : ℤ) : ℂ)) •
          J f = (ch (𝒟.arcOf (e, false)).1 f : ℂ) • J f + if f = e then J f else 0 := by
        intro f; split_ifs <;> push_cast <;> simp [add_smul]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    show J e + (-(∑ f, (ch (𝒟.arcOf (e, true)).1 f : ℂ) • J f) - a₀) -
      (-(∑ f, (ch (𝒟.arcOf (e, false)).1 f : ℂ) • J f) - a₀) = 0
    rw [hsum]
    abel

include hfg hF in
private theorem exists_normalised (𝒟 : CellDissection F) (η : κ → Ω[F⁄ℂ])
    (hη : ∀ i (Q : Place ℂ F), 0 ≤ Q.ordDifferential (η i)) (𝒯s : Finset 𝒟.ιE)
    (h𝒯s : ∀ C C' : 𝒟.ιC, ∃! c : 𝒟.ιE → ℤ, (∀ e ∉ 𝒯s, c e = 0) ∧
      ∀ D, (∑ e with (𝒟.arcOf (e, true)).1 = D, c e) -
          (∑ e with (𝒟.arcOf (e, false)).1 = D, c e) =
        (if D = C' then (1 : ℤ) else 0) - (if D = C then 1 else 0))
    (C₀ : 𝒟.ιC) (w₀ : ℂ) :
    ∃ (V : 𝒟.ιC → Set ℂ) (Ψ : κ → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → κ → ℂ),
      PrimData 𝒟 η V Ψ ∧ (∀ C, StarConvex ℝ (𝒟.cell C).R.q (V C)) ∧ IsJump 𝒟 Ψ J ∧
      (∀ e ∈ 𝒯s, J e = 0) ∧ ∀ i, Ψ i C₀ w₀ = 0 := by
  obtain ⟨V, Ψ0, hP0, hVstar, -⟩ := exists_primData hfg hF 𝒟 η hη
  obtain ⟨J0, hJ0⟩ := exists_isJump hfg hF hP0
  obtain ⟨c, hc0, hcJ⟩ := exists_normalising_const 𝒟 𝒯s h𝒯s J0 C₀ fun i => Ψ0 i C₀ w₀
  refine ⟨V, fun i C w => Ψ0 i C w + c C i, _, primData_add_const hP0 c, hVstar,
    isJump_add_const hJ0 c, hcJ, fun i => ?_⟩
  simp [hc0]

end Norm

end JumpsProof

theorem AlgebraicCurve.CellDissection.exists_primitives_jump_eq_zero_of_dualTree
    (F : Type u) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : CellDissection F) (κ : Type*) (η : κ → Ω[F⁄ℂ])
    (hη : ∀ i (Q : Place ℂ F), 0 ≤ Q.ordDifferential (η i)) (𝒯s : Finset 𝒟.ιE)
    (h𝒯s : ∀ C C' : 𝒟.ιC, ∃! c : 𝒟.ιE → ℤ, (∀ e ∉ 𝒯s, c e = 0) ∧
      ∀ D, (∑ e with (𝒟.arcOf (e, true)).1 = D, c e) -
          (∑ e with (𝒟.arcOf (e, false)).1 = D, c e) =
        (if D = C' then (1 : ℤ) else 0) - (if D = C then 1 else 0))
    (C₀ : 𝒟.ιC) (w₀ : ℂ) :
    ∃ (V : 𝒟.ιC → Set ℂ) (Ψ : κ → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → κ → ℂ),
      (∀ C, IsOpen (V C)) ∧ (∀ C, (𝒟.cell C).R.K ⊆ V C) ∧ (∀ C, V C ⊆ (𝒟.cell C).ζ.target) ∧
      (∀ C, StarConvex ℝ (𝒟.cell C).R.q (V C)) ∧
      (∀ i C, ∀ w ∈ V C, HasDerivAt (Ψ i C) (coeffIn (𝒟.cell C).ζ (η i) w) w) ∧
      (∀ i (e : 𝒟.ιE),
      ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
        Ψ i (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
          Ψ i (𝒟.arcOf (e, false)).1
            ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e i) ∧
      (∀ e ∈ 𝒯s, J e = 0) ∧ ∀ i, Ψ i C₀ w₀ = 0 := by
  obtain ⟨V, Ψ, J, hP, hstar, hJ, hJ0, hΨ0⟩ :=
    JumpsProof.exists_normalised hfg hF 𝒟 η hη 𝒯s h𝒯s C₀ w₀
  exact ⟨V, Ψ, J, hP.hVo, hP.hKV, hP.hVt, hstar, hP.hΨ, hJ, hJ0, hΨ0⟩

/-! ## The Kirchhoff law and the word formula for the jumps of a primitive

The remainder of the pin's `S_AlgebraicCurve_CellDissection_jump_kirchhoff_and_wordFormula_of_primitives`
(1,314 lines), carried whole: the per-arc fundamental theorem `arc_ftc`, the Kirchhoff law
`jump_kirchhoff` on the edge graph, the `ℂ`-valued and vector-valued forms `jumps_kirchhoff` /
`closure_jumps_le`, the arc-value package `Avec`/`Bvec`/`Ivec` with `Bvec_sub_Avec`,
`jump_eq_Bvec_sub_Avec`, `gvec_eq_of_link`, `Bvec_eq_gvec`, `Avec_eq_gvec` and `corner`, the word
identity `word_identity` on a chord diagram, the counting matrix `wordChain` and its `FlowDecomp`
form, `JumpFormula`/`wordMatrix` with `jump_formula`, `closure_jumps_le_zv`, and the span lemma
`image_finset_eq_range_jc` the headline's second conjunct consumes. -/

namespace JumpsProof

/-! ### The fundamental theorem along one arc -/

section ArcFtc

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
private theorem arc_ftc (C : Cell F) (k : Fin C.R.N) {V : Set ℂ} (hKV : C.R.K ⊆ V)
    {η : Ω[F⁄ℂ]} {Ψ : ℂ → ℂ} (hΨ : ∀ w ∈ V, HasDerivAt Ψ (coeffIn C.ζ η w) w)
    (hη : ∀ s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ), 0 ≤ (C.bdry s).ordDifferential η) :
    (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), gθ C η s) =
      Ψ (C.R.loop (C.R.φs k.succ)) - Ψ (C.R.loop (C.R.φs k.castSucc)) := by
  have hab := arc_lt C.R k
  have hgd : ContinuousOn (gθd C k η) (Icc (C.R.φs k.castSucc) (C.R.φs k.succ)) :=
    continuousOn_gθd hfg hF C k hη
  obtain ⟨-, hI⟩ := arc_twin hab hgd (H := gθ C η) fun s hs => gθ_eq_gθd C k η hs
  rw [hI]
  refine integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Ψ (C.R.loop s)) hab.le ?_ ?_
    ((hgd.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable)
  · intro s hs
    exact ((hΨ _ (hKV (loop_mem_K C.R s))).continuousAt.comp
      (continuous_loop C.R).continuousAt).continuousWithinAt
  · intro s hs
    have hγ : HasDerivAt C.R.loop (C.R.loop' s) s := by
      rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab (C.R.hC2 k) hs
    have := (hΨ _ (hKV (loop_mem_K C.R s))).comp s hγ
    rw [← gθ_eq_gθd C k η hs]
    exact this

end ArcFtc
/-! ### The Kirchhoff law: the divergence of the jump vector vanishes -/

section Kirchhoff

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
open scoped Classical in
private theorem jump_kirchhoff (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (Ψ : 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → ℂ)
    (hJ : ∀ e : 𝒟.ιE, ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
        ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
      Ψ (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
        Ψ (𝒟.arcOf (e, false)).1
          ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e)
    (v : 𝒟.ιV) :
    (∑ e with (𝒟.ends e).2 = v, J e) = ∑ e with (𝒟.ends e).1 = v, J e := by

  set Vs : (Σ D : 𝒟.ιC, Fin (𝒟.cell D).R.N) → ℂ :=
    fun p => Ψ p.1 ((𝒟.cell p.1).R.loop ((𝒟.cell p.1).R.φs p.2.castSucc)) with hVs
  set Ve : (Σ D : 𝒟.ιC, Fin (𝒟.cell D).R.N) → ℂ :=
    fun p => Ψ p.1 ((𝒟.cell p.1).R.loop ((𝒟.cell p.1).R.φs p.2.succ)) with hVe
  set startV : 𝒟.ιE × Bool → 𝒟.ιV :=
    fun q => if q.2 then (𝒟.ends q.1).1 else (𝒟.ends q.1).2 with hstartV
  set endV : 𝒟.ιE × Bool → 𝒟.ιV :=
    fun q => if q.2 then (𝒟.ends q.1).2 else (𝒟.ends q.1).1 with hendV

  have hends : ∀ p : (Σ D : 𝒟.ιC, Fin (𝒟.cell D).R.N),
      (𝒟.cell p.1).bdry ((𝒟.cell p.1).R.φs p.2.castSucc) = 𝒟.vert (startV (𝒟.side p.1 p.2)) ∧
      (𝒟.cell p.1).bdry ((𝒟.cell p.1).R.φs p.2.succ) = 𝒟.vert (endV (𝒟.side p.1 p.2)) := by
    rintro ⟨D, k⟩
    exact 𝒟.arc_ends D k

  have hJe : ∀ e, J e = Ve (𝒟.arcOf (e, true)) - Vs (𝒟.arcOf (e, false)) := by
    intro e
    set p := 𝒟.arcOf (e, true) with hp
    set p' := 𝒟.arcOf (e, false) with hp'
    have h := hJ e _ (right_mem_Icc.2 (arc_lt _ p.2).le)
    rw [← h]
    congr 1
    simp only [hVs]
    congr 1

    have h1 := (hends p).2
    have h2 := (hends p').1
    rw [hp, side_arcOf] at h1
    rw [hp', side_arcOf] at h2
    simp only [hendV, hstartV, ite_true, ite_false, Bool.false_eq_true] at h1 h2
    rw [← hp] at h1
    rw [← hp'] at h2
    rw [h1, ← h2]
    exact (bdry_mem _ _).2
  have hJs : ∀ e, J e = Vs (𝒟.arcOf (e, true)) - Ve (𝒟.arcOf (e, false)) := by
    intro e
    set p := 𝒟.arcOf (e, true) with hp
    set p' := 𝒟.arcOf (e, false) with hp'
    have h := hJ e _ (left_mem_Icc.2 (arc_lt _ p.2).le)
    rw [← h]
    congr 1
    simp only [hVe]
    congr 1
    have h1 := (hends p).1
    have h2 := (hends p').2
    rw [hp, side_arcOf] at h1
    rw [hp', side_arcOf] at h2
    simp only [hendV, hstartV, ite_true, ite_false, Bool.false_eq_true] at h1 h2
    rw [← hp] at h1
    rw [← hp'] at h2
    rw [h1, ← h2]
    exact (bdry_mem _ _).2

  have hbij : Function.Bijective (𝒟.arcOf) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun p => 𝒟.side p.1 p.2, fun q => side_arcOf 𝒟 q, fun p => arcOf_side 𝒟 p⟩
  set T : (Σ D : 𝒟.ιC, Fin (𝒟.cell D).R.N) → ℂ := fun p =>
    (if endV (𝒟.side p.1 p.2) = v then Ve p else 0) -
      (if startV (𝒟.side p.1 p.2) = v then Vs p else 0) with hT
  have hsumT : ∑ p : (Σ D : 𝒟.ιC, Fin (𝒟.cell D).R.N), T p = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun D _ => ?_

    set G : ℝ → ℂ := fun φ =>
      if (𝒟.cell D).bdry φ = 𝒟.vert v then Ψ D ((𝒟.cell D).R.loop φ) else 0 with hG
    have hTk : ∀ k : Fin (𝒟.cell D).R.N,
        T ⟨D, k⟩ = G ((𝒟.cell D).R.φs k.succ) - G ((𝒟.cell D).R.φs k.castSucc) := by
      intro k
      obtain ⟨h1, h2⟩ := hends ⟨D, k⟩
      dsimp only at h1 h2
      simp only [hT, hG, hVe, hVs]
      rw [h1, h2, hvert.eq_iff, hvert.eq_iff]
      split_ifs <;> rfl
    simp_rw [hTk]
    rw [Finset.sum_sub_distrib]
    have h2 := Fin.sum_univ_castSucc (fun i : Fin ((𝒟.cell D).R.N + 1) => G ((𝒟.cell D).R.φs i))
    have h3 := Fin.sum_univ_succ (fun i : Fin ((𝒟.cell D).R.N + 1) => G ((𝒟.cell D).R.φs i))
    have hlast : G ((𝒟.cell D).R.φs (Fin.last _)) = G ((𝒟.cell D).R.φs 0) := by
      have hloop2 : ∀ ψ : ℝ, (𝒟.cell D).R.loop (ψ + 2 * π) = (𝒟.cell D).R.loop ψ := by
        intro ψ
        simp only [RadialRegion.loop, (𝒟.cell D).R.hper ψ, exp_mul_I_add_two_pi]
      have hbdry2 : ∀ ψ : ℝ, (𝒟.cell D).bdry (ψ + 2 * π) = (𝒟.cell D).bdry ψ := by
        intro ψ
        show (𝒟.cell D).ζ.symm ((𝒟.cell D).R.loop (ψ + 2 * π)) =
          (𝒟.cell D).ζ.symm ((𝒟.cell D).R.loop ψ)
        rw [hloop2 ψ]
      rw [(𝒟.cell D).R.hφN, (𝒟.cell D).R.hφ0, show (2 * π : ℝ) = 0 + 2 * π by ring]
      simp only [hG, hbdry2, hloop2]
    linear_combination h2 - h3 + hlast
  have hsumT' : ∑ q : 𝒟.ιE × Bool, T (𝒟.arcOf q) = 0 := by
    rw [hbij.sum_comp T]; exact hsumT
  rw [Fintype.sum_prod_type] at hsumT'
  simp only [Fintype.sum_bool, hT, side_arcOf, hendV, hstartV, ite_true, ite_false,
    Bool.false_eq_true] at hsumT'

  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ hsumT'
  refine Finset.sum_congr rfl fun e _ => ?_
  have hE : Ve (𝒟.arcOf (e, true)) - Vs (𝒟.arcOf (e, false)) =
      Vs (𝒟.arcOf (e, true)) - Ve (𝒟.arcOf (e, false)) := by rw [← hJe, ← hJs]
  rw [hJe e]
  split_ifs <;> first | (linear_combination (-1 : ℂ) * hE) | ring1

end Kirchhoff
/-! ### The circulation law, vector-valued, and the span of the jumps -/

section Cycles

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable {κ : Type v}

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem jumps_kirchhoff (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    {Ψ : κ → 𝒟.ιC → ℂ → ℂ} {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J) (w : 𝒟.ιV) :
    (∑ e with (𝒟.ends e).2 = w, J e) = ∑ e with (𝒟.ends e).1 = w, J e := by
  funext i
  simp only [Finset.sum_apply]
  exact jump_kirchhoff 𝒟 hvert (Ψ i) (fun e => J e i) (hJ i) w

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem closure_jumps_le (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    {𝒯 𝒯s : Finset 𝒟.ιE} {Z : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hZ : ∀ f : 𝒟.ιE → κ → ℂ,
      (∀ w, (∑ e with (𝒟.ends e).2 = w, f e) = ∑ e with (𝒟.ends e).1 = w, f e) →
      ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j)
    {Ψ : κ → 𝒟.ιC → ℂ → ℂ} {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J)
    (hJ0 : ∀ e ∈ 𝒯s, J e = 0) :
    AddSubgroup.closure (Set.range J) ≤
      AddSubgroup.closure ((fun j => J j) '' ((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE)) := by
  classical
  rw [AddSubgroup.closure_le]
  rintro _ ⟨f, rfl⟩
  have hdec : J f = ∑ j ∈ 𝒯ᶜ, Z j f • J j := hZ J (jumps_kirchhoff 𝒟 hvert hJ) f
  rw [hdec]
  refine AddSubgroup.sum_mem _ fun j hj => ?_
  by_cases hjs : j ∈ 𝒯s
  · rw [hJ0 j hjs, smul_zero]; exact zero_mem _
  · have hmem : J j ∈ (fun j => J j) '' ((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE) := by
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.coe_compl, Finset.coe_union, Set.mem_compl_iff, Set.mem_union,
        Finset.mem_coe, not_or]
      exact ⟨Finset.mem_compl.1 hj, hjs⟩
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hmem) _

end Cycles
/-! ### The arc values of a primitive: `Avec`, `Bvec`, `Ivec` -/

section WordId

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

variable {κ : Type v} [Fintype κ]
variable {𝒟 : CellDissection F} {η : κ → Ω[F⁄ℂ]} {V : 𝒟.ιC → Set ℂ}
  {Ψ : κ → 𝒟.ιC → ℂ → ℂ}

variable (𝒟 Ψ) in
private noncomputable def Avec (q : 𝒟.ιE × Bool) : κ → ℂ := fun i =>
  Ψ i (𝒟.arcOf q).1 ((𝒟.cell (𝒟.arcOf q).1).R.loop
    ((𝒟.cell (𝒟.arcOf q).1).R.φs (𝒟.arcOf q).2.castSucc))

variable (𝒟 Ψ) in
private noncomputable def Bvec (q : 𝒟.ιE × Bool) : κ → ℂ := fun i =>
  Ψ i (𝒟.arcOf q).1 ((𝒟.cell (𝒟.arcOf q).1).R.loop
    ((𝒟.cell (𝒟.arcOf q).1).R.φs (𝒟.arcOf q).2.succ))

variable (𝒟 η) in
private noncomputable def Ivec (e : 𝒟.ιE) : κ → ℂ := fun i => 𝒟.edgeInt (η i) e

include hfg hF in
omit [Fintype κ] in
private theorem Bvec_sub_Avec (hP : PrimData 𝒟 η V Ψ) (q : 𝒟.ιE × Bool) :
    Bvec 𝒟 Ψ q - Avec 𝒟 Ψ q = (if q.2 then (1 : ℂ) else -1) • Ivec 𝒟 η q.1 := by
  obtain ⟨e, σ⟩ := q
  funext i
  have hftc := arc_ftc hfg hF (𝒟.cell (𝒟.arcOf (e, σ)).1) (𝒟.arcOf (e, σ)).2 (hP.hKV _)
    (hP.hΨ i _) (fun s _ => hP.hη i _)
  simp only [Bvec, Avec, Ivec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hftc]
  cases σ
  · have := minusArc_integral hfg hF 𝒟 (θ := η i) e (fun s _ => hP.hη i _)
    simp only [CellPeriods.arcInt] at this
    rw [this]; simp
  · simp [AlgebraicCurve.CellDissection.edgeInt]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem jump_eq_Bvec_sub_Avec {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J) (j : 𝒟.ιE) :
    J j = Bvec 𝒟 Ψ (j, true) - Avec 𝒟 Ψ (j, false) := by
  funext i
  set Cp := 𝒟.cell (𝒟.arcOf (j, true)).1 with hCp
  set kp := (𝒟.arcOf (j, true)).2 with hkp
  have hb : Cp.R.φs kp.succ ∈ Icc (Cp.R.φs kp.castSucc) (Cp.R.φs kp.succ) :=
    right_mem_Icc.2 (arc_lt Cp.R kp).le
  have h := hJ i j _ hb

  have hx : Cp.bdry (Cp.R.φs kp.succ) = 𝒟.vert (𝒟.ends j).2 := by
    have := (𝒟.arc_ends (𝒟.arcOf (j, true)).1 (𝒟.arcOf (j, true)).2).2
    rw [side_arcOf] at this; simpa using this
  have hx' : (𝒟.cell (𝒟.arcOf (j, false)).1).bdry
      ((𝒟.cell (𝒟.arcOf (j, false)).1).R.φs (𝒟.arcOf (j, false)).2.castSucc) =
        𝒟.vert (𝒟.ends j).2 := by
    have := (𝒟.arc_ends (𝒟.arcOf (j, false)).1 (𝒟.arcOf (j, false)).2).1
    rw [side_arcOf] at this; simpa using this
  have hζ : (𝒟.cell (𝒟.arcOf (j, false)).1).ζ (Cp.bdry (Cp.R.φs kp.succ)) =
      (𝒟.cell (𝒟.arcOf (j, false)).1).R.loop
        ((𝒟.cell (𝒟.arcOf (j, false)).1).R.φs (𝒟.arcOf (j, false)).2.castSucc) := by
    rw [hx, ← hx']
    exact (bdry_mem _ _).2
  simp only [Pi.sub_apply, Bvec, Avec]
  rw [← h, hζ]

/-! ### The corners of the word: linking along the `𝒯s`-edges -/

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem gvec_eq_of_link {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J) {𝒯s : Finset 𝒟.ιE}
    (hJ0 : ∀ e ∈ 𝒯s, J e = 0) {v : 𝒟.ιV} {D D' : 𝒟.ιC} {g : 𝒟.ιE} (hg : g ∈ 𝒯s)
    (hDD' : ((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
      ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D))
    (hv : v = (𝒟.ends g).1 ∨ v = (𝒟.ends g).2) :
    gvec 𝒟 Ψ (𝒟.vert v) D = gvec 𝒟 Ψ (𝒟.vert v) D' := by

  set Cp := 𝒟.cell (𝒟.arcOf (g, true)).1 with hCp
  set kp := (𝒟.arcOf (g, true)).2 with hkp
  obtain ⟨s, hs, hsx⟩ : ∃ s ∈ Icc (Cp.R.φs kp.castSucc) (Cp.R.φs kp.succ),
      Cp.bdry s = 𝒟.vert v := by
    have he := 𝒟.arc_ends (𝒟.arcOf (g, true)).1 (𝒟.arcOf (g, true)).2
    rw [side_arcOf] at he
    simp only [ite_true] at he
    rcases hv with rfl | rfl
    · exact ⟨_, left_mem_Icc.2 (arc_lt Cp.R kp).le, he.1⟩
    · exact ⟨_, right_mem_Icc.2 (arc_lt Cp.R kp).le, he.2⟩
  have hkey : gvec 𝒟 Ψ (𝒟.vert v) (𝒟.arcOf (g, true)).1 =
      gvec 𝒟 Ψ (𝒟.vert v) (𝒟.arcOf (g, false)).1 := by
    funext i
    have h := hJ i g s hs
    rw [hJ0 g hg] at h
    simp only [Pi.zero_apply] at h
    simp only [gvec]
    rw [← hsx, (bdry_mem Cp s).2]
    exact sub_eq_zero.1 h
  rcases hDD' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hkey
  · exact hkey.symm

private def endV (𝒟 : CellDissection F) (q : 𝒟.ιE × Bool) : 𝒟.ιV :=
  if q.2 then (𝒟.ends q.1).2 else (𝒟.ends q.1).1

private def startV (𝒟 : CellDissection F) (q : 𝒟.ιE × Bool) : 𝒟.ιV :=
  if q.2 then (𝒟.ends q.1).1 else (𝒟.ends q.1).2

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem Bvec_eq_gvec (q : 𝒟.ιE × Bool) :
    Bvec 𝒟 Ψ q = gvec 𝒟 Ψ (𝒟.vert (endV 𝒟 q)) (𝒟.arcOf q).1 := by
  have he := (𝒟.arc_ends (𝒟.arcOf q).1 (𝒟.arcOf q).2).2
  rw [side_arcOf] at he
  funext i
  simp only [Bvec, gvec, endV]
  rw [← he, (bdry_mem _ _).2]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem Avec_eq_gvec (q : 𝒟.ιE × Bool) :
    Avec 𝒟 Ψ q = gvec 𝒟 Ψ (𝒟.vert (startV 𝒟 q)) (𝒟.arcOf q).1 := by
  have he := (𝒟.arc_ends (𝒟.arcOf q).1 (𝒟.arcOf q).2).1
  rw [side_arcOf] at he
  funext i
  simp only [Avec, gvec, startV]
  rw [← he, (bdry_mem _ _).2]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem corner {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J) {𝒯s : Finset 𝒟.ιE}
    (hJ0 : ∀ e ∈ 𝒯s, J e = 0) {q q' : 𝒟.ιE × Bool} (hv : endV 𝒟 q = startV 𝒟 q')
    (hcs : ∃ cs : List 𝒟.ιC, cs.head? = some (𝒟.arcOf q).1 ∧
      cs.getLast? = some (𝒟.arcOf q').1 ∧
      cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
        (((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
          ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D)) ∧
        (endV 𝒟 q = (𝒟.ends g).1 ∨ endV 𝒟 q = (𝒟.ends g).2))) :
    Bvec 𝒟 Ψ q = Avec 𝒟 Ψ q' := by
  obtain ⟨cs, hhd, hlast, hch⟩ := hcs
  rw [Bvec_eq_gvec, Avec_eq_gvec, ← hv]
  set x := 𝒟.vert (endV 𝒟 q) with hx
  have hall : ∀ D ∈ cs, gvec 𝒟 Ψ x D = gvec 𝒟 Ψ x (𝒟.arcOf q).1 := by
    refine hch.induction (fun D => gvec 𝒟 Ψ x D = gvec 𝒟 Ψ x (𝒟.arcOf q).1) cs ?_ ?_
    · rintro D D' ⟨g, hg, hDD', hvg⟩ hD
      rw [← hD]
      exact (gvec_eq_of_link hJ hJ0 hg hDD' hvg).symm
    · intro hne
      obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.1 hhd
      rfl
  exact (hall _ (List.mem_of_getLast? hlast)).symm

include hfg hF in
private theorem word_identity (hP : PrimData 𝒟 η V Ψ) {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J)
    {𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0) {m : ℕ} [NeZero m]
    (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s})
    (hW1 : ∀ i : ZMod m, endV 𝒟 (wd i).1 = startV 𝒟 (wd (i + 1)).1 ∧
      ∃ cs : List 𝒟.ιC, cs.head? = some (𝒟.arcOf (wd i).1).1 ∧
        cs.getLast? = some (𝒟.arcOf (wd (i + 1)).1).1 ∧
        cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
          (((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
            ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D)) ∧
          (endV 𝒟 (wd i).1 = (𝒟.ends g).1 ∨ endV 𝒟 (wd i).1 = (𝒟.ends g).2)))
    (j : 𝒟.ιE) (hj : j ∉ 𝒯s) :
    J j = -∑ i ∈ Finset.univ.filter (fun i : ZMod m => i ≠ wd.symm ⟨(j, true), hj⟩ ∧
        (i - wd.symm ⟨(j, true), hj⟩).val < (wd.symm ⟨(j, false), hj⟩ - wd.symm ⟨(j, true), hj⟩).val),
      (if (wd i).1.2 then (1 : ℂ) else -1) • Ivec 𝒟 η (wd i).1.1 := by
  classical
  set α : ZMod m := wd.symm ⟨(j, true), hj⟩ with hα
  set β : ZMod m := wd.symm ⟨(j, false), hj⟩ with hβ
  set D : ℕ := (β - α).val with hD
  have hαβ : α ≠ β := by
    intro h
    have := wd.symm.injective (hα.symm.trans (h.trans hβ))
    simp at this
  have hD0 : 0 < D := by
    rw [hD, Nat.pos_iff_ne_zero]
    intro h0
    exact hαβ (eq_of_sub_eq_zero ((ZMod.val_eq_zero _).1 h0)).symm
  have hDm : D < m := ZMod.val_lt _
  have hwdα : (wd α).1 = (j, true) := by rw [hα, Equiv.apply_symm_apply]
  have hwdβ : (wd β).1 = (j, false) := by rw [hβ, Equiv.apply_symm_apply]

  set T : ZMod m → κ → ℂ := fun i => (if (wd i).1.2 then (1 : ℂ) else -1) • Ivec 𝒟 η (wd i).1.1
    with hT

  have htel : ∀ d : ℕ, 1 ≤ d → d ≤ D →
      Avec 𝒟 Ψ (wd (α + d)).1 = Bvec 𝒟 Ψ (j, true) + ∑ d' ∈ Finset.Ico 1 d, T (α + d') := by
    intro d hd1 hdD
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      ·
        simp only [zero_add, Nat.cast_one, Finset.Ico_self, Finset.sum_empty, add_zero]
        rw [← hwdα]
        exact ((corner hJ hJ0 (hW1 α).1 (hW1 α).2)).symm
      · have ih' := ih hdpos (by omega)
        rw [Finset.sum_Ico_succ_top hdpos, ← add_assoc, ← ih']

        have hc := corner hJ hJ0 (hW1 (α + d)).1 (hW1 (α + d)).2
        have hstep := Bvec_sub_Avec hfg hF hP (wd (α + d)).1
        push_cast
        rw [← add_assoc, ← hc]
        rw [hT]
        simp only
        rw [← hstep]
        abel

  have hαD : α + (D : ZMod m) = β := by
    rw [hD, ZMod.natCast_zmod_val]; abel
  have hfinal := htel D hD0 le_rfl
  rw [hαD, hwdβ] at hfinal

  rw [jump_eq_Bvec_sub_Avec hJ j, hfinal]

  have hsum : ∑ d' ∈ Finset.Ico 1 D, T (α + d') =
      ∑ i ∈ Finset.univ.filter (fun i : ZMod m => i ≠ α ∧ (i - α).val < D), T i := by
    refine Finset.sum_nbij' (fun d' => α + (d' : ZMod m)) (fun i => (i - α).val) ?_ ?_ ?_ ?_ ?_
    · intro d' hd'
      rw [Finset.mem_Ico] at hd'
      have hd'm : d' < m := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left,
        ZMod.val_cast_of_lt hd'm]
      refine ⟨fun h => ?_, hd'.2⟩
      have : ((d' : ℕ) : ZMod m) = 0 := by
        have := congrArg (· - α) h; simpa using this
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_Ico]
      refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hi.1 ?_, hi.2⟩
      exact eq_of_sub_eq_zero ((ZMod.val_eq_zero _).1 h0)
    · intro d' hd'
      rw [Finset.mem_Ico] at hd'
      have hd'm : d' < m := by omega
      simp only [add_sub_cancel_left, ZMod.val_cast_of_lt hd'm]
    · intro i hi
      simp only [ZMod.natCast_zmod_val, add_sub_cancel]
    · intro d' hd'
      rfl
  rw [hsum]
  simp only [hT]
  abel

end WordId
/-! ### The counting matrix of the chord diagram -/

section Chords

variable {E : Type*} [Fintype E] [DecidableEq E] {𝒯s : Finset E} {m : ℕ} [NeZero m]

private def wordChain (wd : ZMod m ≃ {q : E × Bool // q.1 ∉ 𝒯s}) (e : E) (he : e ∉ 𝒯s) (f : E) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : ZMod m => i ≠ wd.symm ⟨(e, true), he⟩ ∧
      (i - wd.symm ⟨(e, true), he⟩).val <
        (wd.symm ⟨(e, false), he⟩ - wd.symm ⟨(e, true), he⟩).val),
    (if (wd i).1.2 then (1 : ℤ) else -1) * (if (wd i).1.1 = f then 1 else 0)

omit [Fintype E] in
private theorem wordChain_of_mem (wd : ZMod m ≃ {q : E × Bool // q.1 ∉ 𝒯s}) (e : E) (he : e ∉ 𝒯s)
    {f : E} (hf : f ∈ 𝒯s) : wordChain wd e he f = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ¬ (wd i).1.1 = f := fun h => (wd i).2 (h ▸ hf)
  rw [ite_eq_right h, mul_zero]

end Chords

/-! ### The jump formula from the word -/

section Identity

variable {F : Type u} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

variable {κ : Type v} [Fintype κ]
variable {𝒟 : CellDissection F}

private noncomputable def zv (Z : 𝒟.ιE → 𝒟.ιE → ℤ) (I : 𝒟.ιE → κ → ℂ) (l : 𝒟.ιE) : κ → ℂ :=
  ∑ e, (Z l e : ℂ) • I e

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem sum_chain_smul {𝒯 : Finset 𝒟.ιE} {Z : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hZ : ∀ f : 𝒟.ιE → ℤ,
      (∀ w, (∑ e with (𝒟.ends e).2 = w, f e) = ∑ e with (𝒟.ends e).1 = w, f e) →
      ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j)
    (p : 𝒟.ιE → ℤ)
    (hp : ∀ w, (∑ e with (𝒟.ends e).2 = w, p e) = ∑ e with (𝒟.ends e).1 = w, p e)
    (I : 𝒟.ιE → κ → ℂ) :
    ∑ f, (p f : ℂ) • I f = ∑ l ∈ 𝒯ᶜ, (p l : ℂ) • zv Z I l := by
  classical
  have hdec : ∀ f, p f = ∑ l ∈ 𝒯ᶜ, Z l f • p l := hZ p hp
  calc ∑ f, (p f : ℂ) • I f = ∑ f, ∑ l ∈ 𝒯ᶜ, ((Z l f * p l : ℤ) : ℂ) • I f := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        rw [hdec f]
        push_cast
        simp
    _ = ∑ l ∈ 𝒯ᶜ, ∑ f, ((Z l f * p l : ℤ) : ℂ) • I f := Finset.sum_comm
    _ = ∑ l ∈ 𝒯ᶜ, (p l : ℂ) • zv Z I l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [zv, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun f _ => ?_
        push_cast
        rw [mul_comm]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem sum_word_eq_sum_wordChain {𝒯s : Finset 𝒟.ιE} {m : ℕ} [NeZero m]
    (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}) (j : 𝒟.ιE) (hj : j ∉ 𝒯s)
    (I : 𝒟.ιE → κ → ℂ) :
    ∑ i ∈ Finset.univ.filter (fun i : ZMod m => i ≠ wd.symm ⟨(j, true), hj⟩ ∧
        (i - wd.symm ⟨(j, true), hj⟩).val <
          (wd.symm ⟨(j, false), hj⟩ - wd.symm ⟨(j, true), hj⟩).val),
      (if (wd i).1.2 then (1 : ℂ) else -1) • I (wd i).1.1 =
    ∑ f, (wordChain wd j hj f : ℂ) • I f := by
  classical
  simp only [wordChain]
  push_cast
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable {η : κ → Ω[F⁄ℂ]} {V : 𝒟.ιC → Set ℂ} {Ψ : κ → 𝒟.ιC → ℂ → ℂ}

private def JumpFormula (𝒯 𝒯s : Finset 𝒟.ιE) (Z : 𝒟.ιE → 𝒟.ιE → ℤ) (I : 𝒟.ιE → κ → ℂ)
    (J : 𝒟.ιE → κ → ℂ) (P : 𝒟.ιE → 𝒟.ιE → ℤ) : Prop :=
  ∀ j ∉ 𝒯s, J j = -∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, (P j l : ℂ) • zv Z I l

private noncomputable def wordMatrix {𝒯s : Finset 𝒟.ιE} {m : ℕ} [NeZero m]
    (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}) (j l : 𝒟.ιE) : ℤ :=
  if hj : j ∉ 𝒯s then wordChain wd j hj l else 0

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem wordMatrix_of_not_mem {𝒯s : Finset 𝒟.ιE} {m : ℕ} [NeZero m]
    (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}) {j : 𝒟.ιE} (hj : j ∉ 𝒯s) (l : 𝒟.ιE) :
    wordMatrix wd j l = wordChain wd j hj l := by
  simp [wordMatrix, hj]

include hfg hF in
private theorem jump_formula (hP : PrimData 𝒟 η V Ψ) {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hZ : ∀ f : 𝒟.ιE → ℤ,
      (∀ w, (∑ e with (𝒟.ends e).2 = w, f e) = ∑ e with (𝒟.ends e).1 = w, f e) →
      ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j)
    {m : ℕ} [NeZero m] (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s})
    (hW1 : ∀ i : ZMod m, endV 𝒟 (wd i).1 = startV 𝒟 (wd (i + 1)).1 ∧
      ∃ cs : List 𝒟.ιC, cs.head? = some (𝒟.arcOf (wd i).1).1 ∧
        cs.getLast? = some (𝒟.arcOf (wd (i + 1)).1).1 ∧
        cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
          (((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
            ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D)) ∧
          (endV 𝒟 (wd i).1 = (𝒟.ends g).1 ∨ endV 𝒟 (wd i).1 = (𝒟.ends g).2)))
    (hW3 : ∀ (e : 𝒟.ιE) (he : e ∉ 𝒯s) (w : 𝒟.ιV),
      (∑ f with (𝒟.ends f).2 = w, wordChain wd e he f) =
        ∑ f with (𝒟.ends f).1 = w, wordChain wd e he f) :
    JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 η) J (wordMatrix wd) := by
  classical
  intro j hj
  rw [word_identity hfg hF hP hJ hJ0 wd hW1 j hj, sum_word_eq_sum_wordChain wd j hj,
    sum_chain_smul hZ _ (hW3 j hj) (Ivec 𝒟 η)]
  congr 1

  rw [Finset.compl_union]
  have h0 : ∀ l ∈ 𝒯ᶜ, l ∉ 𝒯ᶜ ∩ 𝒯sᶜ → (wordChain wd j hj l : ℂ) • zv Z (Ivec 𝒟 η) l = 0 := by
    intro l hl hl'
    have hls : l ∈ 𝒯s := by
      by_contra h
      exact hl' (Finset.mem_inter.2 ⟨hl, Finset.mem_compl.2 h⟩)
    rw [wordChain_of_mem wd j hj hls, Int.cast_zero, zero_smul]
  rw [← Finset.sum_subset Finset.inter_subset_left h0]
  exact Finset.sum_congr rfl fun l _ => by rw [wordMatrix_of_not_mem wd hj]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [Fintype κ] in
private theorem closure_jumps_le_zv (hvert : Function.Injective 𝒟.vert) {Ψ : κ → 𝒟.ιC → ℂ → ℂ}
    {J : 𝒟.ιE → κ → ℂ} (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hZ' : ∀ f : 𝒟.ιE → κ → ℂ,
      (∀ w, (∑ e with (𝒟.ends e).2 = w, f e) = ∑ e with (𝒟.ends e).1 = w, f e) →
      ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j)
    {I : 𝒟.ιE → κ → ℂ}
    {P : 𝒟.ιE → 𝒟.ιE → ℤ} (hJF : JumpFormula 𝒯 𝒯s Z I J P) :
    AddSubgroup.closure (Set.range J) ≤
      AddSubgroup.closure ((zv Z I) '' ((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE)) := by
  classical
  refine (closure_jumps_le 𝒟 hvert hZ' hJ hJ0).trans ?_
  rw [AddSubgroup.closure_le]
  rintro _ ⟨j, hj, rfl⟩
  have hj' : j ∉ 𝒯s := by
    simp only [Finset.coe_compl, Finset.coe_union, Set.mem_compl_iff, Set.mem_union,
      Finset.mem_coe, not_or] at hj
    exact hj.2
  have hJj : J j = -∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, (P j l : ℂ) • zv Z I l := hJF j hj'
  simp only [hJj, Int.cast_smul_eq_zsmul]
  refine AddSubgroup.neg_mem _ (AddSubgroup.sum_mem _ fun l hl => ?_)
  have hmem : zv Z I l ∈ (zv Z I) '' ((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE) := ⟨l, hl, rfl⟩
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hmem) _

private noncomputable def per (Z : 𝒟.ιE → 𝒟.ιE → ℤ) (Iθ : 𝒟.ιE → ℂ) (j : 𝒟.ιE) : ℂ :=
  ∑ e, (Z j e : ℂ) * Iθ e

end Identity

end JumpsProof

private theorem image_finset_eq_range_jc {α β : Type*} (f : α → β) (s : Finset α) :
    f '' (s : Set α) = Set.range (fun l : s => f l) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, Finset.mem_coe.1 ha⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, Finset.mem_coe.2 ha, rfl⟩
theorem AlgebraicCurve.CellDissection.jump_kirchhoff_and_wordFormula_of_primitives
    (F : Type u) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert) (κ : Type*) [Fintype κ]
    (η : κ → Ω[F⁄ℂ]) (hη : ∀ i (Q : Place ℂ F), 0 ≤ Q.ordDifferential (η i))
    (V : 𝒟.ιC → Set ℂ) (hV : ∀ C, IsOpen (V C)) (hKV : ∀ C, (𝒟.cell C).R.K ⊆ V C)
    (hVt : ∀ C, V C ⊆ (𝒟.cell C).ζ.target) (Ψ : κ → 𝒟.ιC → ℂ → ℂ)
    (hΨ : ∀ i C, ∀ w ∈ V C, HasDerivAt (Ψ i C) (coeffIn (𝒟.cell C).ζ (η i) w) w)
    (J : 𝒟.ιE → κ → ℂ)
    (hJ : ∀ i (e : 𝒟.ιE),
      ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
        Ψ i (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
          Ψ i (𝒟.arcOf (e, false)).1
            ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e i)
    (𝒯 𝒯s : Finset 𝒟.ιE) (hJ0 : ∀ e ∈ 𝒯s, J e = 0) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (hZ : ∀ f : 𝒟.ιE → ℤ,
      (∀ w, (∑ e with (𝒟.ends e).2 = w, f e) = ∑ e with (𝒟.ends e).1 = w, f e) →
      ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j)
    (hZ' : ∀ f : 𝒟.ιE → κ → ℂ,
      (∀ w, (∑ e with (𝒟.ends e).2 = w, f e) = ∑ e with (𝒟.ends e).1 = w, f e) →
      ∀ e, f e = ∑ j ∈ 𝒯ᶜ, Z j e • f j)
    (hWD : (∃ e, e ∉ 𝒯s) → ∃ (m : ℕ) (_ : NeZero m) (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}),
      let startV : 𝒟.ιE × Bool → 𝒟.ιV := fun q => if q.2 then (𝒟.ends q.1).1 else (𝒟.ends q.1).2
      let endV : 𝒟.ιE × Bool → 𝒟.ιV := fun q => if q.2 then (𝒟.ends q.1).2 else (𝒟.ends q.1).1
      let pe : ∀ e : 𝒟.ιE, e ∉ 𝒯s → 𝒟.ιE → ℤ := fun e he e' =>
        ∑ i ∈ Finset.univ.filter
            (fun i : ZMod m => i ≠ wd.symm ⟨(e, true), he⟩ ∧
              (i - wd.symm ⟨(e, true), he⟩).val <
                (wd.symm ⟨(e, false), he⟩ - wd.symm ⟨(e, true), he⟩).val),
          (if (wd i).1.2 then (1 : ℤ) else (-1)) * (if (wd i).1.1 = e' then 1 else 0)
      (∀ i : ZMod m, endV (wd i).1 = startV (wd (i + 1)).1 ∧
        ∃ cs : List 𝒟.ιC, cs.head? = some (𝒟.arcOf (wd i).1).1 ∧
          cs.getLast? = some (𝒟.arcOf (wd (i + 1)).1).1 ∧
          cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
            (((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
              ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D)) ∧
            (endV (wd i).1 = (𝒟.ends g).1 ∨ endV (wd i).1 = (𝒟.ends g).2))) ∧
      ∀ (e : 𝒟.ιE) (he : e ∉ 𝒯s) (w : 𝒟.ιV),
        (∑ f with (𝒟.ends f).2 = w, pe e he f) = ∑ f with (𝒟.ends f).1 = w, pe e he f) :
    (∀ w, (∑ e with (𝒟.ends e).2 = w, J e) = ∑ e with (𝒟.ends e).1 = w, J e) ∧
    (∀ f : 𝒟.ιE, ∃ n : 𝒟.ιE → ℤ,
      J f = ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, (n l : ℂ) • ∑ e, (Z l e : ℂ) • fun i => 𝒟.edgeInt (η i) e) ∧
    ∀ (m : ℕ) (_ : NeZero m) (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}),
      let startV : 𝒟.ιE × Bool → 𝒟.ιV := fun q => if q.2 then (𝒟.ends q.1).1 else (𝒟.ends q.1).2
      let endV : 𝒟.ιE × Bool → 𝒟.ιV := fun q => if q.2 then (𝒟.ends q.1).2 else (𝒟.ends q.1).1
      let pe : ∀ e : 𝒟.ιE, e ∉ 𝒯s → 𝒟.ιE → ℤ := fun e he e' =>
        ∑ i ∈ Finset.univ.filter
            (fun i : ZMod m => i ≠ wd.symm ⟨(e, true), he⟩ ∧
              (i - wd.symm ⟨(e, true), he⟩).val <
                (wd.symm ⟨(e, false), he⟩ - wd.symm ⟨(e, true), he⟩).val),
          (if (wd i).1.2 then (1 : ℤ) else (-1)) * (if (wd i).1.1 = e' then 1 else 0)
      (∀ i : ZMod m, endV (wd i).1 = startV (wd (i + 1)).1 ∧
        ∃ cs : List 𝒟.ιC, cs.head? = some (𝒟.arcOf (wd i).1).1 ∧
          cs.getLast? = some (𝒟.arcOf (wd (i + 1)).1).1 ∧
          cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
            (((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
              ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D)) ∧
            (endV (wd i).1 = (𝒟.ends g).1 ∨ endV (wd i).1 = (𝒟.ends g).2))) →
      (∀ (e : 𝒟.ιE) (he : e ∉ 𝒯s) (w : 𝒟.ιV),
        (∑ f with (𝒟.ends f).2 = w, pe e he f) = ∑ f with (𝒟.ends f).1 = w, pe e he f) →
      ∀ (j : 𝒟.ιE) (hj : j ∉ 𝒯s),
        J j = -∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, (pe j hj l : ℂ) • ∑ e, (Z l e : ℂ) • fun i => 𝒟.edgeInt (η i) e := by
  classical
  have hP : JumpsProof.PrimData 𝒟 η V Ψ := ⟨hV, hKV, hVt, hΨ, hη⟩
  have hkir : ∀ w, (∑ e with (𝒟.ends e).2 = w, J e) = ∑ e with (𝒟.ends e).1 = w, J e := by
    intro w
    funext i
    simp only [Finset.sum_apply]
    exact JumpsProof.jump_kirchhoff 𝒟 hvert (Ψ i) (fun e => J e i) (hJ i) w
  have hformula : ∀ (m : ℕ) (_ : NeZero m) (wd : ZMod m ≃ {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}),
      (∀ i : ZMod m, JumpsProof.endV 𝒟 (wd i).1 = JumpsProof.startV 𝒟 (wd (i + 1)).1 ∧
        ∃ cs : List 𝒟.ιC, cs.head? = some (𝒟.arcOf (wd i).1).1 ∧
          cs.getLast? = some (𝒟.arcOf (wd (i + 1)).1).1 ∧
          cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
            (((𝒟.arcOf (g, true)).1 = D ∧ (𝒟.arcOf (g, false)).1 = D') ∨
              ((𝒟.arcOf (g, true)).1 = D' ∧ (𝒟.arcOf (g, false)).1 = D)) ∧
            (JumpsProof.endV 𝒟 (wd i).1 = (𝒟.ends g).1 ∨
              JumpsProof.endV 𝒟 (wd i).1 = (𝒟.ends g).2))) →
      (∀ (e : 𝒟.ιE) (he : e ∉ 𝒯s) (w : 𝒟.ιV),
        (∑ f with (𝒟.ends f).2 = w, JumpsProof.wordChain wd e he f) =
          ∑ f with (𝒟.ends f).1 = w, JumpsProof.wordChain wd e he f) →
      JumpsProof.JumpFormula 𝒯 𝒯s Z (JumpsProof.Ivec 𝒟 η) J (JumpsProof.wordMatrix wd) :=
    fun m hm wd hW1 hW3 => JumpsProof.jump_formula hfg hF hP hJ hJ0 hZ wd hW1 hW3
  refine ⟨hkir, fun f => ?_, fun m hm wd => ?_⟩
  · by_cases hL : ∃ e, e ∉ 𝒯s
    · obtain ⟨m, hm, wd, hW1, hW3⟩ := hWD hL
      have hJF := hformula m hm wd hW1 hW3
      have hmem := JumpsProof.closure_jumps_le_zv hvert hJ hJ0 hZ' hJF
        (AddSubgroup.subset_closure ⟨f, rfl⟩)
      rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
        image_finset_eq_range_jc, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨fun l => if hl : l ∈ (𝒯 ∪ 𝒯s)ᶜ then c ⟨l, hl⟩ else 0, ?_⟩
      rw [← hc, ← Finset.sum_coe_sort ((𝒯 ∪ 𝒯s)ᶜ)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [dite_eq_left l.2, Int.cast_smul_eq_zsmul, JumpsProof.zv, Subtype.coe_eta]
      rfl
    · refine ⟨0, ?_⟩
      have hf := hZ' J hkir f
      rw [hf]
      symm
      rw [Finset.sum_eq_zero fun l hl => ?_, Finset.sum_eq_zero fun j hj => ?_]
      · have hjs : j ∈ 𝒯s := by_contra fun h => hL ⟨j, h⟩
        rw [hJ0 j hjs, smul_zero]
      · simp
  · intro startV endV pe hW1 hW3 j hj
    have h := hformula m hm wd hW1 hW3 j hj
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [JumpsProof.wordMatrix_of_not_mem wd hj]
    rfl

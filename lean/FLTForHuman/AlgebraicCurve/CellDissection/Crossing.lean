/-
The crossing identity: `2 pi i` times the residues against a primitive equals the jumps against the
edge integrals — the Stokes bookkeeping that links the residue theorem to the dissection graph.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's.

The pin's `S_` file is taken whole; its `CellPeriods` namespace is continued here.  What the
pin's file re-proves because its `S_` files are self-contained is reused from the landed
modules instead of copied a third time:

* the loop `γ = c + r φ e^{iφ}`, its velocity, the arc bookkeeping (`gθ`/`gθd`,
  `gθ_eq_gθd`, `arc_twin`, `arc_lt`, `loop_mem_K`), the edge computation `edge_pair`, the
  chart weight block (`coeff_apply_self`, `coeff_mul_deriv`, `analyticAt_transition`,
  `continuousAt_coeff`, `continuousOn_gθd`) and the dissection bridges
  `CellPeriods.{arcOf, side_arcOf, edgeInt, arcInt}` are `CellDissection/Residue.lean`'s
  (`Z2`), promoted in place by dropping `private` — one copy in the tree, not two;
* `coeffIn`'s local calculus is `CellDissection/LocalCalculus.lean`'s `local_inverse`,
  `coeff_eq_near`, `coeff_simple_pole` (namespace `AlgebraicCurve.CellCoeffProof`) and the
  root-level `analyticAt_dslope`;
* the radial residue theorem is `CellDissection/Residue.lean`'s
  `Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue`, which `cell_residue_identity`
  splits into the `2 pi i · Σ res` of the poles inside one cell;
* the pin's `Cell.U`/`hU`/`hKU`/`hUt` prelude is not carried (it belongs to
  `exists_pairedCellFamily`): `hKU` is `Cell.hKt` and `hUt` is the identity, as in
  `CellDissection/Jumps.lean`.  The pin's `norm_γ_sub_c`, `r_arg_γ` and `continuous_γ` are
  the landed `RadialResidue` ones, likewise promoted.

What is ported here is the part of the pin's file that has no other home: the analyticity of a
primitive (`analyticAt_of_hasDerivAt`), the single-cell residue identity, the arc-integral
counting `integral_eq_sum_arcInt`, the interior/boundary separation
(`bdry_not_mem_interior`), the book identity `book` that telescopes the cell residues against
the jumps on the edges, the skeleton facts (`exists_mem_arc_of_ne`, `arc_subset_carrier`,
`not_mem_interior_of_mem_arc`) and the headline.

Three declaration-level deviations from the pin, none of them a change of statement:

* the pin's `CellCoeff` namespace is `AlgebraicCurve.CellCoeffProof` here (the landed module's
  name for the same pin block);
* the pin's `arcOf_side` is not declared: its single call site is the identity
  `Function.leftInverse_surjInv 𝒟.side_bij p` that proves it;
* the pin's `bdry_not_mem_interior` reads the two loop identities off the landed
  `RadialResidue.norm_γ_sub_c`/`r_arg_γ` instead of the pin's `CellPeriods` copies.

Adapted to Lean `v4.34.0`: the pin's `dif_pos` is `dite_eq_left` (deprecated in this
toolchain); `intervalIntegral.sum_integral_adjacent_intervals` is written with its namespace.
No binder in the pin's file is named `π` (it uses `π` only as the term `Real.pi`), so the work
order's `π → pi` rule finds no site; `I` is the imaginary unit throughout.

spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt.lean
-/

import FLTForHuman.AlgebraicCurve.CellDissection.Combinatorics
import FLTForHuman.AlgebraicCurve.CellDissection.LocalCalculus
import FLTForHuman.AlgebraicCurve.CellDissection.Residue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Complex Set
open scoped Manifold ContDiff Topology Real

universe u v

namespace CellPeriods

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology Interval Manifold ContDiff

/-! ### Analyticity from a primitive -/

section Analysis

/-- A function with a prescribed derivative on an open set is analytic there. -/
theorem analyticAt_of_hasDerivAt {V : Set ℂ} (hV : IsOpen V) {Ψ g : ℂ → ℂ}
    (hΨ : ∀ w ∈ V, HasDerivAt Ψ (g w) w) {w : ℂ} (hw : w ∈ V) : AnalyticAt ℂ Ψ w := by
  have hd : DifferentiableOn ℂ Ψ V := fun z hz => (hΨ z hz).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (hV.mem_nhds hw)

end Analysis

/-! ### The residue identity of one cell -/

section CellIdentity

variable {F : Type*} [Field F] [Algebra ℂ F]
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

/-- The open interior of a radial region sits in the closed one. -/
theorem Kint_subset_K (R : AlgebraicCurve.RadialRegion) : R.Kint ⊆ R.K := fun z hz =>
  show ‖z - R.q‖ ≤ R.r (arg (z - R.q)) from le_of_lt hz

include hfg hF in
/-- **The residue theorem on one cell**: the boundary integral of a primitive times the
differential is `2 pi i` times the residues of the poles of the cell's interior, read in the
cell's chart. -/
theorem cell_residue_identity (C : AlgebraicCurve.Cell F) {V : Set ℂ} (hV : IsOpen V)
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
    exact (analyticAt_of_hasDerivAt hV hΨ hzV).mul hca
  ·
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hvs, hvK⟩ := hpol' v hv
    have hvV : ζ v ∈ V := hKV (Kint_subset_K _ hvK)
    obtain ⟨G, hGa, hG⟩ :=
      AlgebraicCurve.CellCoeffProof.coeff_simple_pole hfg hF ζ hvs (C.analytic v hvs)
        (C.deriv_ne v hvs) (hθpol v hv)
    have hΨa : AnalyticAt ℂ Ψ (ζ v) := analyticAt_of_hasDerivAt hV hΨ hvV
    set r : ℂ := Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) with hr
    refine ⟨fun w => r * dslope Ψ (ζ v) w + Ψ w * G w, ?_, ?_⟩
    · exact (analyticAt_const.mul (analyticAt_dslope hΨa)).add (hΨa.mul hGa)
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

/-! ### The book identity: the cell residues telescope against the edge jumps -/

section Global

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- A full-period boundary integral is the sum of its arc integrals. -/
theorem integral_eq_sum_arcInt (𝒟 : AlgebraicCurve.CellDissection F) (H : (C : 𝒟.ιC) → ℝ → ℂ)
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
  rw [← haN0, ← haNN, ← intervalIntegral.sum_integral_adjacent_intervals]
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

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The boundary of a cell is not in its open interior: the loop stays at radius `r φ`. -/
theorem bdry_not_mem_interior (C : AlgebraicCurve.Cell F) (s : ℝ) : C.bdry s ∉ C.interior' := by
  rintro ⟨w, hw, hw'⟩
  have hwt : w ∈ C.ζ.target := C.hKt (Kint_subset_K _ hw)
  have hlt : C.R.loop s ∈ C.ζ.target := C.hKt (loop_mem_K C.R s)
  have : w = C.R.loop s := C.ζ.symm.injOn hwt hlt hw'
  rw [this] at hw
  have h1 : ‖C.R.loop s - C.R.q‖ = C.R.r s := RadialResidue.norm_γ_sub_c C.R.hpos s
  have h2 : C.R.r (arg (C.R.loop s - C.R.q)) = C.R.r s :=
    RadialResidue.r_arg_γ C.R.hper C.R.hpos s
  have h3 : ‖C.R.loop s - C.R.q‖ < C.R.r (arg (C.R.loop s - C.R.q)) := hw
  rw [h1, h2] at h3
  exact lt_irrefl _ h3

open scoped Classical in
include hfg hF in
/-- **The book identity**: the residues of all the cells, summed against a primitive, are
`2 pi i`-inverted into the jumps across the edges, paired against the edge integrals. -/
theorem book (𝒟 : AlgebraicCurve.CellDissection F) {η θ : Ω[F⁄ℂ]} (poles : Finset (Place ℂ F))
    (hpolK : ∀ (C : 𝒟.ιC), ∀ v ∈ poles, v ∈ (𝒟.cell C).carrier → v ∈ (𝒟.cell C).interior')
    (hθpol : ∀ v ∈ poles, -1 ≤ v.ordDifferential θ)
    (hθreg : ∀ Q : Place ℂ F, Q ∉ poles → 0 ≤ Q.ordDifferential θ)
    (V : 𝒟.ιC → Set ℂ) (hV : ∀ C, IsOpen (V C)) (hKV : ∀ C, (𝒟.cell C).R.K ⊆ V C)
    (hVt : ∀ C, V C ⊆ (𝒟.cell C).ζ.target)
    (Ψ : 𝒟.ιC → ℂ → ℂ) (hΨ : ∀ C, ∀ w ∈ V C, HasDerivAt (Ψ C) (coeffIn (𝒟.cell C).ζ η w) w) :
    ∃ J : 𝒟.ιE → ℂ,
      (∀ e : 𝒟.ιE, ∀ s ∈ Icc ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.φs (arcOf 𝒟 (e, true)).2.castSucc)
          ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.φs (arcOf 𝒟 (e, true)).2.succ),
        Ψ (arcOf 𝒟 (e, true)).1 ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.loop s) -
          Ψ (arcOf 𝒟 (e, false)).1
            ((𝒟.cell (arcOf 𝒟 (e, false)).1).ζ ((𝒟.cell (arcOf 𝒟 (e, true)).1).bdry s)) = J e) ∧
      2 * π * I * ∑ C : 𝒟.ιC, ∑ v ∈ poles.filter (fun v => v ∈ (𝒟.cell C).interior'),
          Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ C ((𝒟.cell C).ζ v) =
        ∑ e : 𝒟.ιE, J e * edgeInt 𝒟 θ e := by

  have hreg_bdry : ∀ (C : 𝒟.ιC) (s : ℝ), 0 ≤ ((𝒟.cell C).bdry s).ordDifferential θ := by
    intro C s
    refine hθreg _ fun hp => bdry_not_mem_interior (𝒟.cell C) s ?_
    exact hpolK C _ hp ⟨_, loop_mem_K _ s, rfl⟩

  have hedge : ∀ e : 𝒟.ιE, ∃ J : ℂ,
      (∀ s ∈ Icc ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.φs (arcOf 𝒟 (e, true)).2.castSucc)
          ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.φs (arcOf 𝒟 (e, true)).2.succ),
        Ψ (arcOf 𝒟 (e, true)).1 ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.loop s) -
          Ψ (arcOf 𝒟 (e, false)).1
            ((𝒟.cell (arcOf 𝒟 (e, false)).1).ζ ((𝒟.cell (arcOf 𝒟 (e, true)).1).bdry s)) = J) ∧
      arcInt 𝒟 (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s) (arcOf 𝒟 (e, true)) +
          arcInt 𝒟 (fun C s => Ψ C ((𝒟.cell C).R.loop s) * gθ (𝒟.cell C) θ s)
            (arcOf 𝒟 (e, false)) =
        J * edgeInt 𝒟 θ e := by
    intro e
    set C := (arcOf 𝒟 (e, true)).1 with hC
    set k := (arcOf 𝒟 (e, true)).2 with hk
    set C' := (arcOf 𝒟 (e, false)).1 with hC'
    set k' := (arcOf 𝒟 (e, false)).2 with hk'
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
      simp only [gθ, AlgebraicCurve.Cell.bdryIntegrand]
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
        (RadialResidue.continuous_γ (𝒟.cell C).R.hcont).continuousAt).continuousWithinAt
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
      ∑ q : 𝒟.ιE × Bool, X (arcOf 𝒟 q) := by
    rw [← 𝒟.side_bij.sum_comp (fun q => X (arcOf 𝒟 q))]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg X (Function.leftInverse_surjInv 𝒟.side_bij p).symm
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, ← hJsum e]

end Global

/-! ### The skeleton: arcs, carriers and interiors -/

section CellTop

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- Two distinct cells carrying a common point share an arc through it. -/
theorem exists_mem_arc_of_ne (𝒟 : AlgebraicCurve.CellDissection F) {x : Place ℂ F} {C C' : 𝒟.ιC}
    (hC : x ∈ (𝒟.cell C).carrier) (hC' : x ∈ (𝒟.cell C').carrier) (h : C ≠ C') :
    ∃ k : Fin (𝒟.cell C).R.N, x ∈ (𝒟.cell C).arc k := by
  obtain h0 | ⟨B, ⟨k, _, _, hk⟩, -⟩ := (𝒟.inter C C' x hC hC').cases_head
  · exact absurd h0 h
  · exact ⟨k, hk⟩

/-- An arc of a cell sits in the cell's carrier. -/
theorem arc_subset_carrier (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) : C.arc k ⊆ C.carrier := by
  rintro x ⟨z, ⟨s, hs, rfl⟩, rfl⟩
  exact ⟨_, loop_mem_K _ s, rfl⟩

end CellTop

section EdgePath

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- A point of an arc is not in any cell's open interior. -/
theorem not_mem_interior_of_mem_arc (𝒟 : AlgebraicCurve.CellDissection F) {C : 𝒟.ιC}
    {k : Fin (𝒟.cell C).R.N} {x : Place ℂ F} (hx : x ∈ (𝒟.cell C).arc k) (D : 𝒟.ιC) :
    x ∉ (𝒟.cell D).interior' := by
  intro hxD
  by_cases hDC : D = C
  · subst hDC
    obtain ⟨z, ⟨s, hs, rfl⟩, rfl⟩ := hx
    exact bdry_not_mem_interior _ s hxD
  · have hsub : (𝒟.cell D).interior' ⊆ (𝒟.cell D).carrier := by
      rintro y ⟨z, hz, rfl⟩; exact ⟨z, Kint_subset_K _ hz, rfl⟩
    obtain ⟨k', ⟨z, ⟨s, hs, rfl⟩, rfl⟩⟩ :=
      exists_mem_arc_of_ne 𝒟 (hsub hxD) (arc_subset_carrier _ k hx) hDC
    exact bdry_not_mem_interior _ s hxD

end EdgePath

end CellPeriods

/-! ### The crossing identity -/

open scoped Manifold ContDiff Topology Real
open AlgebraicCurve Complex Set

/-- **The crossing identity**: on a cell dissection, `2 pi i` times the residues of the poles
against a primitive equals the jumps of the primitive across the edges, paired against the
edge integrals. -/
theorem AlgebraicCurve.CellDissection.two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt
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
    (𝒟 : CellDissection F) (poles : Finset (Place ℂ F)) (c : Place ℂ F → 𝒟.ιC)
    (hc : ∀ v ∈ poles, v ∈ (𝒟.cell (c v)).interior')
    (θ : Ω[F⁄ℂ]) (hθpol : ∀ v ∈ poles, -1 ≤ v.ordDifferential θ)
    (hθreg : ∀ Q : Place ℂ F, Q ∉ poles → 0 ≤ Q.ordDifferential θ)
    (η : Ω[F⁄ℂ]) (V : 𝒟.ιC → Set ℂ) (hV : ∀ C, IsOpen (V C)) (hKV : ∀ C, (𝒟.cell C).R.K ⊆ V C)
    (hVt : ∀ C, V C ⊆ (𝒟.cell C).ζ.target)
    (Ψ : 𝒟.ιC → ℂ → ℂ) (hΨ : ∀ C, ∀ w ∈ V C, HasDerivAt (Ψ C) (coeffIn (𝒟.cell C).ζ η w) w) :
    ∃ J : 𝒟.ιE → ℂ,
      (∀ e : 𝒟.ιE, ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
          ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
        Ψ (𝒟.arcOf (e, true)).1 ((𝒟.cell (𝒟.arcOf (e, true)).1).R.loop s) -
          Ψ (𝒟.arcOf (e, false)).1
            ((𝒟.cell (𝒟.arcOf (e, false)).1).ζ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s)) = J e) ∧
      2 * π * I * ∑ v ∈ poles,
          Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) * Ψ (c v) ((𝒟.cell (c v)).ζ v) =
        ∑ e : 𝒟.ιE, J e * 𝒟.edgeInt θ e := by
  classical
  have hpolK : ∀ C : 𝒟.ιC, ∀ v ∈ poles, v ∈ (𝒟.cell C).carrier → v ∈ (𝒟.cell C).interior' := by
    intro C v hv hvC
    by_contra hni
    have hne : C ≠ c v := fun h => hni (h ▸ hc v hv)
    have hsub : (𝒟.cell (c v)).interior' ⊆ (𝒟.cell (c v)).carrier := by
      rintro y ⟨z, hz, rfl⟩; exact ⟨z, CellPeriods.Kint_subset_K _ hz, rfl⟩
    obtain ⟨k, hk⟩ := CellPeriods.exists_mem_arc_of_ne 𝒟 hvC (hsub (hc v hv)) hne
    exact CellPeriods.not_mem_interior_of_mem_arc 𝒟 hk (c v) (hc v hv)
  obtain ⟨J, hJ, hsum⟩ := CellPeriods.book hfg hF 𝒟 poles hpolK hθpol hθreg V hV hKV hVt Ψ hΨ
  refine ⟨J, hJ, ?_⟩
  rw [← hsum]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hiff : ∀ D : 𝒟.ιC, v ∈ (𝒟.cell D).interior' ↔ D = c v := by
    intro D
    refine ⟨fun hD => ?_, fun h => h ▸ hc v hv⟩
    by_contra hne
    have hsub : ∀ E : 𝒟.ιC, (𝒟.cell E).interior' ⊆ (𝒟.cell E).carrier := by
      rintro E y ⟨z, hz, rfl⟩; exact ⟨z, CellPeriods.Kint_subset_K _ hz, rfl⟩
    obtain ⟨k, hk⟩ := CellPeriods.exists_mem_arc_of_ne 𝒟 (hsub D hD) (hsub (c v) (hc v hv)) hne
    exact CellPeriods.not_mem_interior_of_mem_arc 𝒟 hk (c v) (hc v hv)
  simp_rw [hiff]
  simp [Finset.sum_ite_eq']

/-
# Analytic divisor sheaves `O_X(D)` on a compact Riemann surface

This module builds the analytic sheaf `O_X(D)` for an arbitrary compact T2 complex manifold
`X : Type`, without assuming `IsFunctionField` and without `Place ℂ F`.  It is the analytic
counterpart of the algebraic `divisorSheaf` in `SixTerm.lean`.

## Conventions

* A divisor is a finitely-supported integer function `AnalyticDivisor X := X →₀ ℤ`.
* For an open `U`, a section of `O_X(D)` is a holomorphic function on the punctured open
  `U \ supp D` (as a `Holo` on the subtype open set `punctured D U`), together with a local
  meromorphic condition at every point `P ∈ U`.  In the canonical chart
  `ψ_P = extChartAt 𝓘(ℂ) P`, the chart expression
  `z ↦ (z - ψ_P(P)) ^ D(P) * f(ψ_P⁻¹ z)` must extend analytically across `ψ_P(P)`.
  For `P ∉ supp D` this is automatic (holomorphicity at `P`), so imposing the condition for
  every `P ∈ U` is equivalent to imposing it only on `U ∩ supp D`, and it makes the
  inclusion/principal-part API uniform.
* The sign convention is `ord_P(f) ≥ -D(P)`: positive `D(P)` permits a pole of order at most
  `D(P)`, negative `D(P)` forces a zero of order at least `-D(P)`.

The module implements the divisor arithmetic, the sheaf `O_X(D)` with its additive group and
restriction/gluing axioms, `O_X(0)`, the generic single-point skyscraper sheaf, the inclusion
`O_X(D) → O_X(D + P)` and principal-part map `O_X(D + P) → ℂ_P`, and the resulting one-point
short exact sequence on an isolating cover.  The multi-point product sheaf and sequence are
built on top of the same pointwise constructions.
-/
module

public import FLTForHuman.RiemannSurface.Sheaves
public import FLTForHuman.RiemannSurface.ChartDiskCover
public import FLTForHuman.RiemannSurface.SixTerm
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter

namespace RiemannSurface.AnalyticOD

open RiemannSurface.Sheaf

/-! ## Point-supported divisors -/

/-- An analytic divisor: a finitely-supported integer function on `X`. -/
abbrev AnalyticDivisor (X : Type) : Type := X →₀ ℤ

/-- The point divisor with coefficient `1` at `P`. -/
noncomputable def pointDivisor {X : Type} (P : X) : AnalyticDivisor X := Finsupp.single P 1

@[simp] lemma pointDivisor_self {X : Type} (P : X) : pointDivisor P P = 1 := by
  simp [pointDivisor]

@[simp] lemma pointDivisor_apply_self {X : Type} (P : X) : pointDivisor P P = 1 :=
  pointDivisor_self P

lemma pointDivisor_apply_of_ne {X : Type} {P Q : X} (h : Q ≠ P) :
    pointDivisor P Q = 0 := by
  simp [pointDivisor, Finsupp.single_eq_of_ne h]

@[simp] lemma support_pointDivisor {X : Type} (P : X) :
    (pointDivisor P).support = {P} := by
  classical
  ext Q
  rw [Finsupp.mem_support_iff]
  by_cases hQ : Q = P
  · subst Q
    simp [pointDivisor]
  · simp [pointDivisor, Finsupp.single_eq_of_ne hQ, hQ]

lemma mem_support_pointDivisor {X : Type} {P Q : X} :
    Q ∈ (pointDivisor P).support ↔ Q = P := by
  simp

/-- Sum of point divisors over a finite set. -/
noncomputable def sumPointDivisor {X : Type} (S : Finset X) : AnalyticDivisor X :=
  ∑ P ∈ S, pointDivisor P

lemma sumPointDivisor_apply {X : Type} [DecidableEq X] (S : Finset X) (Q : X) :
    sumPointDivisor S Q = if Q ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sumPointDivisor]
  | insert a s ha ih =>
      rw [sumPointDivisor, Finset.sum_insert ha, Finsupp.add_apply]
      have hsum : (∑ x ∈ s, pointDivisor x) Q = sumPointDivisor s Q := rfl
      rw [hsum, ih]
      by_cases hQa : Q = a
      · subst Q
        simp [pointDivisor, ha]
      · have hQa' : Q ≠ a := hQa
        by_cases hQs : Q ∈ s
        · have hmi : Q ∈ insert a s := Finset.mem_insert_of_mem hQs
          simp [pointDivisor, Finsupp.single_eq_of_ne hQa', hQs, hmi]
        · have hmi : Q ∉ insert a s := by simp [hQa, hQs]
          simp [pointDivisor, Finsupp.single_eq_of_ne hQa', hQs, hmi]

lemma support_sumPointDivisor {X : Type} (S : Finset X) :
    (sumPointDivisor S).support = S := by
  classical
  ext Q
  rw [Finsupp.mem_support_iff, sumPointDivisor_apply]
  by_cases hQ : Q ∈ S <;> simp [hQ]

lemma sumPointDivisor_support_subset {X : Type} (S : Finset X) :
    (sumPointDivisor S).support ⊆ S := by
  rw [support_sumPointDivisor]

/-- The support of an analytic divisor is finite, and in a T2 space it is closed. -/
lemma support_finite {X : Type} (D : AnalyticDivisor X) :
    (D.support : Set X).Finite :=
  Finset.finite_toSet D.support

lemma support_isClosed {X : Type} [TopologicalSpace X] [T2Space X] (D : AnalyticDivisor X) :
    IsClosed (D.support : Set X) :=
  (support_finite D).isClosed

/-! ## The punctured open set and analytic chart readings -/

section ChartReading

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- The open set `U \ supp D`, as an open subset of `X`. -/
def punctured (D : AnalyticDivisor X) (U : Opens X) : Opens X where
  carrier := (U : Set X) \ (D.support : Set X)
  is_open' := U.isOpen.sdiff (support_isClosed D)

@[simp] lemma mem_punctured {D : AnalyticDivisor X} {U : Opens X} {x : X} :
    x ∈ (punctured D U : Set X) ↔ x ∈ U ∧ x ∉ D.support := Iff.rfl

lemma punctured_mono {D : AnalyticDivisor X} {U V : Opens X} (h : V ≤ U) :
    punctured D V ≤ punctured D U := fun _ hx => ⟨h hx.1, hx.2⟩

/-- The chart reading of a holomorphic function on an open set, extended by zero off the open
set.  It is a total function of the chart coordinate, suitable for `AnalyticAt`. -/
noncomputable def holoRead (V : Opens X) (P : X) (f : Holo (X := X) V) : ℂ → ℂ :=
  fun z => extendByZero V f.1 ((extChartAt 𝓘(ℂ) P).symm z)

/-- Chart criterion for `MDifferentiableAt`: if the chart reading is analytic at the centre
of the chart, the function is complex differentiable on the manifold. -/
lemma mdifferentiableAt_of_analyticAt_chart {f : X → ℂ} {x : X}
    (han : AnalyticAt ℂ (fun z => f ((extChartAt 𝓘(ℂ) x).symm z))
      (extChartAt 𝓘(ℂ) x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff]
  constructor
  · have hc : ContinuousAt
        ((fun z => f ((extChartAt 𝓘(ℂ) x).symm z)) ∘ extChartAt 𝓘(ℂ) x) x :=
      han.continuousAt.comp (continuousAt_extChartAt x)
    refine hc.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ) x).left_inv hy]
  · have hw : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f =
        fun z => f ((extChartAt 𝓘(ℂ) x).symm z) := by
      ext z
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq]
    rw [hw]
    exact han.differentiableAt.differentiableWithinAt

/-- The chart reading of a holomorphic function at `P` is analytic at the chart coordinate of
`P`, whenever `P` lies in the open domain. -/
lemma analyticAt_holoRead {V : Opens X} (P : X) (f : Holo (X := X) V) (hP : P ∈ V) :
    AnalyticAt ℂ (holoRead V P f) (extChartAt 𝓘(ℂ) P P) := by
  classical
  let gt : X → ℂ := extendByZero V f.1
  have hgt : ∀ q ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) gt q :=
    fun q hq => mdifferentiableAt_extendByZero (X := X) V f.2 hq
  have hpre_nhds : {z : ℂ | (extChartAt 𝓘(ℂ) P).symm z ∈ V} ∈
      𝓝 (extChartAt 𝓘(ℂ) P P) := by
    apply (continuousAt_extChartAt_symm P).preimage_mem_nhds
    simpa [extChartAt_to_inv] using (V.isOpen.mem_nhds hP)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let O : Set ℂ := (extChartAt 𝓘(ℂ) P).target ∩
    Metric.ball (extChartAt 𝓘(ℂ) P P) ε
  have hOopen : IsOpen O := (isOpen_extChartAt_target (I := 𝓘(ℂ)) P).inter Metric.isOpen_ball
  have hmemO : extChartAt 𝓘(ℂ) P P ∈ O :=
    ⟨mem_extChartAt_target P, Metric.mem_ball_self hε⟩
  have hdiff : DifferentiableOn ℂ (gt ∘ (extChartAt 𝓘(ℂ) P).symm) O := by
    intro z hz
    obtain ⟨hzt, hzb⟩ := hz
    have hqV : (extChartAt 𝓘(ℂ) P).symm z ∈ V := by
      have := hball hzb
      simpa [Metric.mem_ball, dist_eq_norm] using this
    have hqsrc : (extChartAt 𝓘(ℂ) P).symm z ∈ (chartAt ℂ P).source := by
      rw [← extChartAt_source (I := 𝓘(ℂ))]
      exact (extChartAt 𝓘(ℂ) P).map_target hzt
    have hm := hgt _ hqV
    have hsource := (mdifferentiableAt_iff_source_of_mem_source
      (I := 𝓘(ℂ)) (f := gt) (x := P) hqsrc).mp hm
    have hzt' : z ∈ (chartAt ℂ P).target := by
      simpa [extChartAt_target] using hzt
    have hzq : (chartAt ℂ P) ((chartAt ℂ P).symm z) = z :=
      (chartAt ℂ P).right_inv hzt'
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (gt ∘ (extChartAt 𝓘(ℂ) P).symm) z := by
      simpa [hzq, mdifferentiableWithinAt_univ] using hsource
    exact hmd.differentiableAt.differentiableWithinAt
  have han := (hdiff.analyticOnNhd hOopen) (extChartAt 𝓘(ℂ) P P) hmemO
  have heq : holoRead V P f =
      fun x => extendByZero V f.1 ((chartAt ℂ P).symm x) := by
    funext x
    simp [holoRead]
  rw [heq]
  simpa [gt, Function.comp_def] using han

lemma extendByZero_apply_of_mem {V : Opens X} {f : V → ℂ} {x : X} (hx : x ∈ V) :
    extendByZero V f x = f ⟨x, hx⟩ := by
  unfold extendByZero
  exact dite_eq_left hx

lemma extendByZero_apply_of_not_mem {V : Opens X} {f : V → ℂ} {x : X} (hx : x ∉ V) :
    extendByZero V f x = 0 := by
  unfold extendByZero
  exact dite_eq_right hx

lemma holoRead_self {V : Opens X} (P : X) (f : Holo (X := X) V) (hP : P ∈ V) :
    holoRead V P f (extChartAt 𝓘(ℂ) P P) = f.1 ⟨P, hP⟩ := by
  have hψ : (extChartAt 𝓘(ℂ) P).symm (extChartAt 𝓘(ℂ) P P) = P :=
    extChartAt_to_inv (I := 𝓘(ℂ)) P
  unfold holoRead
  rw [hψ, extendByZero_apply_of_mem hP]

@[simp] lemma holoRead_zero (V : Opens X) (P : X) :
    holoRead V P (0 : Holo (X := X) V) = 0 := by
  funext z
  unfold holoRead
  by_cases hz : (extChartAt 𝓘(ℂ) P).symm z ∈ V
  · rw [extendByZero_apply_of_mem hz]
    rfl
  · rw [extendByZero_apply_of_not_mem hz]
    simp

lemma holoRead_add (V : Opens X) (P : X) (f g : Holo (X := X) V) :
    holoRead V P (f + g) = holoRead V P f + holoRead V P g := by
  funext z
  unfold holoRead
  simp only [Pi.add_apply]
  by_cases hz : (extChartAt 𝓘(ℂ) P).symm z ∈ V
  · rw [extendByZero_apply_of_mem hz, extendByZero_apply_of_mem hz,
      extendByZero_apply_of_mem hz]
    rfl
  · rw [extendByZero_apply_of_not_mem hz, extendByZero_apply_of_not_mem hz,
      extendByZero_apply_of_not_mem hz]
    simp

lemma holoRead_neg (V : Opens X) (P : X) (f : Holo (X := X) V) :
    holoRead V P (-f) = -holoRead V P f := by
  funext z
  unfold holoRead
  simp only [Pi.neg_apply]
  by_cases hz : (extChartAt 𝓘(ℂ) P).symm z ∈ V
  · rw [extendByZero_apply_of_mem hz, extendByZero_apply_of_mem hz]
    rfl
  · rw [extendByZero_apply_of_not_mem hz, extendByZero_apply_of_not_mem hz]
    simp

/-- The chart expression defining the local divisor condition at `P`. -/
noncomputable def chartExpr (D : AnalyticDivisor X) (U : Opens X)
    (f : Holo (X := X) (punctured D U)) (P : X) : ℂ → ℂ :=
  fun z => (z - extChartAt 𝓘(ℂ) P P) ^ (D P) * holoRead (punctured D U) P f z

/-- The local condition at `P`: the chart expression `(z - c)^D(P) f(ψ^{-1} z)` extends
analytically across the chart coordinate `c` of `P`. -/
noncomputable def localExtendsAt (D : AnalyticDivisor X) (U : Opens X)
    (f : Holo (X := X) (punctured D U)) (P : X) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g (extChartAt 𝓘(ℂ) P P) ∧
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P), g z = chartExpr D U f P z

/-- The order of a total function `f : X → ℂ` at `P`, computed in the canonical extended
chart `extChartAt 𝓘(ℂ) P`.  It is the meromorphic order of the chart reading
`z ↦ f (ψ_P⁻¹ z)` at `ψ_P P`: negative for poles, positive for zeros, and `⊤` for a
function that vanishes on a punctured neighborhood of `P`.

We use `WithTop ℤ` rather than plain `ℤ` so that the value `⊤` for a locally vanishing
function is represented faithfully and the uniform divisor bound below remains correct on
disconnected opens (a nonzero section can vanish on one component).  The integer part is
also available as `analyticOrdInt`. -/
noncomputable def analyticOrd (f : X → ℂ) (P : X) : WithTop ℤ :=
  meromorphicOrderAt (fun z => f ((extChartAt 𝓘(ℂ) P).symm z))
    (extChartAt 𝓘(ℂ) P P)

/-- The finite integer part of `analyticOrd`, using Mathlib's `untop₀` convention
(`⊤` maps to `0`).  For nonzero sections this is the usual order. -/
noncomputable def analyticOrdInt (f : X → ℂ) (P : X) : ℤ :=
  (analyticOrd f P).untop₀

@[simp] lemma analyticOrd_zero (P : X) :
    analyticOrd (fun _ : X => (0 : ℂ)) P = ⊤ := by
  unfold analyticOrd
  rw [meromorphicOrderAt_eq_top_iff]
  filter_upwards with z
  rfl

end ChartReading

/-! ## The sections of `O_X(D)` and the sheaf structure -/

section Sections

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]
variable {D : AnalyticDivisor X} {U : Opens X}

/-- A chart disk / punctured open set eventually stays inside the punctured domain near the
chart centre of a point of the open set. -/
lemma eventually_symm_mem_punctured {D : AnalyticDivisor X} {U : Opens X} {P : X}
    (hP : P ∈ U) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
      (extChartAt 𝓘(ℂ) P).symm z ∈ (punctured D U : Set X) := by
  classical
  let ψ := extChartAt 𝓘(ℂ) P
  let c := ψ P
  have htarget : ∀ᶠ z in 𝓝 c, z ∈ ψ.target :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds
      (by simp [ψ, c])
  have hU : ∀ᶠ z in 𝓝 c, ψ.symm z ∈ U := by
    have hmem : (U : Set X) ∈ 𝓝 (ψ.symm c) := by
      have hc : ψ.symm c = P := by
        simp [ψ, c]
      rw [hc]
      exact U.isOpen.mem_nhds hP
    exact (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) P).preimage_mem_nhds hmem
  let bad : Set ℂ := (ψ '' (D.support : Set X)) \ {c}
  have hbadfin : bad.Finite := ((support_finite D).image ψ).sdiff
  have hbadclosed : IsClosed bad := hbadfin.isClosed
  have hnotbad : ∀ᶠ z in 𝓝 c, z ∉ bad :=
    hbadclosed.isOpen_compl.mem_nhds (by simp [bad])
  have hne : ∀ᶠ z in 𝓝[≠] c, z ≠ c := by
    filter_upwards [self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz
    simpa using hz
  filter_upwards [htarget.filter_mono nhdsWithin_le_nhds,
    hU.filter_mono nhdsWithin_le_nhds, hnotbad.filter_mono nhdsWithin_le_nhds, hne]
    with z hzt hzU hzbad hzne
  refine ⟨hzU, ?_⟩
  intro hsupp
  apply hzbad
  have himg : z ∈ ψ '' (D.support : Set X) :=
    ⟨ψ.symm z, hsupp, ψ.right_inv hzt⟩
  exact ⟨himg, by simpa using hzne⟩

lemma analyticAt_sub_const (c : ℂ) : AnalyticAt ℂ (fun z : ℂ => z - c) c := by
  have hconst : AnalyticAt ℂ (fun _ : ℂ => c) c := analyticAt_const
  have hsub := analyticAt_id.sub hconst
  convert hsub using 1
  ext z
  rfl

lemma analyticAt_sub_const' (z c : ℂ) : AnalyticAt ℂ (fun w : ℂ => w - c) z := by
  have hconst : AnalyticAt ℂ (fun _ : ℂ => c) z := analyticAt_const
  have hsub := analyticAt_id.sub hconst
  convert hsub using 1
  ext w
  rfl

/-- The total function attached to a holomorphic function on `U \ supp D`: its value on the
punctured open set and `0` at the removed support points. -/
noncomputable def sectionTotalOf (D : AnalyticDivisor X) (U : Opens X)
    (f : Holo (X := X) (punctured D U)) : X → ℂ :=
  extendByZero (punctured D U) f.1

/-- The uniform divisor-bound predicate behind `O_X(D)`:
`f = 0`, or `-D P ≤ analyticOrd f P` at every `P ∈ U`.

Here `analyticOrd f P : WithTop ℤ` is the meromorphic order of the chart reading of `f` in
the canonical chart at `P`; the `⊤` value records functions vanishing on a punctured
neighborhood. -/
def analyticDivisorBound (D : AnalyticDivisor X) (U : Opens X) (f : X → ℂ) : Prop :=
  f = 0 ∨ ∀ P : X, P ∈ U → ((-(D P) : ℤ) : WithTop ℤ) ≤ analyticOrd f P

lemma analyticOrd_sectionTotalOf (D : AnalyticDivisor X) (U : Opens X)
    (f : Holo (X := X) (punctured D U)) (P : X) :
    analyticOrd (sectionTotalOf D U f) P =
      meromorphicOrderAt (holoRead (punctured D U) P f) (extChartAt 𝓘(ℂ) P P) := rfl

/-- A local analytic extension makes the chart reading meromorphic at the centre. -/
lemma localExtendsAt.meromorphic {D : AnalyticDivisor X} {U : Opens X}
    {f : Holo (X := X) (punctured D U)} {P : X}
    (h : localExtendsAt D U f P) :
    MeromorphicAt (holoRead (punctured D U) P f) (extChartAt 𝓘(ℂ) P P) := by
  classical
  obtain ⟨g, hgAn, hgEq⟩ := h
  let c := extChartAt 𝓘(ℂ) P P
  let d : ℤ := D P
  let H : ℂ → ℂ := holoRead (punctured D U) P f
  have hpow : MeromorphicAt (fun z : ℂ => (z - c) ^ (-d)) c :=
    (analyticAt_sub_const c).meromorphicAt.zpow (-d)
  have hφ : MeromorphicAt (fun z : ℂ => (z - c) ^ (-d) * g z) c :=
    hpow.mul hgAn.meromorphicAt
  have heq : H =ᶠ[𝓝[≠] c] fun z : ℂ => (z - c) ^ (-d) * g z := by
    filter_upwards [hgEq, self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)]
      with z hz hzne
    have hzc : z ≠ c := by simpa using hzne
    have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
    simp only [chartExpr] at hz
    calc H z = ((z - c) ^ (-d) * (z - c) ^ d) * H z := by
          rw [← zpow_add₀ hzcd, neg_add_cancel, zpow_zero, one_mul]
      _ = (z - c) ^ (-d) * ((z - c) ^ d * H z) := by ring
      _ = (z - c) ^ (-d) * g z := by rw [← hz]
  exact (MeromorphicAt.meromorphicAt_congr heq).2 hφ

/-- A local analytic extension at `P` implies the uniform order lower bound
`-D P ≤ analyticOrd`. -/
lemma localExtendsAt.analyticOrd_ge {D : AnalyticDivisor X} {U : Opens X}
    {f : Holo (X := X) (punctured D U)} {P : X}
    (h : localExtendsAt D U f P) :
    ((-(D P) : ℤ) : WithTop ℤ) ≤ analyticOrd (sectionTotalOf D U f) P := by
  classical
  let c := extChartAt 𝓘(ℂ) P P
  let d : ℤ := D P
  let H : ℂ → ℂ := holoRead (punctured D U) P f
  have hM : MeromorphicAt H c := localExtendsAt.meromorphic h
  obtain ⟨g, hgAn, hgEq⟩ := h
  rw [analyticOrd_sectionTotalOf]
  have hpow : MeromorphicAt (fun z : ℂ => (z - c) ^ d) c :=
    (analyticAt_sub_const c).meromorphicAt.zpow d
  have hord_mul : meromorphicOrderAt (fun z : ℂ => (z - c) ^ d * H z) c =
      (d : WithTop ℤ) + meromorphicOrderAt H c := by
    have hm := meromorphicOrderAt_mul hpow hM
    have hfun : ((fun z : ℂ => (z - c) ^ d) * H) =
        fun z : ℂ => (z - c) ^ d * H z := rfl
    have hzpow : meromorphicOrderAt (fun z : ℂ => (z - c) ^ d) c = (d : WithTop ℤ) := by
      exact meromorphicOrderAt_zpow_id_sub_const (x := c) (n := d)
    rw [hfun, hzpow] at hm
    exact hm
  have hord_g : meromorphicOrderAt g c =
      (d : WithTop ℤ) + meromorphicOrderAt H c := by
    have heq : g =ᶠ[𝓝[≠] c] fun z : ℂ => (z - c) ^ d * H z := by
      filter_upwards [hgEq] with z hz
      simpa [chartExpr, H, c, d] using hz
    rw [meromorphicOrderAt_congr heq, hord_mul]
  have hnonneg : (0 : WithTop ℤ) ≤ (d : WithTop ℤ) + meromorphicOrderAt H c := by
    have h := hgAn.meromorphicOrderAt_nonneg
    rwa [hord_g] at h
  cases hx : meromorphicOrderAt H c with
  | top => simp
  | coe n =>
      have hle : (0 : ℤ) ≤ d + n := by
        have h0 : (0 : WithTop ℤ) ≤ ((d + n : ℤ) : WithTop ℤ) := by
          simpa [hx] using hnonneg
        exact WithTop.coe_le_coe.mp h0
      have hbound' : -(D P) ≤ n := by dsimp [d] at hle; omega
      have hgoal : ((-(D P) : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr hbound'
      simpa [hx] using hgoal

/-- A section of `O_X(D)` over `U`: a holomorphic function on `U \ supp D` with meromorphic
chart readings at every `P ∈ U`, satisfying the uniform divisor bound
`f = 0 ∨ ∀ P ∈ U, -D P ≤ analyticOrd f P`. -/
structure ODSection (D : AnalyticDivisor X) (U : Opens X) where
  /-- The underlying holomorphic function on the punctured open set. -/
  toHolo : Holo (X := X) (punctured D U)
  /-- The punctured chart reading is meromorphic at every point of `U`. -/
  meromorphic : ∀ P : X, P ∈ U →
    MeromorphicAt (holoRead (punctured D U) P toHolo) (extChartAt 𝓘(ℂ) P P)
  /-- The uniform analytic-divisor bound `f = 0 ∨ ∀ P ∈ U, -D P ≤ analyticOrd f P`. -/
  bound : analyticDivisorBound D U (sectionTotalOf D U toHolo)

namespace ODSection

/-- The section as a total function on `X`, extended by zero off `U \ supp D`. -/
noncomputable def total (s : ODSection D U) : X → ℂ :=
  extendByZero (punctured D U) s.toHolo.1

/-- Build a section of `O_X(D)` from a local analytic extension at every point; the fields
`meromorphic` and `bound` follow from the local extension. -/
noncomputable def ofExtend (f : Holo (X := X) (punctured D U))
    (h : ∀ P : X, P ∈ U → localExtendsAt D U f P) : ODSection D U where
  toHolo := f
  meromorphic := fun P hP => (h P hP).meromorphic
  bound := by
    by_cases hzero : f = 0
    · left
      funext x
      by_cases hx : x ∈ (punctured D U : Set X)
      · unfold sectionTotalOf
        rw [extendByZero_apply_of_mem hx]
        have hx0 : f.1 ⟨x, hx⟩ = 0 := by
          have := congrArg (fun g : Holo (X := X) (punctured D U) => g.1 ⟨x, hx⟩) hzero
          simpa using this
        exact hx0
      · unfold sectionTotalOf
        rw [extendByZero_apply_of_not_mem hx]
        simp
    · right
      intro P hP
      exact (h P hP).analyticOrd_ge

@[simp] lemma toHolo_ofExtend (f : Holo (X := X) (punctured D U))
    (h : ∀ P : X, P ∈ U → localExtendsAt D U f P) :
    (ofExtend f h).toHolo = f := rfl

@[ext] lemma ext {s t : ODSection D U} (h : s.toHolo = t.toHolo) : s = t := by
  cases s
  cases t
  simp only at h
  subst h
  rfl

@[simp] lemma total_apply_of_mem (s : ODSection D U) {x : X}
    (hx : x ∈ (punctured D U : Set X)) : s.total x = s.toHolo.1 ⟨x, hx⟩ := by
  unfold total
  rw [extendByZero_apply_of_mem hx]

@[simp] lemma total_apply_of_not_mem (s : ODSection D U) {x : X}
    (hx : x ∉ (punctured D U : Set X)) : s.total x = 0 := by
  unfold total
  rw [extendByZero_apply_of_not_mem hx]

/-- The local analytic extension condition follows from the meromorphic chart readings
and the uniform divisor bound. -/
theorem extend (s : ODSection D U) : ∀ P : X, P ∈ U → localExtendsAt D U s.toHolo P := by
  classical
  intro P hP
  let c := extChartAt 𝓘(ℂ) P P
  let H : ℂ → ℂ := holoRead (punctured D U) P s.toHolo
  by_cases hzero : sectionTotalOf D U s.toHolo = 0
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards with z
    have hread : holoRead (punctured D U) P s.toHolo z = 0 := by
      unfold holoRead
      have hval : sectionTotalOf D U s.toHolo ((extChartAt 𝓘(ℂ) P).symm z) = 0 := by
        rw [hzero]
        rfl
      simpa [sectionTotalOf] using hval
    simp only [chartExpr]
    rw [hread]
    ring
  · have hbound : ∀ Q : X, Q ∈ U →
        ((-(D Q) : ℤ) : WithTop ℤ) ≤ analyticOrd (sectionTotalOf D U s.toHolo) Q :=
      (s.bound).resolve_left hzero
    have hord : ((-(D P) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt H c := by
      simpa [H, c, analyticOrd_sectionTotalOf] using hbound P hP
    have hM : MeromorphicAt H c := s.meromorphic P hP
    cases hcase : meromorphicOrderAt H c with
    | top =>
        refine ⟨fun _ => 0, analyticAt_const, ?_⟩
        have hzeroNE : H =ᶠ[𝓝[≠] c] 0 := by
          rw [meromorphicOrderAt_eq_top_iff] at hcase
          exact hcase
        filter_upwards [hzeroNE] with z hz
        have hz0 : holoRead (punctured D U) P s.toHolo z = 0 := by
          simpa [H] using hz
        simp only [chartExpr]
        rw [hz0]
        ring
    | coe n =>
        have hDn : 0 ≤ D P + n := by
          have hle : ((-(D P) : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) := by
            simpa [hcase] using hord
          have hle' : -(D P) ≤ n := WithTop.coe_le_coe.mp hle
          omega
        obtain ⟨g0, hg0An, hg0Ne, hg0Eq⟩ := (meromorphicOrderAt_eq_int_iff hM).1 hcase
        let m : ℕ := (D P + n).toNat
        have hm : (m : ℤ) = D P + n := Int.toNat_of_nonneg hDn
        let g : ℂ → ℂ := fun z => (z - c) ^ m * g0 z
        have hgAn : AnalyticAt ℂ g c :=
          ((analyticAt_sub_const c).pow m).mul hg0An
        refine ⟨g, hgAn, ?_⟩
        filter_upwards [hg0Eq, self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)]
          with z hz hzne
        have hzc : z ≠ c := by simpa using hzne
        have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
        have hz' : holoRead (punctured D U) P s.toHolo z = (z - c) ^ n * g0 z := by
          have hzH : H z = (z - c) ^ n * g0 z := by
            simpa [smul_eq_mul] using hz
          simpa [H] using hzH
        change (z - c) ^ m * g0 z =
          (z - c) ^ (D P) * holoRead (punctured D U) P s.toHolo z
        rw [hz']
        have hpow : (z - c) ^ m = (z - c) ^ ((D P + n : ℤ)) := by
          rw [← hm]
          exact (zpow_natCast (z - c) m).symm
        rw [hpow, zpow_add₀ hzcd]
        ring

/-- The zero section. -/
noncomputable def zero : ODSection D U :=
  ODSection.ofExtend 0 (fun P _ => by
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards with z
    simp [chartExpr])

/-- Sum of two sections. -/
noncomputable def add (s t : ODSection D U) : ODSection D U :=
  ODSection.ofExtend (s.toHolo + t.toHolo) (fun P hP => by
    obtain ⟨gs, hgsAn, hgsEq⟩ := s.extend P hP
    obtain ⟨gt, hgtAn, hgtEq⟩ := t.extend P hP
    refine ⟨gs + gt, hgsAn.add hgtAn, ?_⟩
    filter_upwards [hgsEq, hgtEq] with z hzS hzT
    rw [Pi.add_apply, hzS, hzT]
    simp only [chartExpr]
    have hread : holoRead (punctured D U) P (s.toHolo + t.toHolo) z =
        holoRead (punctured D U) P s.toHolo z +
          holoRead (punctured D U) P t.toHolo z := by
      simpa using congrFun (holoRead_add (punctured D U) P s.toHolo t.toHolo) z
    rw [hread]
    ring)

/-- Negation of a section. -/
noncomputable def neg (s : ODSection D U) : ODSection D U :=
  ODSection.ofExtend (-s.toHolo) (fun P hP => by
    obtain ⟨g, hgAn, hgEq⟩ := s.extend P hP
    refine ⟨-g, hgAn.neg, ?_⟩
    filter_upwards [hgEq] with z hz
    rw [Pi.neg_apply, hz]
    simp only [chartExpr]
    have hread : holoRead (punctured D U) P (-s.toHolo) z =
        -holoRead (punctured D U) P s.toHolo z := by
      simpa using congrFun (holoRead_neg (punctured D U) P s.toHolo) z
    rw [hread]
    ring)

/-- Restriction of a section to a smaller open set. -/
noncomputable def restrict {V : Opens X} (h : V ≤ U) (s : ODSection D U) :
    ODSection D V :=
  ODSection.ofExtend (holoRes (X := X) (punctured_mono (D := D) h) s.toHolo)
    (fun P hP => by
    obtain ⟨g, hgAn, hgEq⟩ := s.extend P (h hP)
    refine ⟨g, hgAn, ?_⟩
    have hev : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
        (extChartAt 𝓘(ℂ) P).symm z ∈ (punctured D V : Set X) :=
      eventually_symm_mem_punctured (D := D) (U := V) hP
    filter_upwards [hgEq, hev] with z hz hzV
    rw [hz]
    simp only [chartExpr]
    congr 1
    have hxU : (extChartAt 𝓘(ℂ) P).symm z ∈ (punctured D U : Set X) :=
      punctured_mono (D := D) h hzV
    have hread : holoRead (punctured D V) P
          (holoRes (X := X) (punctured_mono (D := D) h) s.toHolo) z =
        holoRead (punctured D U) P s.toHolo z := by
      unfold holoRead
      rw [extendByZero_apply_of_mem hzV, extendByZero_apply_of_mem hxU]
      rfl
    exact hread.symm)

end ODSection

noncomputable instance : Zero (ODSection D U) := ⟨ODSection.zero⟩
noncomputable instance : Add (ODSection D U) := ⟨ODSection.add⟩
noncomputable instance : Neg (ODSection D U) := ⟨ODSection.neg⟩
noncomputable instance : Sub (ODSection D U) := ⟨fun a b => a + -b⟩
noncomputable instance : SMul ℕ (ODSection D U) := ⟨nsmulRec⟩
noncomputable instance : SMul ℤ (ODSection D U) := ⟨zsmulRec⟩

@[simp] lemma ODSection.toHolo_zero : (0 : ODSection D U).toHolo = 0 := rfl
@[simp] lemma ODSection.toHolo_add (s t : ODSection D U) :
    (s + t).toHolo = s.toHolo + t.toHolo := rfl
@[simp] lemma ODSection.toHolo_neg (s : ODSection D U) :
    (-s).toHolo = -s.toHolo := rfl
@[simp] lemma ODSection.toHolo_sub (s t : ODSection D U) :
    (s - t).toHolo = s.toHolo - t.toHolo := rfl

noncomputable instance : AddCommGroup (ODSection D U) where
  add_assoc a b c := by
    apply ODSection.ext
    simp [add_assoc]
  zero_add a := by
    apply ODSection.ext
    simp
  add_zero a := by
    apply ODSection.ext
    simp
  add_comm a b := by
    apply ODSection.ext
    simp [add_comm]
  neg_add_cancel a := by
    apply ODSection.ext
    simp
  sub_eq_add_neg a b := by
    apply ODSection.ext
    exact sub_eq_add_neg _ _

namespace ODSection

lemma total_zero : (0 : ODSection D U).total = 0 := by
  funext x
  by_cases hx : x ∈ (punctured D U : Set X)
  · rw [ODSection.total_apply_of_mem (0 : ODSection D U) hx]
    simp
  · rw [ODSection.total_apply_of_not_mem (0 : ODSection D U) hx]
    simp

lemma total_add (s t : ODSection D U) (x : X) :
    (s + t).total x = s.total x + t.total x := by
  by_cases hx : x ∈ (punctured D U : Set X)
  · rw [ODSection.total_apply_of_mem (s + t) hx, ODSection.total_apply_of_mem s hx,
      ODSection.total_apply_of_mem t hx]
    rfl
  · rw [ODSection.total_apply_of_not_mem (s + t) hx,
      ODSection.total_apply_of_not_mem s hx, ODSection.total_apply_of_not_mem t hx]
    simp

lemma total_restrict_apply_of_mem {V : Opens X} (h : V ≤ U) (s : ODSection D U) {x : X}
    (hx : x ∈ (punctured D V : Set X)) :
    (s.restrict h).total x = s.total x := by
  rw [total_apply_of_mem (s.restrict h) hx,
    total_apply_of_mem s (punctured_mono (D := D) h hx)]
  simp [restrict, holoRes]

lemma total_restrict_of_mem_punctured_add {V : Opens X} (h : V ≤ U)
    (s : ODSection D U) {P : X} {x : X}
    (hx : x ∈ (punctured (D + pointDivisor P) V : Set X)) :
    (s.restrict h).total x = s.total x := by
  by_cases hxDV : x ∈ (punctured D V : Set X)
  · exact total_restrict_apply_of_mem h s hxDV
  · have hxSuppD : x ∈ (D.support : Set X) := by
      by_contra hxNotD
      exact hxDV ⟨hx.1, hxNotD⟩
    have hxNotPunctU : x ∉ (punctured D U : Set X) := fun hxU => hxU.2 hxSuppD
    rw [total_apply_of_not_mem (s.restrict h) hxDV, total_apply_of_not_mem s hxNotPunctU]

end ODSection

/-- Restriction of a holomorphic function is insensitive to the proof of the domain
inclusion (the domain open sets are propositionally equal).  The cast on the left accounts
for the two open sets having the same carrier but different proof fields. -/
lemma holoRes_congr_source {W0 W1 V : Opens X} (h : W0 = W1)
    (h0 : W0 ≤ V) (h1 : W1 ≤ V) (f : Holo (X := X) V) :
    (h ▸ holoRes (X := X) h0 f) = holoRes (X := X) h1 f := by
  cases h
  rfl

/-- `O_X(D)` as a concrete sheaf of abelian groups. -/
noncomputable def analyticODSheaf (D : AnalyticDivisor X) : AbSheaf X where
  sections U := ODSection D U
  addCommGroup U := inferInstance
  res h :=
    { toFun := fun s => s.restrict h
      map_zero' := by
        apply ODSection.ext
        ext x
        rfl
      map_add' := by
        intro s t
        apply ODSection.ext
        ext x
        rfl }
  res_id := by
    intro U s
    apply ODSection.ext
    ext x
    rfl
  res_comp := by
    intro U V W hWV hVU s
    apply ODSection.ext
    ext x
    rfl
  locality := by
    intro U ι' V hU s t h
    apply ODSection.ext
    -- compare underlying holomorphic functions on the covered punctured open
    let W : ι' → Opens X := fun i => punctured D (V i)
    have hW : (⨆ i, W i) = punctured D U := by
      apply Opens.ext
      rw [TopologicalSpace.Opens.coe_iSup]
      ext x
      constructor
      · intro hx
        rw [Set.mem_iUnion] at hx
        rcases hx with ⟨i, hxi⟩
        refine ⟨?_, hxi.2⟩
        have hVi : (V i : Set X) ⊆ (U : Set X) := by
          have := le_iSup V i
          rw [hU] at this
          exact this
        exact hVi hxi.1
      · intro hx
        have hxU : x ∈ ((⨆ i, V i : Opens X) : Set X) := by
          rw [hU]
          exact hx.1
        rw [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion] at hxU
        rcases hxU with ⟨i, hxi⟩
        rw [Set.mem_iUnion]
        exact ⟨i, ⟨hxi, hx.2⟩⟩
    apply holo_locality (X := X) W hW
    intro i
    have hi := congrArg ODSection.toHolo (h i)
    -- `hi` is equality on `punctured D (V i)`, after unfolding `restrict`
    simpa [W, ODSection.restrict] using hi
  gluing := by
    intro U ι' V hU s hcompat
    classical
    -- punctured opens satisfy `punctured D (V i ⊓ V j) = punctured D (V i) ⊓ punctured D (V j)`
    have hpin : ∀ i j, punctured D (V i ⊓ V j) =
        punctured D (V i) ⊓ punctured D (V j) := by
      intro i j
      apply Opens.ext
      ext x
      simp [punctured]
      tauto
    have hWcov : (⨆ i, punctured D (V i)) = punctured D U := by
      apply Opens.ext
      rw [TopologicalSpace.Opens.coe_iSup]
      ext x
      constructor
      · intro hx
        rw [Set.mem_iUnion] at hx
        rcases hx with ⟨i, hxi⟩
        refine ⟨?_, hxi.2⟩
        have hVi : (V i : Set X) ⊆ (U : Set X) := by
          have := le_iSup V i
          rw [hU] at this
          exact this
        exact hVi hxi.1
      · intro hx
        have hxU : x ∈ ((⨆ i, V i : Opens X) : Set X) := by
          rw [hU]
          exact hx.1
        rw [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion] at hxU
        rcases hxU with ⟨i, hxi⟩
        rw [Set.mem_iUnion]
        exact ⟨i, ⟨hxi, hx.2⟩⟩
    have hcompatHolo : ∀ i j,
        holoRes (X := X)
            (inf_le_left : punctured D (V i) ⊓ punctured D (V j) ≤ punctured D (V i))
            (s i).toHolo =
          holoRes (X := X)
            (inf_le_right : punctured D (V i) ⊓ punctured D (V j) ≤ punctured D (V j))
            (s j).toHolo := by
      intro i j
      have hsec := congrArg ODSection.toHolo (hcompat i j)
      apply Subtype.ext
      funext x
      let x0 : (punctured D (V i ⊓ V j) : Opens X) :=
        ⟨x.1, by
          have hx : (x : X) ∈
              ((punctured D (V i) ⊓ punctured D (V j) : Opens X) : Set X) := x.2
          have hc : (punctured D (V i ⊓ V j) : Set X) =
              ((punctured D (V i) ⊓ punctured D (V j) : Opens X) : Set X) := by
            rw [hpin i j]
          rw [← hc] at hx
          exact hx⟩
      have hval := congrFun (congrArg
        (fun f : Holo (X := X) (punctured D (V i ⊓ V j)) =>
          (f : (punctured D (V i ⊓ V j) : Opens X) → ℂ)) hsec) x0
      simpa [ODSection.restrict, holoRes, x0] using hval
    obtain ⟨tHolo, htHolo⟩ := holo_glue (X := X) (fun i => punctured D (V i)) hWcov
      (fun i => (s i).toHolo) hcompatHolo
    refine ⟨ODSection.ofExtend tHolo ?_, ?_⟩
    · intro P hP
      -- pick a chart `i` with `P ∈ V i`
      have hPcov : P ∈ ((⨆ i, V i : Opens X) : Set X) := by
        rw [hU]
        exact hP
      rw [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion] at hPcov
      rcases hPcov with ⟨i, hPi⟩
      obtain ⟨g, hgAn, hgEq⟩ := (s i).extend P hPi
      refine ⟨g, hgAn, ?_⟩
      have hevV : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
          (extChartAt 𝓘(ℂ) P).symm z ∈ (punctured D (V i) : Set X) :=
        eventually_symm_mem_punctured (D := D) (U := V i) hPi
      filter_upwards [hgEq, hevV] with z hz hzV
      rw [hz]
      simp only [chartExpr]
      congr 1
      -- show both chart readings agree at `z`
      let hx := (extChartAt 𝓘(ℂ) P).symm z
      have hxV : hx ∈ (punctured D (V i) : Set X) := hzV
      have hxU : hx ∈ (punctured D U : Set X) := by
        refine ⟨?_, hxV.2⟩
        have hVi : (V i : Set X) ⊆ (U : Set X) := by
          have := le_iSup V i
          rw [hU] at this
          exact this
        exact hVi hxV.1
      have hread_s : holoRead (punctured D (V i)) P (s i).toHolo z =
          (s i).toHolo.1 ⟨hx, hxV⟩ := by
        unfold holoRead
        have hzV' : (extChartAt 𝓘(ℂ) P).symm z ∈ (punctured D (V i) : Set X) := hzV
        rw [extendByZero_apply_of_mem hzV']
      have hread_t : holoRead (punctured D U) P tHolo z =
          tHolo.1 ⟨hx, hxU⟩ := by
        unfold holoRead
        have hzU' : (extChartAt 𝓘(ℂ) P).symm z ∈ (punctured D U : Set X) := by
          simpa [hx] using hxU
        rw [extendByZero_apply_of_mem hzU']
      rw [hread_s, hread_t]
      -- evaluate the gluing equality at `hx`
      have hglue := congrArg
        (fun f : Holo (X := X) (punctured D (V i)) =>
          f.1 ⟨hx, hxV⟩) (htHolo i)
      simpa [holoRes] using hglue.symm
    · intro i
      apply ODSection.ext
      ext x
      -- restriction of glued section to `V i`
      have ht := htHolo i
      have hle : V i ≤ U := by
        have := le_iSup V i
        rw [hU] at this
        exact this
      have h_eq : holoRes (X := X) (punctured_mono (D := D) hle) tHolo =
          (s i).toHolo := by
        simpa using ht
      exact congrArg (fun f : Holo (X := X) (punctured D (V i)) => f.1 x) h_eq

@[simp] lemma analyticODSheaf_res (D : AnalyticDivisor X) {U V : Opens X}
    (h : V ≤ U) (s : ODSection D U) :
    ((analyticODSheaf D).res h) s = s.restrict h := rfl

end Sections


/-! ## Planar analytic helper lemmas for exactness and inclusion -/

section PlanarHelpers

/-- Two analytic functions at `c` that agree on a punctured neighborhood have the same value
at `c` (continuity along `𝓝[≠] c`). -/
lemma analyticAt_value_eq_of_eventuallyEq_nhdsNE {g h : ℂ → ℂ} {c : ℂ}
    (hg : AnalyticAt ℂ g c) (hh : AnalyticAt ℂ h c)
    (heq : g =ᶠ[𝓝[≠] c] h) : g c = h c := by
  have hglim : Tendsto g (𝓝[≠] c) (𝓝 (g c)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hhlim : Tendsto h (𝓝[≠] c) (𝓝 (h c)) :=
    hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hhlim' : Tendsto g (𝓝[≠] c) (𝓝 (h c)) := hhlim.congr' heq.symm
  exact tendsto_nhds_unique hglim hhlim'

/-- If `g` is analytic at `c`, then its difference-quotient `dslope g c` is analytic at `c`. -/
lemma analyticAt_dslope {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) :
    AnalyticAt ℂ (dslope g c) c := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hg
  have hdiffOn : DifferentiableOn ℂ g (Metric.ball c ε) := fun z hz =>
    (hball hz).differentiableWithinAt
  have hds : DifferentiableOn ℂ (dslope g c) (Metric.ball c ε) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds c hε)).mpr hdiffOn
  filter_upwards [Metric.ball_mem_nhds c hε] with z hz
  exact hds.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-- On a punctured neighborhood, `dslope g c z = g z / (z - c)`. -/
lemma dslope_eventuallyEq_div {g : ℂ → ℂ} {c : ℂ} (hg0 : g c = 0) :
    dslope g c =ᶠ[𝓝[≠] c] fun z => g z / (z - c) := by
  filter_upwards [self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz
  have hzc : z ≠ c := by simpa using hz
  rw [dslope_of_ne g hzc, slope_def_field, hg0, sub_zero]

/-- If `g` is analytic at `c` and `g c = 0`, then `g z / (z - c)` (at `z ≠ c`) extends to
an analytic function at `c`. -/
lemma analyticAt_div_sub_of_eq_zero {g : ℂ → ℂ} {c : ℂ}
    (hg : AnalyticAt ℂ g c) (hg0 : g c = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧
      ∀ᶠ z in 𝓝[≠] c, h z = g z / (z - c) :=
  ⟨dslope g c, analyticAt_dslope hg, dslope_eventuallyEq_div hg0⟩

/-- Multiplying an analytic extension for exponent `n` by `z - c` gives one for exponent
`n + 1`, hence in particular for `D + pointDivisor P`. -/
lemma analyticAt_mul_sub_of_analyticAt {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) :
    AnalyticAt ℂ (fun z => (z - c) * g z) c := by
  have hconst : AnalyticAt ℂ (fun _ : ℂ => c) c := analyticAt_const
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - c) c := by
    have hsub := analyticAt_id.sub hconst
    convert hsub using 1
    ext z
    rfl
  exact hlin.mul hg

end PlanarHelpers

/-! ## Support and inclusion of punctured domains -/

section SupportLemmas

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

lemma not_mem_support_add_point_of_ne {D : AnalyticDivisor X} {P x : X}
    (hxP : x ≠ P) (hx : x ∉ (D.support : Set X)) :
    x ∉ ((D + pointDivisor P).support : Set X) := by
  intro h
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at h
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
  apply hx
  rw [Finsupp.add_apply, pointDivisor_apply_of_ne hxP, add_zero] at h
  exact h

lemma mem_support_add_point_of_ne {D : AnalyticDivisor X} {P x : X}
    (hxP : x ≠ P) (hx : x ∈ (D.support : Set X)) :
    x ∈ ((D + pointDivisor P).support : Set X) := by
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx ⊢
  rw [Finsupp.add_apply, pointDivisor_apply_of_ne hxP, add_zero]
  exact hx

lemma mem_punctured_of_mem_punctured_add_point_of_ne {D : AnalyticDivisor X}
    {U : Opens X} {P x : X}
    (hx : x ∈ (punctured (D + pointDivisor P) U : Set X)) (hxP : x ≠ P) :
    x ∈ (punctured D U : Set X) :=
  ⟨hx.1, fun hD => hx.2 (mem_support_add_point_of_ne hxP hD)⟩

lemma eventually_symm_ne {P Q : X} (hQP : Q ≠ P) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) Q Q),
      (extChartAt 𝓘(ℂ) Q).symm z ≠ P := by
  have hmem : ({P} : Set X)ᶜ ∈ 𝓝 Q := isOpen_compl_singleton.mem_nhds hQP
  have hpre : (extChartAt 𝓘(ℂ) Q).symm ⁻¹' ({P} : Set X)ᶜ ∈
      𝓝 (extChartAt 𝓘(ℂ) Q Q) := by
    apply (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).preimage_mem_nhds
    simpa [extChartAt_to_inv] using hmem
  have hpre_ev : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) Q Q),
      (extChartAt 𝓘(ℂ) Q).symm z ≠ P := by
    filter_upwards [hpre] with z hz
    exact hz
  filter_upwards [hpre_ev.filter_mono nhdsWithin_le_nhds] with z hz
  exact hz

end SupportLemmas

/-! ## The inclusion `O_X(D) → O_X(D + P)` -/

section Inclusion

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]
variable {D : AnalyticDivisor X} {U : Opens X}

/-- If `P` is the only point added by `P` to the support of `D`, then a section of `O_X(D)`
extends holomorphically to `P`; this happens exactly when `D P = -1`. -/
lemma mdifferentiableAt_total_of_section_of_notMem_add_support
    (s : ODSection D U) {P : X} (hP : P ∈ U)
    (hPnot : P ∉ (D + pointDivisor P).support) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s.total P := by
  classical
  have hDP : D P = -1 := by
    have hzero : (D + pointDivisor P) P = 0 := by
      by_contra h
      exact hPnot (Finsupp.mem_support_iff.mpr h)
    rw [Finsupp.add_apply, pointDivisor_self] at hzero
    omega
  obtain ⟨g, hgAn, hgEq⟩ := s.extend P hP
  let c := extChartAt 𝓘(ℂ) P P
  let g' : ℂ → ℂ := fun z => (z - c) * g z
  have hg'An : AnalyticAt ℂ g' c := analyticAt_mul_sub_of_analyticAt hgAn
  have hPmemD : P ∈ D.support :=
    Finsupp.mem_support_iff.mpr (by rw [hDP]; norm_num)
  have hPnotPunct : P ∉ (punctured D U : Set X) := fun h => h.2 hPmemD
  -- g' agrees with the chart reading of `s.total` on a punctured neighborhood
  have heq_p : g' =ᶠ[𝓝[≠] c] fun z => s.total ((extChartAt 𝓘(ℂ) P).symm z) := by
    filter_upwards [hgEq, self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)]
      with z hz hzne
    have hzc : z ≠ c := by simpa using hzne
    have hread : holoRead (punctured D U) P s.toHolo z =
        s.total ((extChartAt 𝓘(ℂ) P).symm z) := rfl
    rw [show g' z = (z - c) * g z from rfl, hz]
    simp only [chartExpr]
    rw [hread, hDP]
    have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
    rw [show ((z - c) ^ (-1 : ℤ)) = (z - c)⁻¹ by simp [zpow_neg]]
    field_simp [hzcd]
  have heq_full : g' =ᶠ[𝓝 c] fun z => s.total ((extChartAt 𝓘(ℂ) P).symm z) := by
    have hpunct : ∀ᶠ z in 𝓝 c, z ≠ c →
        g' z = s.total ((extChartAt 𝓘(ℂ) P).symm z) :=
      eventually_nhdsWithin_iff.mp heq_p
    have hatc : g' c = s.total ((extChartAt 𝓘(ℂ) P).symm c) := by
      have hc : (extChartAt 𝓘(ℂ) P).symm c = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
      simp [g', c, hPnotPunct, ODSection.total_apply_of_not_mem]
    filter_upwards [hpunct] with z hz
    by_cases hzc : z = c
    · subst z
      exact hatc
    · exact hz hzc
  have hchartAn : AnalyticAt ℂ (fun z => s.total ((extChartAt 𝓘(ℂ) P).symm z)) c :=
    hg'An.congr heq_full
  exact mdifferentiableAt_of_analyticAt_chart hchartAn

/-- The induced section inclusion `O_X(D) → O_X(D + P)` on a fixed open set. -/
noncomputable def divisorInclSection (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection D U) : ODSection (D + pointDivisor P) U := by
  classical
  let fHolo : Holo (X := X) (punctured (D + pointDivisor P) U) :=
    ⟨fun x => s.total (x : X), by
      intro x
      by_cases hxP : (x : X) = P
      · have hxU : (x : X) ∈ U := x.2.1
        have hxNot : (x : X) ∉ (D + pointDivisor (x : X)).support := by
          have hD' : D + pointDivisor (x : X) = D + pointDivisor P := by rw [hxP]
          rw [hD']
          exact x.2.2
        have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s.total (x : X) :=
          mdifferentiableAt_total_of_section_of_notMem_add_support (D := D) (U := U) s hxU hxNot
        exact MDifferentiableAt.comp (f := Subtype.val) x (g := s.total) hmd
          (mdifferentiable_subtype_val (X := X) (punctured (D + pointDivisor P) U) x)
      · have hxmem : (x : X) ∈ (punctured D U : Set X) :=
          mem_punctured_of_mem_punctured_add_point_of_ne (D := D) (U := U) (P := P) x.2 hxP
        have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s.total (x : X) :=
          mdifferentiableAt_extendByZero (X := X) (punctured D U) s.toHolo.2 hxmem
        exact MDifferentiableAt.comp (f := Subtype.val) x (g := s.total) hmd
          (mdifferentiable_subtype_val (X := X) (punctured (D + pointDivisor P) U) x)⟩
  have hfHolo_apply : ∀ x : (punctured (D + pointDivisor P) U : Opens X),
      fHolo.1 x = s.total (x : X) := fun _ => rfl
  refine ODSection.ofExtend fHolo ?_
  intro Q hQ
  obtain ⟨g, hgAn, hgEq⟩ := s.extend Q hQ
  by_cases hQP : Q = P
  · -- At `P`, multiply the `D`-extension by `z - c` to get the `D+P`-extension.
    subst Q
    let c := extChartAt 𝓘(ℂ) P P
    let g' : ℂ → ℂ := fun z => (z - c) * g z
    have hg'An : AnalyticAt ℂ g' c := analyticAt_mul_sub_of_analyticAt hgAn
    refine ⟨g', hg'An, ?_⟩
    have hev := eventually_symm_mem_punctured (D := D + pointDivisor P) (U := U) (P := P) hQ
    filter_upwards [hgEq, hev,
      self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz hzPunct hzne
    have hzc : z ≠ c := by simpa using hzne
    have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
    have hD'P : (D + pointDivisor P) P = D P + 1 := by
      rw [Finsupp.add_apply, pointDivisor_self]
    have hread_t : holoRead (punctured (D + pointDivisor P) U) P fHolo z =
        s.total ((extChartAt 𝓘(ℂ) P).symm z) := by
      unfold holoRead
      rw [extendByZero_apply_of_mem hzPunct]
    have hread_s : holoRead (punctured D U) P s.toHolo z =
        s.total ((extChartAt 𝓘(ℂ) P).symm z) := rfl
    rw [show g' z = (z - c) * g z from rfl, hz]
    simp only [chartExpr]
    rw [hread_s, hread_t, hD'P, zpow_add₀ hzcd]
    have hzpow1 : (z - c) ^ (1 : ℤ) = (z - c) := by simp
    rw [hzpow1]
    ring
  · -- Away from `P`, the exponent and the chart reading are unchanged.
    refine ⟨g, hgAn, ?_⟩
    have hev := eventually_symm_mem_punctured (D := D + pointDivisor P) (U := U) (P := Q) hQ
    filter_upwards [hgEq, hev] with z hz hzPunct
    have hDQ : (D + pointDivisor P) Q = D Q := by
      rw [Finsupp.add_apply, pointDivisor_apply_of_ne hQP, add_zero]
    have hread_t : holoRead (punctured (D + pointDivisor P) U) Q fHolo z =
        s.total ((extChartAt 𝓘(ℂ) Q).symm z) := by
      unfold holoRead
      rw [extendByZero_apply_of_mem hzPunct]
    have hread_s : holoRead (punctured D U) Q s.toHolo z =
        s.total ((extChartAt 𝓘(ℂ) Q).symm z) := rfl
    simp only [chartExpr] at hz ⊢
    rw [hread_s] at hz
    rw [hDQ, hread_t]
    exact hz

@[simp] lemma divisorInclSection_apply_total_of_mem
    (s : ODSection D U) {P x : X}
    (hx : x ∈ (punctured (D + pointDivisor P) U : Set X)) :
    (divisorInclSection D P U s).total x = s.total x := by
  unfold ODSection.total
  rw [extendByZero_apply_of_mem hx]
  rfl

@[simp] lemma divisorInclSection_toHolo_apply
    (s : ODSection D U) {P x : X}
    (hx : x ∈ (punctured (D + pointDivisor P) U : Set X)) :
    (divisorInclSection D P U s).toHolo.1 ⟨x, hx⟩ = s.total x := by
  unfold divisorInclSection
  rfl

end Inclusion


/-! ## The generic single-point skyscraper sheaf -/

section Skyscraper

variable {X : Type} [TopologicalSpace X]

/-- Sections of the skyscraper sheaf at `P`: all of `ℂ` over opens containing `P`, and `0`
otherwise. -/
noncomputable def skyscraperSubgroup (P : X) (U : Opens X) : AddSubgroup ℂ where
  carrier := { x : ℂ | P ∉ U → x = 0 }
  zero_mem' := by intro _; rfl
  add_mem' := by
    intro a b ha hb hnot
    rw [ha hnot, hb hnot, add_zero]
  neg_mem' := by
    intro a ha hnot
    rw [ha hnot, neg_zero]

/-- The sections of the skyscraper sheaf at `P` over `U`. -/
abbrev SkyscraperSection (P : X) (U : Opens X) : Type :=
  ↥(skyscraperSubgroup P U)

noncomputable def skyscraperResFun (P : X) {U V : Opens X} (_h : V ≤ U)
    (s : SkyscraperSection P U) : SkyscraperSection P V := by
  classical
  by_cases hV : P ∈ V
  · exact ⟨s.1, fun hnot => (hnot hV).elim⟩
  · exact 0

noncomputable def skyscraperRes (P : X) {U V : Opens X} (h : V ≤ U) :
    SkyscraperSection P U →+ SkyscraperSection P V where
  toFun := skyscraperResFun P h
  map_zero' := by
    apply Subtype.ext
    classical
    unfold skyscraperResFun
    by_cases hV : P ∈ V <;> simp [hV]
  map_add' a b := by
    apply Subtype.ext
    classical
    unfold skyscraperResFun
    by_cases hV : P ∈ V <;> simp [hV]

lemma skyscraperSections_locality (P : X) {U : Opens X}
    {ι : Type} (V : ι → Opens X) (hU : (⨆ i, V i) = U)
    (s t : SkyscraperSection P U)
    (h : ∀ i, skyscraperRes P (hU ▸ le_iSup V i) s =
      skyscraperRes P (hU ▸ le_iSup V i) t) : s = t := by
  apply Subtype.ext
  by_cases hP : P ∈ U
  · have hPmem : P ∈ (⨆ i, V i) := by rw [hU]; exact hP
    obtain ⟨i, hPi⟩ := Opens.mem_iSup.mp hPmem
    have hi := congrArg Subtype.val (h i)
    simpa [skyscraperRes, skyscraperResFun, hPi] using hi
  · have hs0 : s.1 = 0 := s.2 hP
    have ht0 : t.1 = 0 := t.2 hP
    rw [hs0, ht0]

lemma skyscraperSections_gluing (P : X) {U : Opens X}
    {ι : Type} (V : ι → Opens X) (hU : (⨆ i, V i) = U)
    (s : ∀ i, SkyscraperSection P (V i))
    (hcompat : ∀ i j,
      skyscraperRes P (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
        skyscraperRes P (inf_le_right : V i ⊓ V j ≤ V j) (s j)) :
    ∃ t : SkyscraperSection P U, ∀ i,
      skyscraperRes P (hU ▸ le_iSup V i) t = s i := by
  classical
  by_cases hP : P ∈ U
  · have hPmem : P ∈ (⨆ i, V i) := by rw [hU]; exact hP
    obtain ⟨i, hPi⟩ := Opens.mem_iSup.mp hPmem
    let t : SkyscraperSection P U := ⟨(s i).1, fun hnot => (hnot hP).elim⟩
    refine ⟨t, ?_⟩
    intro j
    by_cases hj : P ∈ V j
    · apply Subtype.ext
      have hPij : P ∈ V i ⊓ V j := ⟨hPi, hj⟩
      have hcomp : (s i).1 = (s j).1 := by
        have h := congrArg Subtype.val (hcompat i j)
        simpa [skyscraperRes, skyscraperResFun, hPij] using h
      change (skyscraperResFun P (hU ▸ le_iSup V j) t).1 = (s j).1
      simp [skyscraperResFun, hj, t, hcomp]
    · apply Subtype.ext
      have hs0 : (s j).1 = 0 := (s j).2 hj
      change (skyscraperResFun P (hU ▸ le_iSup V j) t).1 = (s j).1
      simp [skyscraperResFun, hj, hs0]
  · refine ⟨0, ?_⟩
    intro j
    have hj : P ∉ V j := by
      intro hPj
      exact hP ((hU ▸ le_iSup V j) hPj)
    apply Subtype.ext
    have hs0 : (s j).1 = 0 := (s j).2 hj
    change (skyscraperResFun P (hU ▸ le_iSup V j) 0).1 = (s j).1
    simp [skyscraperResFun, hj, hs0]

/-- The skyscraper sheaf `ℂ_P` at a point `P` of an arbitrary topological space. -/
noncomputable def skyscraperSheaf (P : X) : AbSheaf X where
  sections U := SkyscraperSection P U
  addCommGroup U := inferInstance
  res h := skyscraperRes P h
  res_id := by
    intro U s
    apply Subtype.ext
    classical
    change (skyscraperResFun P (le_rfl : U ≤ U) s).1 = s.1
    unfold skyscraperResFun
    by_cases hP : P ∈ U
    · simp [hP]
    · have hs0 : s.1 = 0 := s.2 hP
      simp [hP, hs0]
  res_comp := by
    intro U V W hWV hVU s
    apply Subtype.ext
    classical
    change (skyscraperResFun P hWV (skyscraperResFun P hVU s)).1 =
      (skyscraperResFun P (hWV.trans hVU) s).1
    unfold skyscraperResFun
    by_cases hW : P ∈ W
    · have hV : P ∈ V := hWV hW
      simp [hW, hV]
    · simp [hW]
  locality := skyscraperSections_locality P
  gluing := skyscraperSections_gluing P

@[simp] lemma skyscraperSheaf_res (P : X) {U V : Opens X} (h : V ≤ U)
    (s : SkyscraperSection P U) :
    ((skyscraperSheaf P).res h) s = skyscraperRes P h s := rfl

end Skyscraper

/-! ## The inclusion homomorphism and principal-part map -/

section InclusionHom

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]
variable {D : AnalyticDivisor X} {P : X}

/-- The sheaf morphism `O_X(D) → O_X(D + P)` induced by the section inclusion. -/
noncomputable def divisorInclHom (D : AnalyticDivisor X) (P : X) :
    RiemannSurface.SixTerm.SheafHom (analyticODSheaf D)
      (analyticODSheaf (D + pointDivisor P)) where
  app U : ODSection D U →+ ODSection (D + pointDivisor P) U :=
    { toFun := divisorInclSection D P U
      map_zero' := by
        apply ODSection.ext
        apply Subtype.ext
        funext x
        simp [divisorInclSection, ODSection.total_zero]
      map_add' := fun s t => by
        apply ODSection.ext
        apply Subtype.ext
        funext x
        simp [divisorInclSection, ODSection.total_add s t x] }
  naturality := by
    intro U V h s
    change ODSection D U at s
    apply ODSection.ext
    apply Subtype.ext
    funext x
    have hxPV : (x : X) ∈ (punctured (D + pointDivisor P) V : Set X) := x.2
    have hxPU : (x : X) ∈ (punctured (D + pointDivisor P) U : Set X) :=
      punctured_mono (D := D + pointDivisor P) h hxPV
    have hval := ODSection.total_restrict_of_mem_punctured_add (D := D) (P := P)
      h s hxPV
    change (divisorInclSection D P V (s.restrict h)).toHolo.1 x =
      ((divisorInclSection D P U s).restrict h).toHolo.1 x
    change (divisorInclSection D P V (s.restrict h)).toHolo.1 x =
      (holoRes (X := X) (punctured_mono (D := D + pointDivisor P) h)
        (divisorInclSection D P U s).toHolo).1 x
    change (divisorInclSection D P V (s.restrict h)).toHolo.1 x =
      (divisorInclSection D P U s).toHolo.1 ⟨x, hxPU⟩
    rw [divisorInclSection_toHolo_apply, divisorInclSection_toHolo_apply]
    exact hval

lemma divisorInclHom_injective (D : AnalyticDivisor X) (P : X) (U : Opens X) :
    Function.Injective ((divisorInclHom D P).app U) := by
  classical
  intro s t hst
  change ODSection D U at s t
  have hsec : divisorInclSection D P U s = divisorInclSection D P U t := hst
  have hh := congrArg ODSection.toHolo hsec
  have htot : ∀ x : X, x ∈ (punctured (D + pointDivisor P) U : Set X) →
      s.total x = t.total x := by
    intro x hx
    have hval := congrFun (congrArg
      (fun f : Holo (X := X) (punctured (D + pointDivisor P) U) =>
        (f : (punctured (D + pointDivisor P) U : Opens X) → ℂ)) hh)
      ⟨x, hx⟩
    simpa [divisorInclSection] using hval
  apply ODSection.ext
  apply Subtype.ext
  funext x
  by_cases hx' : (x : X) ∈ (punctured (D + pointDivisor P) U : Set X)
  · have h := htot x hx'
    rw [ODSection.total_apply_of_mem s x.2, ODSection.total_apply_of_mem t x.2] at h
    exact h
  · have hxU : (x : X) ∈ U := x.2.1
    have hxNotD : (x : X) ∉ (D.support : Set X) := x.2.2
    have hxSuppD' : (x : X) ∈ ((D + pointDivisor P).support : Set X) := by
      by_contra h
      exact hx' ⟨hxU, h⟩
    have hxP : (x : X) = P := by
      by_contra hne
      apply hx'
      refine ⟨hxU, ?_⟩
      intro hsupp'
      have hxD : (x : X) ∈ (D.support : Set X) := by
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hsupp' ⊢
        by_contra hD0
        apply hsupp'
        rw [Finsupp.add_apply, pointDivisor_apply_of_ne hne, add_zero]
        exact hD0
      exact hxNotD hxD
    have hPmemU : P ∈ U := by
      rw [← hxP]
      exact hxU
    have hPnotSupp : P ∉ (D.support : Set X) := by
      rw [← hxP]
      exact hxNotD
    have hPmem : P ∈ (punctured D U : Set X) := ⟨hPmemU, hPnotSupp⟩
    have hDP : D P = 0 := by
      by_contra hne
      exact hPnotSupp (Finsupp.mem_support_iff.mpr hne)
    have heqNear : holoRead (punctured D U) P s.toHolo =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
        holoRead (punctured D U) P t.toHolo := by
      filter_upwards [eventually_symm_mem_punctured (D := D + pointDivisor P)
        (U := U) (P := P) hPmemU] with z hz
      have h := htot ((extChartAt 𝓘(ℂ) P).symm z) hz
      simpa [holoRead, ODSection.total] using h
    have hval_eq : s.total P = t.total P := by
      have hc := analyticAt_value_eq_of_eventuallyEq_nhdsNE
        (analyticAt_holoRead P s.toHolo hPmem)
        (analyticAt_holoRead P t.toHolo hPmem) heqNear
      rw [holoRead_self P s.toHolo hPmem, holoRead_self P t.toHolo hPmem] at hc
      rw [ODSection.total_apply_of_mem s hPmem, ODSection.total_apply_of_mem t hPmem]
      exact hc
    have hxeq : x = ⟨P, hPmem⟩ := Subtype.ext hxP
    rw [hxeq]
    rw [ODSection.total_apply_of_mem s hPmem, ODSection.total_apply_of_mem t hPmem] at hval_eq
    exact hval_eq

end InclusionHom


/-! ## The principal-part map -/

section PrincipalPart

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]
variable {D : AnalyticDivisor X} {P : X} {U : Opens X}

/-- A chosen analytic extension at `P` of the chart expression of a section of
`O_X(D + P)` (when `P ∈ U`). -/
noncomputable def principalPartExtension (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U) (hP : P ∈ U) : ℂ → ℂ :=
  Classical.choose (s.extend P hP)

lemma principalPartExtension_spec (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U) (hP : P ∈ U) :
    AnalyticAt ℂ (principalPartExtension D P U s hP) (extChartAt 𝓘(ℂ) P P) ∧
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
      principalPartExtension D P U s hP z =
        chartExpr (D + pointDivisor P) U s.toHolo P z :=
  Classical.choose_spec (s.extend P hP)

/-- The principal-part value of a section of `O_X(D + P)` at `P`: the value at the chart
centre of an analytic extension of `(z - ψ_P(P))^{D(P)+1} f(ψ_P⁻¹ z)`.  It is `0` over
opens not containing `P`. -/
noncomputable def principalPartValue (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U) : SkyscraperSection P U := by
  classical
  exact if hP : P ∈ U then
    ⟨principalPartExtension D P U s hP (extChartAt 𝓘(ℂ) P P),
      fun hnot => (hnot hP).elim⟩
  else 0

lemma principalPartValue_of_mem (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U) (hP : P ∈ U) :
    (principalPartValue D P U s).1 =
      principalPartExtension D P U s hP (extChartAt 𝓘(ℂ) P P) := by
  classical
  simp [principalPartValue, hP]

lemma principalPartValue_of_not_mem (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U) (hP : P ∉ U) :
    principalPartValue D P U s = 0 := by
  classical
  simp [principalPartValue, hP]

/-- The principal-part sheaf morphism `O_X(D + P) → ℂ_P`. -/
noncomputable def principalPartHom (D : AnalyticDivisor X) (P : X) :
    RiemannSurface.SixTerm.SheafHom
      (analyticODSheaf (D + pointDivisor P)) (skyscraperSheaf P) where
  app U : ODSection (D + pointDivisor P) U →+ SkyscraperSection P U :=
    { toFun := principalPartValue D P U
      map_zero' := by
        classical
        apply Subtype.ext
        by_cases hP : P ∈ U
        · rw [principalPartValue_of_mem D P U 0 hP]
          have hspec := principalPartExtension_spec (D := D) (P := P) (U := U)
            (0 : ODSection (D + pointDivisor P) U) hP
          have heq : principalPartExtension D P U 0 hP =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
              (0 : ℂ → ℂ) := by
            change ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
              principalPartExtension D P U 0 hP z = (0 : ℂ → ℂ) z
            filter_upwards [hspec.2] with z hz
            rw [hz]
            simp [chartExpr, holoRead_zero]
          have hval := analyticAt_value_eq_of_eventuallyEq_nhdsNE hspec.1 analyticAt_const heq
          exact hval
        · rw [principalPartValue_of_not_mem D P U 0 hP]
      map_add' := fun s t => by
        classical
        apply Subtype.ext
        by_cases hP : P ∈ U
        · change (principalPartValue D P U (s + t)).1 =
            (principalPartValue D P U s).1 + (principalPartValue D P U t).1
          rw [principalPartValue_of_mem D P U (s + t) hP,
            principalPartValue_of_mem D P U s hP,
            principalPartValue_of_mem D P U t hP]
          have hs := principalPartExtension_spec (D := D) (P := P) (U := U) s hP
          have ht := principalPartExtension_spec (D := D) (P := P) (U := U) t hP
          have hst := principalPartExtension_spec (D := D) (P := P) (U := U) (s + t) hP
          have hgs : AnalyticAt ℂ
              (fun z => principalPartExtension D P U s hP z +
                principalPartExtension D P U t hP z)
              (extChartAt 𝓘(ℂ) P P) := hs.1.add ht.1
          have heq : principalPartExtension D P U (s + t) hP =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
              fun z => principalPartExtension D P U s hP z +
                principalPartExtension D P U t hP z := by
            filter_upwards [hst.2, hs.2, ht.2] with z hzST hzS hzT
            rw [hzST, hzS, hzT]
            simp only [chartExpr]
            have hread : holoRead (punctured (D + pointDivisor P) U) P (s + t).toHolo z =
                holoRead (punctured (D + pointDivisor P) U) P s.toHolo z +
                  holoRead (punctured (D + pointDivisor P) U) P t.toHolo z := by
              simpa using congrFun (holoRead_add (punctured (D + pointDivisor P) U) P
                s.toHolo t.toHolo) z
            rw [hread]
            ring
          have huniq := analyticAt_value_eq_of_eventuallyEq_nhdsNE hst.1 hgs heq
          simpa [Pi.add_apply] using huniq
        · rw [principalPartValue_of_not_mem D P U (s + t) hP,
            principalPartValue_of_not_mem D P U s hP,
            principalPartValue_of_not_mem D P U t hP]
          simp }
  naturality := by
    intro U V h s
    classical
    change ODSection (D + pointDivisor P) U at s
    apply Subtype.ext
    simp only [analyticODSheaf_res]
    by_cases hP : P ∈ V
    · have hPU : P ∈ U := h hP
      have hsr := principalPartExtension_spec (D := D) (P := P) (U := V) (s.restrict h) hP
      have hs := principalPartExtension_spec (D := D) (P := P) (U := U) s hPU
      change (principalPartValue D P V (s.restrict h)).1 =
        (skyscraperRes P h (principalPartValue D P U s)).1
      have hresval : (skyscraperRes P h (principalPartValue D P U s)).1 =
          (principalPartValue D P U s).1 := by
        simp [skyscraperRes, skyscraperResFun, hP]
      rw [hresval]
      rw [principalPartValue_of_mem D P V (s.restrict h) hP,
        principalPartValue_of_mem D P U s hPU]
      apply analyticAt_value_eq_of_eventuallyEq_nhdsNE hsr.1 hs.1
      filter_upwards [hsr.2, hs.2,
        eventually_symm_mem_punctured (D := D + pointDivisor P) (U := V) (P := P) hP]
        with z hzSR hzS hzV
      rw [hzSR, hzS]
      have hread : holoRead (punctured (D + pointDivisor P) V) P (s.restrict h).toHolo z =
          holoRead (punctured (D + pointDivisor P) U) P s.toHolo z := by
        unfold holoRead ODSection.restrict holoRes
        rw [extendByZero_apply_of_mem hzV,
          extendByZero_apply_of_mem (punctured_mono (D := D + pointDivisor P) h hzV)]
        rfl
      simp only [chartExpr, hread]
    · change (principalPartValue D P V (s.restrict h)).1 =
        (skyscraperRes P h (principalPartValue D P U s)).1
      have hres0 : (skyscraperRes P h (principalPartValue D P U s)).1 = 0 := by
        simp [skyscraperRes, skyscraperResFun, hP]
      rw [hres0, principalPartValue_of_not_mem D P V (s.restrict h) hP]
      rfl

end PrincipalPart


/-! ## Exactness at the middle term: the easy inclusion-into-kernel direction -/

section Exactness

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]
variable {D : AnalyticDivisor X} {P : X} {U : Opens X}

lemma punctured_le_add_of_apply_ne_zero (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (hDP : D P ≠ 0) :
    punctured D U ≤ punctured (D + pointDivisor P) U := by
  intro x hx
  have hxP : x ≠ P := by
    intro h
    subst h
    exact hx.2 (Finsupp.mem_support_iff.mpr hDP)
  refine ⟨hx.1, ?_⟩
  exact not_mem_support_add_point_of_ne hxP hx.2

lemma punctured_add_le_of_apply_eq_zero (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (hDP : D P = 0) :
    punctured (D + pointDivisor P) U ≤ punctured D U := by
  intro x hx
  have hxP : x ≠ P := by
    intro h
    apply hx.2
    rw [h]
    apply Finsupp.mem_support_iff.mpr
    rw [Finsupp.add_apply, pointDivisor_self, hDP]
    norm_num
  refine ⟨hx.1, ?_⟩
  intro hxD
  exact hx.2 (mem_support_add_point_of_ne hxP hxD)

lemma principalPartHom_of_inclusion_eq_zero (D : AnalyticDivisor X) (P : X)
    (U : Opens X) (s : ODSection D U) :
    ((principalPartHom D P).app U) (divisorInclSection D P U s) = 0 := by
  classical
  by_cases hP : P ∈ U
  · apply Subtype.ext
    change (principalPartValue D P U (divisorInclSection D P U s)).1 = 0
    rw [principalPartValue_of_mem D P U (divisorInclSection D P U s) hP]
    let c := extChartAt 𝓘(ℂ) P P
    let g : ℂ → ℂ := principalPartExtension D P U (divisorInclSection D P U s) hP
    let gs : ℂ → ℂ := principalPartExtension D P U (divisorInclSection D P U s) hP
    obtain ⟨hgs, hgsAn, hgsEq⟩ := s.extend P hP
    let g' : ℂ → ℂ := fun z => (z - c) * hgs z
    have hg'An : AnalyticAt ℂ g' c := analyticAt_mul_sub_of_analyticAt hgsAn
    have hinc := principalPartExtension_spec (D := D) (P := P) (U := U)
      (divisorInclSection D P U s) hP
    have heq : g =ᶠ[𝓝[≠] c] g' := by
      filter_upwards [hinc.2, hgsEq,
        eventually_symm_mem_punctured (D := D + pointDivisor P) (U := U) (P := P) hP,
        self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hzInc hzS hzPunct hzne
      have hzc : z ≠ c := by simpa using hzne
      have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hread_inc : holoRead (punctured (D + pointDivisor P) U) P
            (divisorInclSection D P U s).toHolo z = s.total ((extChartAt 𝓘(ℂ) P).symm z) := by
        unfold holoRead
        rw [extendByZero_apply_of_mem hzPunct]
        exact divisorInclSection_toHolo_apply s hzPunct
      have hread_s : holoRead (punctured D U) P s.toHolo z =
          s.total ((extChartAt 𝓘(ℂ) P).symm z) := rfl
      change principalPartExtension D P U (divisorInclSection D P U s) hP z = g' z
      rw [hzInc, show g' z = (z - c) * hgs z from rfl, hzS]
      simp only [chartExpr]
      rw [hread_inc, hread_s]
      have hD'P : (D + pointDivisor P) P = D P + 1 := by
        rw [Finsupp.add_apply, pointDivisor_self]
      rw [hD'P, zpow_add₀ hzcd]
      have hzpow1 : (z - c) ^ (1 : ℤ) = (z - c) := by simp
      rw [hzpow1]
      ring
    have hval := analyticAt_value_eq_of_eventuallyEq_nhdsNE hinc.1 hg'An heq
    rw [hval]
    simp [g', c]
  · apply Subtype.ext
    change (principalPartValue D P U (divisorInclSection D P U s)).1 = 0
    rw [principalPartValue_of_not_mem D P U (divisorInclSection D P U s) hP]
    rfl

end Exactness


section KernelPreimage

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Transport a holomorphic function along an equality of open sets. -/
noncomputable def holoCongr {V W : Opens X} (h : V = W) (f : Holo (X := X) W) :
    Holo (X := X) V :=
  h.symm ▸ f

@[simp] lemma holoCongr_apply {V W : Opens X} (h : V = W) (f : Holo (X := X) W)
    {x : X} (hx : x ∈ (V : Set X)) :
    (holoCongr h f).1 ⟨x, hx⟩ = f.1 ⟨x, by rw [← h]; exact hx⟩ := by
  cases h
  rfl

@[simp] lemma holoCongr_total {V W : Opens X} (h : V = W) (f : Holo (X := X) W) :
    extendByZero V (holoCongr h f).1 = extendByZero W f.1 := by
  cases h
  rfl

lemma punctured_eq_of_notMem {D : AnalyticDivisor X} {P : X} {U : Opens X}
    (hP : P ∉ U) :
    punctured D U = punctured (D + pointDivisor P) U := by
  apply Opens.ext
  ext x
  change (x ∈ (U : Set X) ∧ x ∉ (D.support : Set X)) ↔
    (x ∈ (U : Set X) ∧ x ∉ ((D + pointDivisor P).support : Set X))
  constructor
  · rintro ⟨hxU, hxD⟩
    have hxP : x ≠ P := fun h => hP (h ▸ hxU)
    exact ⟨hxU, not_mem_support_add_point_of_ne hxP hxD⟩
  · rintro ⟨hxU, hxD'⟩
    have hxP : x ≠ P := fun h => hP (h ▸ hxU)
    refine ⟨hxU, ?_⟩
    intro hxD
    exact hxD' (mem_support_add_point_of_ne hxP hxD)

/-- Kernel preimage for the principal-part map: a section of `O_X(D + P)` whose principal
part at `P` vanishes is the inclusion of a section of `O_X(D)`. -/
theorem exists_preimage_of_principalPartValue_eq_zero
    (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U)
    (hker : principalPartValue D P U s = 0) :
    ∃ s0 : ODSection D U, divisorInclSection D P U s0 = s := by
  classical
  by_cases hP : P ∈ U
  · -- principal-part extension at P and its value zero
    let c := extChartAt 𝓘(ℂ) P P
    let g : ℂ → ℂ := principalPartExtension D P U s hP
    have hspec := principalPartExtension_spec D P U s hP
    have hgc : g c = 0 := by
      have hv : (principalPartValue D P U s).1 = g c :=
        principalPartValue_of_mem D P U s hP
      have h0 : (principalPartValue D P U s).1 = 0 := by rw [hker]; rfl
      exact hv.symm.trans h0
    let h : ℂ → ℂ := dslope g c
    have hhAn : AnalyticAt ℂ h c := analyticAt_dslope hspec.1
    have hhEq : h =ᶠ[𝓝[≠] c] fun z => g z / (z - c) := dslope_eventuallyEq_div hgc
    by_cases hd0 : D P = 0
    · -- case `D P = 0`: extend `s` holomorphically across `P`
      have hPnotMem : P ∈ (D + pointDivisor P).support := by
        apply Finsupp.mem_support_iff.mpr
        rw [Finsupp.add_apply, pointDivisor_self, hd0]
        norm_num
      let v : ℂ := h c
      let F : X → ℂ := Function.update s.total P v
      have hF_chart_punct : ∀ᶠ z in 𝓝[≠] c, F ((extChartAt 𝓘(ℂ) P).symm z) = h z := by
        filter_upwards [eventually_symm_mem_punctured (D := D + pointDivisor P)
            (U := U) (P := P) hP, hspec.2, hhEq,
          self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz' hzG hzH hzne
        have hzc : z ≠ c := by simpa using hzne
        have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
        have hxP : (extChartAt 𝓘(ℂ) P).symm z ≠ P := by
          intro hxeq
          apply hz'.2
          rw [hxeq]
          exact hPnotMem
        have hFx : F ((extChartAt 𝓘(ℂ) P).symm z) =
            s.total ((extChartAt 𝓘(ℂ) P).symm z) := by
          unfold F
          exact Function.update_of_ne hxP v s.total
        have htotal : holoRead (punctured (D + pointDivisor P) U) P s.toHolo z =
            s.total ((extChartAt 𝓘(ℂ) P).symm z) := rfl
        rw [hFx, hzH]
        have hzG' : g z = chartExpr (D + pointDivisor P) U s.toHolo P z := by
          simpa [g] using hzG
        rw [hzG']
        simp only [chartExpr]
        rw [htotal]
        have hD'P : (D + pointDivisor P) P = 1 := by
          rw [Finsupp.add_apply, pointDivisor_self, hd0]
          norm_num
        rw [hD'P]
        have hzpow1 : (z - c) ^ (1 : ℤ) = (z - c) := by simp
        rw [hzpow1]
        field_simp [hzcd]
      have hF_chart_full : (fun z => F ((extChartAt 𝓘(ℂ) P).symm z)) =ᶠ[𝓝 c] h := by
        change ∀ᶠ z in 𝓝 c, F ((extChartAt 𝓘(ℂ) P).symm z) = h z
        have hp : ∀ᶠ z in 𝓝 c, z ≠ c → F ((extChartAt 𝓘(ℂ) P).symm z) = h z :=
          eventually_nhdsWithin_iff.mp hF_chart_punct
        have hcEq : F ((extChartAt 𝓘(ℂ) P).symm c) = h c := by
          have hc : (extChartAt 𝓘(ℂ) P).symm c = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
          rw [hc]
          simp [F, v]
        filter_upwards [hp] with z hz
        by_cases hzc : z = c
        · subst z
          exact hcEq
        · exact hz hzc
      have hmdP : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F P := by
        apply mdifferentiableAt_of_analyticAt_chart
        exact hhAn.congr hF_chart_full.symm
      have hFmd : ∀ x, x ∈ (punctured D U : Set X) →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := by
        intro x hx
        by_cases hxP : x = P
        · subst hxP
          exact hmdP
        · have hxNotSupp' : x ∉ ((D + pointDivisor P).support : Set X) :=
            not_mem_support_add_point_of_ne hxP hx.2
          have hx' : x ∈ (punctured (D + pointDivisor P) U : Set X) := ⟨hx.1, hxNotSupp'⟩
          have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s.total x :=
            mdifferentiableAt_extendByZero (X := X) (punctured (D + pointDivisor P) U)
              s.toHolo.2 hx'
          have hevent : F =ᶠ[𝓝 x] s.total := by
            filter_upwards [isOpen_compl_singleton.mem_nhds hxP] with y hy
            have hyP : y ≠ P := by simpa using hy
            unfold F
            exact Function.update_of_ne hyP v s.total
          exact hmd.congr_of_eventuallyEq hevent
      let f0 : Holo (X := X) (punctured D U) :=
        ⟨fun x => F (x : X), by
          intro x
          exact MDifferentiableAt.comp (f := Subtype.val) x (g := F)
            (hFmd x.1 x.2) (mdifferentiable_subtype_val (X := X) (punctured D U) x)⟩
      have hloc : ∀ Q : X, Q ∈ U → localExtendsAt D U f0 Q := by
        intro Q hQ
        by_cases hQP : Q = P
        · subst Q
          refine ⟨h, hhAn, ?_⟩
          filter_upwards [hF_chart_full.filter_mono nhdsWithin_le_nhds,
            eventually_symm_mem_punctured (D := D) (U := U) (P := P) hP] with z hzF hzD
          have hread : holoRead (punctured D U) P f0 z =
              F ((extChartAt 𝓘(ℂ) P).symm z) := by
            unfold holoRead
            rw [extendByZero_apply_of_mem hzD]
          simp only [chartExpr]
          rw [hread, hd0]
          simp only [zpow_zero, one_mul]
          exact hzF.symm
        · have hQP' : Q ≠ P := hQP
          obtain ⟨gs, hgsAn, hgsEq⟩ := s.extend Q hQ
          refine ⟨gs, hgsAn, ?_⟩
          filter_upwards [hgsEq,
            eventually_symm_mem_punctured (D := D) (U := U) (P := Q) hQ,
            eventually_symm_ne (P := P) (Q := Q) hQP'] with z hzG hzD hzP
          have hread : holoRead (punctured D U) Q f0 z =
              holoRead (punctured (D + pointDivisor P) U) Q s.toHolo z := by
            unfold holoRead
            rw [extendByZero_apply_of_mem hzD]
            have hFx : F ((extChartAt 𝓘(ℂ) Q).symm z) =
                s.total ((extChartAt 𝓘(ℂ) Q).symm z) := by
              unfold F
              exact Function.update_of_ne hzP v s.total
            change F ((extChartAt 𝓘(ℂ) Q).symm z) =
              extendByZero (punctured (D + pointDivisor P) U) s.toHolo.1
                ((extChartAt 𝓘(ℂ) Q).symm z)
            rw [hFx]
            rfl
          have hDQ : (D + pointDivisor P) Q = D Q := by
            rw [Finsupp.add_apply, pointDivisor_apply_of_ne hQP', add_zero]
          rw [hzG]
          simp only [chartExpr]
          rw [hread, hDQ]
      let s0 : ODSection D U := ODSection.ofExtend f0 hloc
      refine ⟨s0, ?_⟩
      apply ODSection.ext
      apply Subtype.ext
      funext x
      have hx' : (x : X) ∈ (punctured (D + pointDivisor P) U : Set X) := x.2
      have hxP : (x : X) ≠ P := by
        intro hxP
        apply hx'.2
        rw [hxP]
        exact hPnotMem
      have hxSuppD : (x : X) ∉ (D.support : Set X) := by
        intro hxD
        exact hx'.2 (mem_support_add_point_of_ne hxP hxD)
      have hxD : (x : X) ∈ (punctured D U : Set X) := ⟨hx'.1, hxSuppD⟩
      rw [divisorInclSection_toHolo_apply s0 hx']
      rw [ODSection.total_apply_of_mem s0 hxD]
      change f0.1 ⟨x.1, hxD⟩ = s.toHolo.1 x
      change F (x : X) = s.toHolo.1 x
      have hFx : F (x : X) = s.total (x : X) := by
        unfold F
        exact Function.update_of_ne hxP v s.total
      rw [hFx, ODSection.total_apply_of_mem s hx']
    · -- case `D P ≠ 0`: restrict `s` to the smaller punctured domain
      have hle : punctured D U ≤ punctured (D + pointDivisor P) U :=
        punctured_le_add_of_apply_ne_zero D P U hd0
      let f0 : Holo (X := X) (punctured D U) :=
        holoRes (X := X) hle s.toHolo
      have hloc : ∀ Q : X, Q ∈ U → localExtendsAt D U f0 Q := by
        intro Q hQ
        by_cases hQP : Q = P
        · subst Q
          refine ⟨h, hhAn, ?_⟩
          filter_upwards [hspec.2, hhEq,
            eventually_symm_mem_punctured (D := D) (U := U) (P := P) hP,
            self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hzG hzH hzD hzne
          have hzc : z ≠ c := by simpa using hzne
          have hzcd : z - c ≠ 0 := sub_ne_zero.mpr hzc
          have hread0 : holoRead (punctured D U) P f0 z =
              holoRead (punctured (D + pointDivisor P) U) P s.toHolo z := by
            unfold holoRead
            rw [extendByZero_apply_of_mem hzD, extendByZero_apply_of_mem (hle hzD)]
            rfl
          rw [hzH]
          have hzG' : g z = chartExpr (D + pointDivisor P) U s.toHolo P z := by
            simpa [g] using hzG
          rw [hzG']
          simp only [chartExpr]
          rw [hread0]
          have hD'P : (D + pointDivisor P) P = D P + 1 := by
            rw [Finsupp.add_apply, pointDivisor_self]
          rw [hD'P, zpow_add₀ hzcd]
          have hzpow1 : (z - c) ^ (1 : ℤ) = (z - c) := by simp
          rw [hzpow1]
          field_simp [hzcd]
          ring
        · have hQP' : Q ≠ P := hQP
          obtain ⟨gs, hgsAn, hgsEq⟩ := s.extend Q hQ
          refine ⟨gs, hgsAn, ?_⟩
          filter_upwards [hgsEq,
            eventually_symm_mem_punctured (D := D) (U := U) (P := Q) hQ] with z hzG hzD
          have hDQ : (D + pointDivisor P) Q = D Q := by
            rw [Finsupp.add_apply, pointDivisor_apply_of_ne hQP', add_zero]
          have hread0 : holoRead (punctured D U) Q f0 z =
              holoRead (punctured (D + pointDivisor P) U) Q s.toHolo z := by
            unfold holoRead
            rw [extendByZero_apply_of_mem hzD, extendByZero_apply_of_mem (hle hzD)]
            rfl
          rw [hzG]
          simp only [chartExpr]
          rw [hread0, hDQ]
      let s0 : ODSection D U := ODSection.ofExtend f0 hloc
      refine ⟨s0, ?_⟩
      apply ODSection.ext
      apply Subtype.ext
      funext x
      have hx' : (x : X) ∈ (punctured (D + pointDivisor P) U : Set X) := x.2
      rw [divisorInclSection_toHolo_apply s0 hx']
      by_cases hxD : (x : X) ∈ (punctured D U : Set X)
      · rw [ODSection.total_apply_of_mem s0 hxD]
        change f0.1 ⟨x.1, hxD⟩ = s.toHolo.1 x
        rfl
      · -- this can only happen when `D P = -1` and `x = P`; then both sides are `0`
        have hxU : (x : X) ∈ U := hx'.1
        have hxNotSupp' : (x : X) ∉ ((D + pointDivisor P).support : Set X) := hx'.2
        have hxSuppD : (x : X) ∈ (D.support : Set X) := by
          by_contra hxNotD
          exact hxD ⟨hxU, hxNotD⟩
        have hxP : (x : X) = P := by
          by_contra hne
          exact hxNotSupp' (mem_support_add_point_of_ne hne hxSuppD)
        have hPmem' : P ∈ (punctured (D + pointDivisor P) U : Set X) := by
          simpa [hxP] using hx'
        have hnotPunctD : (x : X) ∉ (punctured D U : Set X) := hxD
        rw [ODSection.total_apply_of_not_mem s0 hnotPunctD]
        -- show the value of `s` at `P` is `0` using the vanishing principal part
        have hs_val_zero : s.toHolo.1 ⟨P, hPmem'⟩ = 0 := by
          have hM := analyticAt_holoRead P s.toHolo hPmem'
          have hEqH : g =ᶠ[𝓝[≠] c] holoRead (punctured (D + pointDivisor P) U) P s.toHolo := by
            filter_upwards [hspec.2] with z hz
            change principalPartExtension D P U s hP z =
              holoRead (punctured (D + pointDivisor P) U) P s.toHolo z
            rw [hz]
            simp only [chartExpr]
            -- `(D + P) P = 0` because `D P = -1`
            have hDPneg : (D + pointDivisor P) P = 0 := by
              have hxP' := hxP
              -- from `P ∈ punctured D' U` we have `P ∉ supp D'`
              have hnotSupp : P ∉ ((D + pointDivisor P).support : Set X) := hPmem'.2
              by_contra hne0
              apply hnotSupp
              exact Finsupp.mem_support_iff.mpr hne0
            rw [hDPneg]
            simp
          have hvals := analyticAt_value_eq_of_eventuallyEq_nhdsNE hspec.1 hM hEqH
          have hself := holoRead_self P s.toHolo hPmem'
          rw [← hself]
          exact hvals.symm.trans hgc
        have hxeq : x = ⟨P, hPmem'⟩ := Subtype.ext hxP
        rw [hxeq]
        exact hs_val_zero.symm
  · -- `P ∉ U`: the two punctured opens agree and no condition at `P` is involved
    have hEq := punctured_eq_of_notMem (D := D) (P := P) (U := U) hP
    let f0 : Holo (X := X) (punctured D U) := holoCongr hEq s.toHolo
    have hloc : ∀ Q : X, Q ∈ U → localExtendsAt D U f0 Q := by
      intro Q hQ
      have hQP : Q ≠ P := fun h => hP (h ▸ hQ)
      obtain ⟨gs, hgsAn, hgsEq⟩ := s.extend Q hQ
      refine ⟨gs, hgsAn, ?_⟩
      filter_upwards [hgsEq] with z hzG
      have hread_eq : holoRead (punctured D U) Q f0 =
          holoRead (punctured (D + pointDivisor P) U) Q s.toHolo := by
        funext z
        unfold holoRead
        rw [holoCongr_total hEq s.toHolo]
      have hDQ : (D + pointDivisor P) Q = D Q := by
        rw [Finsupp.add_apply, pointDivisor_apply_of_ne hQP, add_zero]
      rw [hzG]
      simp only [chartExpr]
      rw [hread_eq, hDQ]
    let s0 : ODSection D U := ODSection.ofExtend f0 hloc
    refine ⟨s0, ?_⟩
    apply ODSection.ext
    apply Subtype.ext
    funext x
    have hx' : (x : X) ∈ (punctured (D + pointDivisor P) U : Set X) := x.2
    rw [divisorInclSection_toHolo_apply s0 hx']
    have hxV : (x : X) ∈ (punctured D U : Set X) := by
      rw [hEq]
      exact hx'
    rw [ODSection.total_apply_of_mem s0 hxV]
    change f0.1 ⟨x.1, hxV⟩ = s.toHolo.1 x
    change (holoCongr hEq s.toHolo).1 ⟨x.1, hxV⟩ = s.toHolo.1 x
    rw [holoCongr_apply]

end KernelPreimage

/-! ## The one-point short exact sequence -/

section PointSequence

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

lemma principalPartHom_exact_mid (D : AnalyticDivisor X) (P : X) (U : Opens X) :
    ((divisorInclHom D P).app U).range = ((principalPartHom D P).app U).ker := by
  classical
  apply AddSubgroup.ext
  intro s
  constructor
  · intro hs
    rw [AddMonoidHom.mem_range] at hs
    obtain ⟨s0, rfl⟩ := hs
    rw [AddMonoidHom.mem_ker]
    have hzero := principalPartHom_of_inclusion_eq_zero D P U s0
    exact hzero
  · intro hs
    rw [AddMonoidHom.mem_ker] at hs
    have hker : principalPartValue D P U s = 0 := by
      change ((principalPartHom D P).app U) s = (0 : SkyscraperSection P U) at hs
      exact hs
    obtain ⟨s0, hs0⟩ := exists_preimage_of_principalPartValue_eq_zero D P U s hker
    exact ⟨s0, hs0⟩

end PointSequence


/-! ## The local lift over an isolated chart -/

section Lift

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- **Local lift of a principal part.**  Let `U` be an open set with `P ∈ U`, contained in
the canonical chart source at `P`, and otherwise avoiding `supp (D + P)`.  Then every
prescribed principal part `c ∈ ℂ_P(U)` is realized by a section of `O_X(D + P)` over `U`,
namely the chart expression `c · (z - ψ_P(P))^{-(D(P)+1)}`. -/
theorem exists_lift_of_principalPart (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (hP : P ∈ U)
    (hU_source : ((U : Opens X) : Set X) ⊆ (extChartAt 𝓘(ℂ) P).source)
    (hAvoid : ∀ Q : X, Q ∈ U → Q ≠ P →
      Q ∉ ((D + pointDivisor P).support : Set X))
    (c : SkyscraperSection P U) :
    ∃ s : ODSection (D + pointDivisor P) U,
      ((principalPartHom D P).app U) s = c := by
  classical
  let D' := D + pointDivisor P
  let ψ := extChartAt 𝓘(ℂ) P
  let cP : ℂ := ψ P
  let k : ℤ := D' P
  let c0 : ℂ := c.1
  let hChart : ℂ → ℂ := fun z => c0 * (z - cP) ^ (-k)
  let g : X → ℂ := fun x => hChart (ψ x)
  -- analyticity of `hChart` at `ψ x` for `x ∈ punctured D' U`
  have hChart_an : ∀ x, x ∈ (punctured D' U : Set X) →
      AnalyticAt ℂ hChart (ψ x) := by
    intro x hx
    by_cases hk : k = 0
    · have hconst : hChart = fun _ => c0 := by
        funext z
        simp [hChart, hk]
      rw [hconst]
      exact analyticAt_const
    · have hxP : x ≠ P := by
        intro h
        subst h
        apply hx.2
        exact Finsupp.mem_support_iff.mpr hk
      have hxsrc : x ∈ ψ.source := hU_source hx.1
      have hψ_ne : ψ x - cP ≠ 0 := by
        intro hzero
        have hPsrc : P ∈ ψ.source := mem_extChartAt_source (I := 𝓘(ℂ)) P
        have hxP' : x = P := by
          refine ψ.injOn hxsrc hPsrc ?_
          simpa [cP] using sub_eq_zero.mp hzero
        exact hxP hxP'
      have hlin : AnalyticAt ℂ (fun z : ℂ => z - cP) (ψ x) := analyticAt_sub_const' (ψ x) cP
      have hpow : AnalyticAt ℂ (fun z : ℂ => (z - cP) ^ (-k)) (ψ x) :=
        hlin.zpow hψ_ne
      have hmul : AnalyticAt ℂ (fun z : ℂ => c0 * (z - cP) ^ (-k)) (ψ x) :=
        analyticAt_const.mul hpow
      simpa [hChart] using hmul
  have hg_md : ∀ x, x ∈ (punctured D' U : Set X) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
    intro x hx
    have hxsrc : x ∈ (chartAt ℂ P).source := by
      rw [← extChartAt_source (I := 𝓘(ℂ)) P]
      exact hU_source hx.1
    have hchart_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ x :=
      mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hxsrc
    have hhan : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) hChart (ψ x) :=
      (hChart_an x hx).differentiableAt.mdifferentiableAt
    exact MDifferentiableAt.comp (f := ψ) x (g := hChart) hhan hchart_md
  let fHolo : Holo (X := X) (punctured D' U) :=
    ⟨fun x => g (x : X), by
      intro x
      exact MDifferentiableAt.comp (f := Subtype.val) x (g := g)
        (hg_md x.1 x.2) (mdifferentiable_subtype_val (X := X) (punctured D' U) x)⟩
  -- the extension at `P` is the constant `c0`
  have hConstEq : ∀ᶠ z in 𝓝[≠] cP,
      c0 = chartExpr D' U fHolo P z := by
    have htarget : ∀ᶠ z in 𝓝 cP, z ∈ ψ.target :=
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_target (I := 𝓘(ℂ)) P)
    filter_upwards [eventually_symm_mem_punctured (D := D') (U := U) (P := P) hP,
      htarget.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := cP) (s := ({cP} : Set ℂ)ᶜ)] with z hzPunct hzt hzne
    have hzc : z ≠ cP := by simpa using hzne
    have hzcd : z - cP ≠ 0 := sub_ne_zero.mpr hzc
    have hread : holoRead (punctured D' U) P fHolo z =
        c0 * (z - cP) ^ (-k) := by
      unfold holoRead
      rw [extendByZero_apply_of_mem hzPunct]
      change g (ψ.symm z) = c0 * (z - cP) ^ (-k)
      have hψinv : ψ (ψ.symm z) = z := ψ.right_inv hzt
      simp [g, hChart, hψinv]
    simp only [chartExpr]
    rw [hread]
    have hzpow : (z - cP) ^ k * (z - cP) ^ (-k) = 1 := by
      rw [← zpow_add₀ hzcd, add_neg_cancel, zpow_zero]
    change c0 = (z - cP) ^ k * (c0 * (z - cP) ^ (-k))
    calc c0 = ((z - cP) ^ k * (z - cP) ^ (-k)) * c0 := by rw [hzpow, one_mul]
      _ = (z - cP) ^ k * (c0 * (z - cP) ^ (-k)) := by ring
  have hloc : ∀ Q : X, Q ∈ U → localExtendsAt D' U fHolo Q := by
    intro Q hQ
    by_cases hQP : Q = P
    · subst Q
      exact ⟨fun _ => c0, analyticAt_const, hConstEq⟩
    · have hQnotSupp : Q ∉ (D'.support : Set X) := hAvoid Q hQ hQP
      have hQpunct : Q ∈ (punctured D' U : Set X) := ⟨hQ, hQnotSupp⟩
      let hQread : ℂ → ℂ := holoRead (punctured D' U) Q fHolo
      have hQan : AnalyticAt ℂ hQread (extChartAt 𝓘(ℂ) Q Q) :=
        analyticAt_holoRead Q fHolo hQpunct
      refine ⟨hQread, hQan, ?_⟩
      have hDQ : D' Q = 0 := by
        by_contra hne
        exact hQnotSupp (Finsupp.mem_support_iff.mpr hne)
      filter_upwards with z
      simp only [chartExpr]
      rw [hDQ]
      simp [hQread]
  let s0 : ODSection D' U := ODSection.ofExtend fHolo hloc
  refine ⟨s0, ?_⟩
  apply Subtype.ext
  change (principalPartValue D P U s0).1 = c0
  have hP' : P ∈ U := hP
  rw [principalPartValue_of_mem D P U s0 hP']
  -- the chosen extension for `s0` agrees with the constant `c0` on a punctured neighbourhood
  have hspec := principalPartExtension_spec D P U s0 hP'
  have hConstEq' : ∀ᶠ z in 𝓝[≠] cP,
      c0 = chartExpr D' U s0.toHolo P z := by
    simpa [s0, fHolo] using hConstEq
  have heq : principalPartExtension D P U s0 hP' =ᶠ[𝓝[≠] cP] fun _ => c0 := by
    filter_upwards [hspec.2, hConstEq'] with z hz hzc
    rw [hz, ← hzc]
  have hval := analyticAt_value_eq_of_eventuallyEq_nhdsNE hspec.1 analyticAt_const heq
  exact hval

end Lift


/-! ## The one-point short exact sequence on an isolating cover -/

section ShortExactSequence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

lemma support_add_point_subset_insert [DecidableEq X] (D : AnalyticDivisor X) (P : X) :
    ((D + pointDivisor P).support : Set X) ⊆
      ((D.support ∪ {P} : Finset X) : Set X) := by
  intro Q hQ
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton]
  by_cases hQP : Q = P
  · exact Or.inr hQP
  · exact Or.inl (Finsupp.mem_support_iff.mpr (by
      intro hD0
      apply hQ
      rw [Finsupp.add_apply, pointDivisor_apply_of_ne hQP, hD0, add_zero]))

/-- The one-point sequence `0 → O_X(D) → O_X(D + P) → ℂ_P → 0` is short exact on the
inner cover of any isolating chart-disk cover for a finite set `S` containing `P` and the
support of `D + P`. -/
theorem shortExactOnCover_of_isolating
    (D : AnalyticDivisor X) (P : X)
    (𝒟 : ChartDiskCover X) (S : Finset X) (hP : P ∈ S)
    (idx : S → Fin 𝒟.n)
    (_hidx : Function.Injective idx)
    (hcenter : ∀ Q : S, 𝒟.center (idx Q) = (Q : X))
    (hUdisj : ∀ Q R : S, Q ≠ R →
      Disjoint ((𝒟.U (idx Q) : Opens X) : Set X)
               ((𝒟.U (idx R) : Opens X) : Set X))
    (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
      ∀ Q : S, (Q : X) ∉ ((𝒟.U i : Opens X) : Set X))
    (hSupp : ∀ Q : X, Q ∈ ((D + pointDivisor P).support : Set X) → Q ∈ S) :
    RiemannSurface.SixTerm.ShortExactOnCover 𝒟.innerFiniteCover
      (divisorInclHom D P) (principalPartHom D P) := by
  classical
  have surj_of_not_mem : ∀ (U : Opens X), P ∉ U →
      Function.Surjective ((principalPartHom D P).app U) := by
    intro U hPnot c
    have hc0 : c = 0 := by
      apply Subtype.ext
      exact c.2 hPnot
    refine ⟨0, ?_⟩
    rw [hc0]
    exact map_zero ((principalPartHom D P).app U)
  refine
    { mono := fun U => divisorInclHom_injective D P U
      exact_mid := fun U => principalPartHom_exact_mid D P U
      epi_cover := ?_ }
  intro i
  by_cases hi : i ∈ Set.range idx
  · rcases hi with ⟨Q, rfl⟩
    by_cases hQP : Q = ⟨P, hP⟩
    · -- the chart `idx Q` is the isolated chart at `P`
      let U : Opens X := 𝒟.innerFiniteCover.U (idx Q)
      have hcenterQ : 𝒟.center (idx Q) = P := by
        rw [hcenter Q, hQP]
      have hPmemU : P ∈ U := by
        change P ∈ (𝒟.innerDisk (idx Q) : Set X)
        rw [← hcenterQ]
        exact 𝒟.center_mem_innerDisk (idx Q)
      have hU_source : ((U : Opens X) : Set X) ⊆ (extChartAt 𝓘(ℂ) P).source := by
        change (𝒟.innerDisk (idx Q) : Set X) ⊆ _
        have hsub := 𝒟.inner_subset_chart_source (idx Q)
        rwa [hcenterQ] at hsub
      have hAvoid : ∀ R : X, R ∈ U → R ≠ P →
          R ∉ ((D + pointDivisor P).support : Set X) := by
        intro R hR hRP hRsupp
        have hRinS : R ∈ S := hSupp R hRsupp
        have hRinner : R ∈ (𝒟.innerDisk (idx Q) : Set X) := hR
        have hRouter : R ∈ ((𝒟.U (idx Q) : Opens X) : Set X) :=
          𝒟.inner_subset_outer (idx Q) hRinner
        have hEq : (⟨R, hRinS⟩ : S) = Q :=
          (ChartDiskCover.isolated_outer_inter_S (X := X) hcenter hUdisj Q
            ⟨R, hRinS⟩).mp (by simpa using hRouter)
        have hRval : R = (Q : X) := congrArg Subtype.val hEq
        have hQval : (Q : X) = P := by
          rw [hQP]
        exact hRP (hRval.trans hQval)
      intro c
      obtain ⟨s, hs⟩ := exists_lift_of_principalPart D P U hPmemU hU_source hAvoid c
      exact ⟨s, hs⟩
    · -- a different isolated chart avoids `P`
      have hPnotOuter : P ∉ ((𝒟.U (idx Q) : Opens X) : Set X) := by
        intro hmem
        have hEq : (⟨P, hP⟩ : S) = Q :=
          (ChartDiskCover.isolated_outer_inter_S (X := X) hcenter hUdisj Q
            ⟨P, hP⟩).mp (by simpa using hmem)
        exact hQP hEq.symm
      have hPnotU : P ∉ (𝒟.innerFiniteCover.U (idx Q) : Set X) := by
        intro hmem
        have hmem' : P ∈ (𝒟.innerDisk (idx Q) : Set X) := hmem
        exact hPnotOuter (𝒟.inner_subset_outer (idx Q) hmem')
      exact surj_of_not_mem (𝒟.innerFiniteCover.U (idx Q)) hPnotU
  · have hPnotOuter : P ∉ ((𝒟.U i : Opens X) : Set X) := by
      intro hmem
      exact hnonimage i hi ⟨P, hP⟩ (by simpa using hmem)
    have hPnotU : P ∉ (𝒟.innerFiniteCover.U i : Set X) := by
      intro hmem
      have hmem' : P ∈ (𝒟.innerDisk i : Set X) := hmem
      exact hPnotOuter (𝒟.inner_subset_outer i hmem')
    exact surj_of_not_mem (𝒟.innerFiniteCover.U i) hPnotU

/-- **Existence of an adapted cover for the point sequence.**  On a compact T2 complex
manifold, the analytic point sequence `0 → O_X(D) → O_X(D + P) → ℂ_P → 0` is short exact on
the inner cover of an isolating `ChartDiskCover` adapted to the support of `D`. -/
theorem exists_pointShortExactOnCover
    (D : AnalyticDivisor X) (P : X) :
    ∃ 𝒟 : ChartDiskCover X,
      RiemannSurface.SixTerm.ShortExactOnCover 𝒟.innerFiniteCover
        (divisorInclHom D P) (principalPartHom D P) := by
  classical
  let S : Finset X := D.support ∪ {P}
  have hP : P ∈ S := by simp [S]
  obtain ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, hinner⟩ :=
    exists_isolating (X := X) S
  refine ⟨𝒟, ?_⟩
  exact shortExactOnCover_of_isolating (D := D) (P := P) 𝒟 S hP idx hidx hcenter
    hUdisj hnonimage (by
      intro Q hQ
      simpa [S] using support_add_point_subset_insert D P hQ)

end ShortExactSequence


/-! ## Further order lemmas for `analyticOrd` and the comparison `O_X(0) ≅ O_X` -/

section AnalyticOrdLemmas

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

lemma analyticOrd_congr {f g : X → ℂ} {P : X}
    (h : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
      f ((extChartAt 𝓘(ℂ) P).symm z) = g ((extChartAt 𝓘(ℂ) P).symm z)) :
    analyticOrd f P = analyticOrd g P := by
  unfold analyticOrd
  exact meromorphicOrderAt_congr h

lemma analyticOrd_neg (f : X → ℂ) (P : X) :
    analyticOrd (-f) P = analyticOrd f P := by
  unfold analyticOrd
  have h : (fun z : ℂ => (-f) ((extChartAt 𝓘(ℂ) P).symm z)) =
      - (fun z : ℂ => f ((extChartAt 𝓘(ℂ) P).symm z)) := by
    funext z
    rfl
  rw [h]
  exact (meromorphicOrderAt_neg (𝕜 := ℂ) (E := ℂ)
    (x := extChartAt 𝓘(ℂ) P P)
    (f := fun z : ℂ => f ((extChartAt 𝓘(ℂ) P).symm z))).symm

lemma analyticOrd_add_le {f g : X → ℂ} {P : X}
    (hf : MeromorphicAt (fun z => f ((extChartAt 𝓘(ℂ) P).symm z))
      (extChartAt 𝓘(ℂ) P P))
    (hg : MeromorphicAt (fun z => g ((extChartAt 𝓘(ℂ) P).symm z))
      (extChartAt 𝓘(ℂ) P P)) :
    min (analyticOrd f P) (analyticOrd g P) ≤ analyticOrd (f + g) P := by
  unfold analyticOrd
  have hsum : (fun z : ℂ => (f + g) ((extChartAt 𝓘(ℂ) P).symm z)) =
      (fun z : ℂ => f ((extChartAt 𝓘(ℂ) P).symm z)) +
        (fun z : ℂ => g ((extChartAt 𝓘(ℂ) P).symm z)) := rfl
  rw [hsum]
  exact meromorphicOrderAt_add hf hg

lemma analyticOrd_eq_top_iff {f : X → ℂ} {P : X} :
    analyticOrd f P = ⊤ ↔
      ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
        f ((extChartAt 𝓘(ℂ) P).symm z) = 0 := by
  unfold analyticOrd
  exact meromorphicOrderAt_eq_top_iff

lemma analyticOrd_sectionTotalOf_eq
    (D : AnalyticDivisor X) (U : Opens X)
    (f : Holo (X := X) (punctured D U)) (P : X) :
    analyticOrd (sectionTotalOf D U f) P =
      meromorphicOrderAt (holoRead (punctured D U) P f) (extChartAt 𝓘(ℂ) P P) := rfl

end AnalyticOrdLemmas

section ZeroComparison

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

lemma punctured_zero (U : Opens X) :
    punctured (0 : AnalyticDivisor X) U = U := by
  apply Opens.ext
  ext x
  change (x ∈ (U : Set X) ∧ x ∉ ((0 : AnalyticDivisor X).support : Set X)) ↔
    x ∈ (U : Set X)
  simp

@[simp] lemma holoCongr_refl_cancel {V W : Opens X} (h : V = W) (f : Holo (X := X) W) :
    holoCongr h.symm (holoCongr h f) = f := by
  cases h
  rfl

@[simp] lemma holoCongr_cancel {V W : Opens X} (h : V = W) (f : Holo (X := X) V) :
    holoCongr h (holoCongr h.symm f) = f := by
  cases h
  rfl

@[simp] lemma holoCongr_add {V W : Opens X} (h : V = W)
    (f g : Holo (X := X) W) :
    holoCongr h (f + g) = holoCongr h f + holoCongr h g := by
  cases h
  rfl

/-- `O_X(0)` is additively identified with the holomorphic sheaf `O_X` (sections over any
open set `U`), since the support of the zero divisor is empty. -/
noncomputable def zeroSectionEquiv (U : Opens X) :
    ODSection (0 : AnalyticDivisor X) U ≃+ Holo (X := X) U where
  toFun s := holoCongr (punctured_zero U).symm s.toHolo
  invFun f :=
    ODSection.ofExtend (holoCongr (punctured_zero U) f) (by
      intro P hP
      have hPmem : P ∈ (punctured (0 : AnalyticDivisor X) U : Set X) := by
        rw [punctured_zero U]
        exact hP
      refine ⟨holoRead (punctured (0 : AnalyticDivisor X) U) P
          (holoCongr (punctured_zero U) f),
        analyticAt_holoRead P _ hPmem, ?_⟩
      filter_upwards with z
      simp [chartExpr])
  left_inv s := by
    apply ODSection.ext
    change holoCongr (punctured_zero U) (holoCongr (punctured_zero U).symm s.toHolo) =
      s.toHolo
    exact holoCongr_cancel (punctured_zero U) s.toHolo
  right_inv f := by
    apply Subtype.ext
    funext x
    change (holoCongr (punctured_zero U).symm
      (holoCongr (punctured_zero U) f)).1 x = f.1 x
    rw [holoCongr_refl_cancel]
  map_add' s t := by
    apply Subtype.ext
    funext x
    rw [show (s + t).toHolo = s.toHolo + t.toHolo from rfl,
      holoCongr_add]

@[simp] lemma zeroSectionEquiv_apply (U : Opens X)
    (s : ODSection (0 : AnalyticDivisor X) U) :
    zeroSectionEquiv U s = holoCongr (punctured_zero U).symm s.toHolo := rfl

end ZeroComparison



/-! ## Multi-point skyscraper sheaves and the multi-point principal-part map -/

section MultiPoint

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Transport a section of `O_X(D₁)` to `O_X(D₂)` along an equality of divisors. -/
noncomputable def ODSection.cast {D₁ D₂ : AnalyticDivisor X} (h : D₁ = D₂) {U : Opens X}
    (s : ODSection D₁ U) : ODSection D₂ U := by
  subst h
  exact s

@[simp] lemma ODSection.total_cast {D₁ D₂ : AnalyticDivisor X} (h : D₁ = D₂)
    {U : Opens X} (s : ODSection D₁ U) :
    (ODSection.cast h s).total = s.total := by
  cases h
  rfl

@[simp] lemma ODSection.total_cast_apply {D₁ D₂ : AnalyticDivisor X} (h : D₁ = D₂)
    {U : Opens X} (s : ODSection D₁ U) (x : X) :
    (ODSection.cast h s).total x = s.total x := by
  rw [ODSection.total_cast]

lemma ODSection.cast_injective {D₁ D₂ : AnalyticDivisor X} (h : D₁ = D₂) {U : Opens X} :
    Function.Injective (fun s : ODSection D₁ U => ODSection.cast h s) := by
  cases h
  intro s t hst
  exact hst

@[simp] lemma ODSection.cast_symm_cast {D₁ D₂ : AnalyticDivisor X} (h : D₁ = D₂)
    {U : Opens X} (s : ODSection D₁ U) :
    ODSection.cast h.symm (ODSection.cast h s) = s := by
  cases h
  rfl

/-- The chosen analytic extension at `P` of the chart expression of a section of `O_X(E)`. -/
noncomputable def principalPartExtensionAt (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection E U) (hP : P ∈ U) : ℂ → ℂ :=
  Classical.choose (s.extend P hP)

lemma principalPartExtensionAt_spec (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection E U) (hP : P ∈ U) :
    AnalyticAt ℂ (principalPartExtensionAt E P U s hP) (extChartAt 𝓘(ℂ) P P) ∧
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
      principalPartExtensionAt E P U s hP z =
        chartExpr E U s.toHolo P z :=
  Classical.choose_spec (s.extend P hP)

/-- The principal-part value at `P` of a section of `O_X(E)` for an arbitrary divisor `E`:
the value at the chart centre of an analytic extension of the chart expression
`(z - ψ_P(P))^{E(P)} f(ψ_P⁻¹ z)`.  It is `0` over opens not containing `P`. -/
noncomputable def principalPartValueAt (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection E U) : SkyscraperSection P U := by
  classical
  exact if hP : P ∈ U then
    ⟨principalPartExtensionAt E P U s hP (extChartAt 𝓘(ℂ) P P),
      fun hnot => (hnot hP).elim⟩
  else 0

lemma principalPartValueAt_of_mem (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection E U) (hP : P ∈ U) :
    (principalPartValueAt E P U s).1 =
      principalPartExtensionAt E P U s hP (extChartAt 𝓘(ℂ) P P) := by
  classical
  simp [principalPartValueAt, hP]

lemma principalPartValueAt_of_not_mem (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection E U) (hP : P ∉ U) :
    principalPartValueAt E P U s = 0 := by
  classical
  simp [principalPartValueAt, hP]

/-- The generic point principal-part value agrees with the one-point map on
`O_X(D + P)`. -/
lemma principalPartValueAt_add_pointDivisor (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (s : ODSection (D + pointDivisor P) U) :
    principalPartValueAt (D + pointDivisor P) P U s = principalPartValue D P U s := by
  classical
  unfold principalPartValueAt principalPartValue principalPartExtensionAt principalPartExtension
  rfl

lemma principalPartValueAt_zero (E : AnalyticDivisor X) (P : X) (U : Opens X) :
    principalPartValueAt E P U (0 : ODSection E U) = 0 := by
  classical
  apply Subtype.ext
  by_cases hP : P ∈ U
  · rw [principalPartValueAt_of_mem E P U 0 hP]
    have hspec := principalPartExtensionAt_spec E P U (0 : ODSection E U) hP
    have heq : principalPartExtensionAt E P U 0 hP =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
        (0 : ℂ → ℂ) := by
      change ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
        principalPartExtensionAt E P U 0 hP z = (0 : ℂ → ℂ) z
      filter_upwards [hspec.2] with z hz
      rw [hz]
      simp [chartExpr, holoRead_zero]
    have hval := analyticAt_value_eq_of_eventuallyEq_nhdsNE hspec.1 analyticAt_const heq
    exact hval
  · rw [principalPartValueAt_of_not_mem E P U 0 hP]

lemma principalPartValueAt_add (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (s t : ODSection E U) :
    principalPartValueAt E P U (s + t) =
      principalPartValueAt E P U s + principalPartValueAt E P U t := by
  classical
  apply Subtype.ext
  by_cases hP : P ∈ U
  · change (principalPartValueAt E P U (s + t)).1 =
      (principalPartValueAt E P U s).1 + (principalPartValueAt E P U t).1
    rw [principalPartValueAt_of_mem E P U (s + t) hP,
      principalPartValueAt_of_mem E P U s hP,
      principalPartValueAt_of_mem E P U t hP]
    have hs := principalPartExtensionAt_spec E P U s hP
    have ht := principalPartExtensionAt_spec E P U t hP
    have hst := principalPartExtensionAt_spec E P U (s + t) hP
    have hgs : AnalyticAt ℂ
        (fun z => principalPartExtensionAt E P U s hP z +
          principalPartExtensionAt E P U t hP z)
        (extChartAt 𝓘(ℂ) P P) := hs.1.add ht.1
    have heq : principalPartExtensionAt E P U (s + t) hP =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
        fun z => principalPartExtensionAt E P U s hP z +
          principalPartExtensionAt E P U t hP z := by
      filter_upwards [hst.2, hs.2, ht.2] with z hzST hzS hzT
      rw [hzST, hzS, hzT]
      simp only [chartExpr]
      have hread : holoRead (punctured E U) P (s + t).toHolo z =
          holoRead (punctured E U) P s.toHolo z +
            holoRead (punctured E U) P t.toHolo z := by
        simpa using congrFun (holoRead_add (punctured E U) P s.toHolo t.toHolo) z
      rw [hread]
      ring
    have huniq := analyticAt_value_eq_of_eventuallyEq_nhdsNE hst.1 hgs heq
    simpa [Pi.add_apply] using huniq
  · rw [principalPartValueAt_of_not_mem E P U (s + t) hP,
      principalPartValueAt_of_not_mem E P U s hP,
      principalPartValueAt_of_not_mem E P U t hP]
    simp

lemma principalPartValueAt_restrict (E : AnalyticDivisor X) (P : X) {U V : Opens X}
    (h : V ≤ U) (s : ODSection E U) :
    principalPartValueAt E P V (s.restrict h) =
      skyscraperRes P h (principalPartValueAt E P U s) := by
  classical
  apply Subtype.ext
  by_cases hP : P ∈ V
  · have hPU : P ∈ U := h hP
    have hsr := principalPartExtensionAt_spec E P V (s.restrict h) hP
    have hs := principalPartExtensionAt_spec E P U s hPU
    have hresval : (skyscraperRes P h (principalPartValueAt E P U s)).1 =
        (principalPartValueAt E P U s).1 := by
      simp [skyscraperRes, skyscraperResFun, hP]
    rw [hresval,
      principalPartValueAt_of_mem E P V (s.restrict h) hP,
      principalPartValueAt_of_mem E P U s hPU]
    apply analyticAt_value_eq_of_eventuallyEq_nhdsNE hsr.1 hs.1
    filter_upwards [hsr.2, hs.2,
      eventually_symm_mem_punctured (D := E) (U := V) (P := P) hP] with z hzSR hzS hzV
    rw [hzSR, hzS]
    have hread : holoRead (punctured E V) P (s.restrict h).toHolo z =
        holoRead (punctured E U) P s.toHolo z := by
      unfold holoRead ODSection.restrict holoRes
      rw [extendByZero_apply_of_mem hzV,
        extendByZero_apply_of_mem (punctured_mono (D := E) h hzV)]
      rfl
    simp only [chartExpr, hread]
  · have hres0 : (skyscraperRes P h (principalPartValueAt E P U s)).1 = 0 := by
      simp [skyscraperRes, skyscraperResFun, hP]
    rw [hres0, principalPartValueAt_of_not_mem E P V (s.restrict h) hP]
    rfl

/-- The generic point principal-part sheaf morphism `O_X(E) → ℂ_P`. -/
noncomputable def principalPartHomAt (E : AnalyticDivisor X) (P : X) :
    RiemannSurface.SixTerm.SheafHom (analyticODSheaf E) (skyscraperSheaf P) where
  app U : ODSection E U →+ SkyscraperSection P U :=
    { toFun := principalPartValueAt E P U
      map_zero' := principalPartValueAt_zero E P U
      map_add' := principalPartValueAt_add E P U }
  naturality := by
    intro U V h s
    exact principalPartValueAt_restrict E P h s

/-- Sections of the multi-point skyscraper sheaf over `S : Finset X`: a pointwise product of
the single-point skyscraper sections. -/
abbrev MultiSkyscraperSection (S : Finset X) (U : Opens X) : Type :=
  ∀ P : S, SkyscraperSection (P : X) U

noncomputable def multiSkyscraperResFun (S : Finset X) {U V : Opens X} (h : V ≤ U)
    (s : MultiSkyscraperSection S U) : MultiSkyscraperSection S V :=
  fun P => skyscraperResFun (P : X) h (s P)

noncomputable def multiSkyscraperRes (S : Finset X) {U V : Opens X} (h : V ≤ U) :
    MultiSkyscraperSection S U →+ MultiSkyscraperSection S V where
  toFun := multiSkyscraperResFun S h
  map_zero' := by
    funext P
    exact map_zero (skyscraperRes (P : X) h)
  map_add' a b := by
    funext P
    exact map_add (skyscraperRes (P : X) h) (a P) (b P)

/-- The finite-product (equivalently finite-direct-sum) skyscraper sheaf `ℂ_S` for a finite
set `S` of points of an arbitrary topological space. -/
noncomputable def multiSkyscraperSheaf (S : Finset X) : AbSheaf X where
  sections U := MultiSkyscraperSection S U
  addCommGroup U := inferInstance
  res h := multiSkyscraperRes S h
  res_id := by
    intro U s
    funext P
    apply Subtype.ext
    classical
    change (skyscraperResFun (P : X) (le_rfl : U ≤ U) (s P)).1 = (s P).1
    unfold skyscraperResFun
    by_cases hP : (P : X) ∈ U
    · simp [hP]
    · have hs0 : (s P).1 = 0 := (s P).2 hP
      simp [hP, hs0]
  res_comp := by
    intro U V W hWV hVU s
    funext P
    apply Subtype.ext
    classical
    change (skyscraperResFun (P : X) hWV
        (skyscraperResFun (P : X) hVU (s P))).1 =
      (skyscraperResFun (P : X) (hWV.trans hVU) (s P)).1
    unfold skyscraperResFun
    by_cases hW : (P : X) ∈ W
    · have hV : (P : X) ∈ V := hWV hW
      simp [hW, hV]
    · simp [hW]
  locality := by
    intro U ι' V hU s t h
    funext P
    exact skyscraperSections_locality (P : X) V hU (s P) (t P)
      (fun i => by
        have hi := congrFun (h i) P
        simpa [multiSkyscraperRes, multiSkyscraperResFun, skyscraperRes] using hi)
  gluing := by
    intro U ι' V hU s hcompat
    have hpoint : ∀ P : S, ∃ t : SkyscraperSection (P : X) U,
        ∀ i, skyscraperRes (P : X) (hU ▸ le_iSup V i) t = s i P := by
      intro P
      exact skyscraperSections_gluing (P : X) V hU (fun i => s i P)
        (fun i j => by
          have hij := congrFun (hcompat i j) P
          simpa [multiSkyscraperRes, multiSkyscraperResFun, skyscraperRes] using hij)
    choose t ht using hpoint
    refine ⟨t, ?_⟩
    intro i
    funext P
    exact ht P i

@[simp] lemma multiSkyscraperSheaf_res (S : Finset X) {U V : Opens X} (h : V ≤ U)
    (s : MultiSkyscraperSection S U) :
    ((multiSkyscraperSheaf S).res h) s = multiSkyscraperRes S h s := rfl

end MultiPoint


section MultiPointInclusion

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- A point `x ∈ punctured (D + ∑ S) U` that is not in `S` already lies in
`punctured D U`. -/
lemma mem_punctured_of_mem_punctured_add_sumPointDivisor_of_not_mem
    (D : AnalyticDivisor X) (S : Finset X) {U : Opens X} {x : X}
    (hx : x ∈ (punctured (D + sumPointDivisor S) U : Set X)) (hxS : x ∉ S) :
    x ∈ (punctured D U : Set X) := by
  classical
  refine ⟨hx.1, ?_⟩
  intro hxD
  apply hx.2
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hxD ⊢
  rw [Finsupp.add_apply, sumPointDivisor_apply, ite_eq_right hxS, add_zero]
  exact hxD

/-- Near the chart centre of `P`, the chart coordinate of `P` avoids the image of a finite
set `S`. -/
lemma eventually_symm_not_mem_finset (P : X) (S : Finset X) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) P P),
      (extChartAt 𝓘(ℂ) P).symm z ∉ S := by
  classical
  let ψ := extChartAt 𝓘(ℂ) P
  let c := ψ P
  let F : Set ℂ := ψ '' (S : Set X)
  have hFfin : F.Finite := (S.finite_toSet).image ψ
  have hclosed : IsClosed (F \ {c}) := (hFfin.sdiff).isClosed
  have hnotF : ∀ᶠ z in 𝓝[≠] c, z ∉ F := by
    have hmem : ∀ᶠ z in 𝓝 c, z ∉ F \ {c} :=
      hclosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz hzne
    intro hzF
    apply hz
    refine ⟨hzF, ?_⟩
    simpa using hzne
  have htarget : ∀ᶠ z in 𝓝 c, z ∈ ψ.target :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds (by simp [ψ, c])
  filter_upwards [hnotF, htarget.filter_mono nhdsWithin_le_nhds] with z hzF hzt
  intro hxS
  apply hzF
  exact ⟨ψ.symm z, hxS, ψ.right_inv hzt⟩

/-- The inclusion `O_X(D) → O_X(D + ∑ P ∈ S, P)` on a fixed open set, obtained by the
identity on the underlying total functions. -/
noncomputable def divisorInclFinsetSection (D : AnalyticDivisor X) (S : Finset X)
    (U : Opens X) (s : ODSection D U) : ODSection (D + sumPointDivisor S) U := by
  classical
  let E : AnalyticDivisor X := D + sumPointDivisor S
  let fHolo : Holo (X := X) (punctured E U) :=
    ⟨fun x => s.total (x : X), by
      intro x
      by_cases hx : (x : X) ∈ (D.support : Set X)
      · have hxU : (x : X) ∈ U := x.2.1
        have hxNotE : (x : X) ∉ ((E.support : Set X)) := x.2.2
        have hE0 : E (x : X) = 0 := by
          by_contra hne
          exact hxNotE (Finsupp.mem_support_iff.mpr hne)
        have hDx : D (x : X) = -1 := by
          have hDne : D (x : X) ≠ 0 := Finsupp.mem_support_iff.mp hx
          simp only [E, Finsupp.add_apply, sumPointDivisor_apply] at hE0
          by_cases hxS : (x : X) ∈ S
          · simp only [ite_eq_left hxS] at hE0
            omega
          · simp only [ite_eq_right hxS, add_zero] at hE0
            exact (hDne hE0).elim
        have hnotMem : (x : X) ∉ ((D + pointDivisor (x : X)).support : Set X) := by
          rw [Finset.mem_coe, Finsupp.mem_support_iff]
          rw [Finsupp.add_apply, pointDivisor_self, hDx]
          norm_num
        have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s.total (x : X) :=
          mdifferentiableAt_total_of_section_of_notMem_add_support (D := D) (U := U)
            s hxU hnotMem
        exact MDifferentiableAt.comp (f := Subtype.val) x (g := s.total) hmd
          (mdifferentiable_subtype_val (X := X) (punctured E U) x)
      · have hxmem : (x : X) ∈ (punctured D U : Set X) := ⟨x.2.1, hx⟩
        have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s.total (x : X) :=
          mdifferentiableAt_extendByZero (X := X) (punctured D U) s.toHolo.2 hxmem
        exact MDifferentiableAt.comp (f := Subtype.val) x (g := s.total) hmd
          (mdifferentiable_subtype_val (X := X) (punctured E U) x)⟩
  refine ODSection.ofExtend fHolo ?_
  intro Q hQ
  obtain ⟨g, hgAn, hgEq⟩ := s.extend Q hQ
  let ψ := extChartAt 𝓘(ℂ) Q
  let c := ψ Q
  by_cases hQS : Q ∈ S
  · let g' : ℂ → ℂ := fun z => (z - c) * g z
    refine ⟨g', analyticAt_mul_sub_of_analyticAt hgAn, ?_⟩
    filter_upwards [hgEq, eventually_symm_mem_punctured (D := E) (U := U) (P := Q) hQ,
      eventually_symm_not_mem_finset Q S,
      self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz hzPunct hzS hzne
    have hzc : z ≠ c := by simpa using hzne
    have hzcD : z - c ≠ 0 := sub_ne_zero.mpr hzc
    have hxE : ψ.symm z ∈ (punctured E U : Set X) := hzPunct
    have hxD : ψ.symm z ∈ (punctured D U : Set X) :=
      mem_punctured_of_mem_punctured_add_sumPointDivisor_of_not_mem D S hxE hzS
    have hreadT : holoRead (punctured E U) Q fHolo z = s.total (ψ.symm z) := by
      unfold holoRead
      rw [extendByZero_apply_of_mem hzPunct]
    have hreadS : holoRead (punctured D U) Q s.toHolo z = s.total (ψ.symm z) := rfl
    have hEQ : E Q = D Q + 1 := by
      dsimp [E]
      rw [sumPointDivisor_apply, ite_eq_left hQS]
    rw [show g' z = (z - c) * g z from rfl, hz]
    simp only [chartExpr]
    rw [hreadS, hreadT, hEQ, zpow_add₀ hzcD]
    have hzpow1 : (z - c) ^ (1 : ℤ) = (z - c) := by simp
    rw [hzpow1]
    ring
  · refine ⟨g, hgAn, ?_⟩
    filter_upwards [hgEq, eventually_symm_mem_punctured (D := E) (U := U) (P := Q) hQ,
      eventually_symm_not_mem_finset Q S] with z hz hzPunct hzS
    have hxD : ψ.symm z ∈ (punctured D U : Set X) :=
      mem_punctured_of_mem_punctured_add_sumPointDivisor_of_not_mem D S hzPunct hzS
    have hreadT : holoRead (punctured E U) Q fHolo z = s.total (ψ.symm z) := by
      unfold holoRead
      rw [extendByZero_apply_of_mem hzPunct]
    have hreadS : holoRead (punctured D U) Q s.toHolo z = s.total (ψ.symm z) := rfl
    have hEQ : E Q = D Q := by
      dsimp [E]
      rw [sumPointDivisor_apply, ite_eq_right hQS, add_zero]
    simp only [chartExpr] at hz ⊢
    rw [hreadS] at hz
    rw [hEQ, hreadT]
    exact hz

@[simp] lemma divisorInclFinsetSection_total_of_mem (D : AnalyticDivisor X) (S : Finset X)
    {U : Opens X} (s : ODSection D U) {x : X}
    (hx : x ∈ (punctured (D + sumPointDivisor S) U : Set X)) :
    (divisorInclFinsetSection D S U s).total x = s.total x := by
  have hval : (divisorInclFinsetSection D S U s).toHolo.1 ⟨x, hx⟩ = s.total x := by
    unfold divisorInclFinsetSection
    rfl
  unfold ODSection.total
  rw [extendByZero_apply_of_mem hx, hval]
  rfl

lemma divisorInclFinsetSection_add (D : AnalyticDivisor X) (S : Finset X) (U : Opens X)
    (s t : ODSection D U) :
    divisorInclFinsetSection D S U (s + t) =
      divisorInclFinsetSection D S U s + divisorInclFinsetSection D S U t := by
  apply ODSection.ext
  apply Subtype.ext
  funext x
  change (s + t).total x = s.total x + t.total x
  exact ODSection.total_add s t x

lemma divisorInclFinsetSection_zero (D : AnalyticDivisor X) (S : Finset X) (U : Opens X) :
    divisorInclFinsetSection D S U 0 = 0 := by
  apply ODSection.ext
  apply Subtype.ext
  funext x
  change (0 : ODSection D U).total x = (0 : ℂ)
  simp [ODSection.total_zero]

lemma divisorInclFinsetSection_restrict (D : AnalyticDivisor X) (S : Finset X)
    {U V : Opens X} (h : V ≤ U) (s : ODSection D U) :
    divisorInclFinsetSection D S V (s.restrict h) =
      (divisorInclFinsetSection D S U s).restrict h := by
  apply ODSection.ext
  apply Subtype.ext
  funext x
  have hxV : (x : X) ∈ (punctured (D + sumPointDivisor S) V : Set X) := x.2
  have hxU : (x : X) ∈ (punctured (D + sumPointDivisor S) U : Set X) :=
    punctured_mono (D := D + sumPointDivisor S) h hxV
  have hL : (divisorInclFinsetSection D S V (s.restrict h)).toHolo.1 x =
      (s.restrict h).total (x : X) := by
    rw [← ODSection.total_apply_of_mem (divisorInclFinsetSection D S V (s.restrict h)) hxV]
    exact divisorInclFinsetSection_total_of_mem D S (s.restrict h) hxV
  have hR : ((divisorInclFinsetSection D S U s).restrict h).toHolo.1 x =
      (divisorInclFinsetSection D S U s).total (x : X) := by
    rw [← ODSection.total_apply_of_mem ((divisorInclFinsetSection D S U s).restrict h) hxV]
    exact ODSection.total_restrict_apply_of_mem (D := D + sumPointDivisor S) h
      (divisorInclFinsetSection D S U s) hxV
  rw [hL, hR, divisorInclFinsetSection_total_of_mem D S s hxU]
  by_cases hxD : (x : X) ∈ (punctured D V : Set X)
  · exact ODSection.total_restrict_apply_of_mem h s hxD
  · have hxSupp : (x : X) ∈ (D.support : Set X) := by
      by_contra hxNotSupp
      exact hxD ⟨hxV.1, hxNotSupp⟩
    rw [ODSection.total_apply_of_not_mem (s.restrict h) hxD]
    have hxNotU : (x : X) ∉ (punctured D U : Set X) := by
      intro hxU'
      exact hxD ⟨hxV.1, hxU'.2⟩
    rw [ODSection.total_apply_of_not_mem s hxNotU]

/-- The multi-point inclusion sheaf morphism
`O_X(D) → O_X(D + ∑ P ∈ S, P)`. -/
noncomputable def divisorInclFinsetHom (D : AnalyticDivisor X) (S : Finset X) :
    RiemannSurface.SixTerm.SheafHom (analyticODSheaf D)
      (analyticODSheaf (D + sumPointDivisor S)) where
  app U : ODSection D U →+ ODSection (D + sumPointDivisor S) U :=
    { toFun := divisorInclFinsetSection D S U
      map_zero' := divisorInclFinsetSection_zero D S U
      map_add' := divisorInclFinsetSection_add D S U }
  naturality := by
    intro U V h s
    exact divisorInclFinsetSection_restrict D S h s

end MultiPointInclusion


section MultiPointKernel

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

@[simp] lemma principalPartValueAt_cast {D₁ D₂ : AnalyticDivisor X} (h : D₁ = D₂)
    (P : X) (U : Opens X) (s : ODSection D₁ U) :
    principalPartValueAt D₂ P U (ODSection.cast h s) = principalPartValueAt D₁ P U s := by
  cases h
  rfl

/-- The chart readings of a section and of its inclusion into `O_X(D + P)` agree at any
point of the target punctured domain. -/
lemma holoRead_divisorInclSection_eq (D : AnalyticDivisor X) (P Q : X) (U : Opens X)
    (s : ODSection D U) {z : ℂ}
    (hz : (extChartAt 𝓘(ℂ) Q).symm z ∈
      (punctured (D + pointDivisor P) U : Set X)) :
    holoRead (punctured (D + pointDivisor P) U) Q
        (divisorInclSection D P U s).toHolo z =
      holoRead (punctured D U) Q s.toHolo z := by
  classical
  let x := (extChartAt 𝓘(ℂ) Q).symm z
  unfold holoRead
  rw [extendByZero_apply_of_mem hz,
    ← ODSection.total_apply_of_mem (divisorInclSection D P U s) (x := x) hz]
  rw [divisorInclSection_apply_total_of_mem s hz]
  by_cases hxD : x ∈ (punctured D U : Set X)
  · rw [extendByZero_apply_of_mem hxD, ← ODSection.total_apply_of_mem s (x := x) hxD]
  · rw [extendByZero_apply_of_not_mem hxD,
      ← ODSection.total_apply_of_not_mem s (x := x) hxD]

/-- The generic principal-part value at a point `Q ≠ P` is unaffected by the inclusion
`O_X(D) → O_X(D + P)`. -/
lemma principalPartValueAt_divisorInclSection_of_ne (D : AnalyticDivisor X) (P Q : X)
    (U : Opens X) (s : ODSection D U) (hQP : Q ≠ P) :
    principalPartValueAt (D + pointDivisor P) Q U (divisorInclSection D P U s) =
      principalPartValueAt D Q U s := by
  classical
  apply Subtype.ext
  by_cases hQ : Q ∈ U
  · have hs := principalPartExtensionAt_spec D Q U s hQ
    have ht := principalPartExtensionAt_spec (D + pointDivisor P) Q U
      (divisorInclSection D P U s) hQ
    rw [principalPartValueAt_of_mem (D + pointDivisor P) Q U _ hQ,
      principalPartValueAt_of_mem D Q U _ hQ]
    apply analyticAt_value_eq_of_eventuallyEq_nhdsNE ht.1 hs.1
    filter_upwards [ht.2, hs.2,
      eventually_symm_mem_punctured (D := D + pointDivisor P) (U := U) (P := Q) hQ]
      with z hzT hzS hzPunct
    rw [hzT, hzS]
    simp only [chartExpr]
    have hDQ : (D + pointDivisor P) Q = D Q := by
      rw [Finsupp.add_apply, pointDivisor_apply_of_ne hQP, add_zero]
    rw [hDQ, holoRead_divisorInclSection_eq D P Q U s hzPunct]
  · rw [principalPartValueAt_of_not_mem (D + pointDivisor P) Q U _ hQ,
      principalPartValueAt_of_not_mem D Q U _ hQ]

lemma apply_add_sumPointDivisor_of_mem (D : AnalyticDivisor X) (S : Finset X) {x : X}
    (hx : x ∈ S) :
    (D + sumPointDivisor S) x = D x + 1 := by
  classical
  rw [Finsupp.add_apply, sumPointDivisor_apply, ite_eq_left hx]

lemma apply_add_sumPointDivisor_of_not_mem (D : AnalyticDivisor X) (S : Finset X) {x : X}
    (hx : x ∉ S) :
    (D + sumPointDivisor S) x = D x := by
  classical
  rw [Finsupp.add_apply, sumPointDivisor_apply, ite_eq_right hx, add_zero]

lemma add_sumPointDivisor_insert (D : AnalyticDivisor X) [DecidableEq X] {P : X} {T : Finset X}
    (hP : P ∉ T) :
    (D + sumPointDivisor T) + pointDivisor P = D + sumPointDivisor (insert P T) := by
  unfold sumPointDivisor
  rw [Finset.sum_insert hP]
  abel

/-- The multi-point inclusion is compatible with inserting a point into the finite
sum. -/
lemma divisorInclFinsetSection_insert (D : AnalyticDivisor X) [DecidableEq X] {P : X} {T : Finset X}
    (hP : P ∉ T) (U : Opens X) (s : ODSection D U) :
    divisorInclFinsetSection D (insert P T) U s =
      ODSection.cast (add_sumPointDivisor_insert D hP)
        (divisorInclSection (D + sumPointDivisor T) P U
          (divisorInclFinsetSection D T U s)) := by
  classical
  let DT : AnalyticDivisor X := D + sumPointDivisor T
  let E : AnalyticDivisor X := D + sumPointDivisor (insert P T)
  let hE : DT + pointDivisor P = E := add_sumPointDivisor_insert D hP
  let inclT : ODSection DT U := divisorInclFinsetSection D T U s
  let t : ODSection (DT + pointDivisor P) U := divisorInclSection DT P U inclT
  apply ODSection.ext
  apply Subtype.ext
  funext x
  have hxE : (x : X) ∈ (punctured E U : Set X) := x.2
  have hL : (divisorInclFinsetSection D (insert P T) U s).toHolo.1 x =
      s.total (x : X) := by
    rw [← ODSection.total_apply_of_mem (divisorInclFinsetSection D (insert P T) U s) hxE]
    exact divisorInclFinsetSection_total_of_mem D (insert P T) s hxE
  have hR : (ODSection.cast hE t).toHolo.1 x = t.total (x : X) := by
    rw [← ODSection.total_apply_of_mem (ODSection.cast hE t) hxE,
      ODSection.total_cast_apply]
  rw [hL, hR]
  have hx' : (x : X) ∈ (punctured (DT + pointDivisor P) U : Set X) := by
    rw [hE]
    exact hxE
  have ht : t.total (x : X) = inclT.total (x : X) :=
    divisorInclSection_apply_total_of_mem (D := DT) (P := P) (U := U) inclT hx'
  rw [ht]
  by_cases hxDT : (x : X) ∈ (punctured DT U : Set X)
  · rw [divisorInclFinsetSection_total_of_mem D T s hxDT]
  · rw [ODSection.total_apply_of_not_mem inclT hxDT]
    have hxU : (x : X) ∈ U := hxE.1
    have hxNotE : (x : X) ∉ (E.support : Set X) := hxE.2
    have hxSuppDT : (x : X) ∈ (DT.support : Set X) := by
      by_contra hnot
      exact hxDT ⟨hxU, hnot⟩
    have hxP : (x : X) = P := by
      by_contra hne
      apply hxNotE
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hxSuppDT ⊢
      rw [← hE, Finsupp.add_apply, pointDivisor_apply_of_ne hne, add_zero]
      exact hxSuppDT
    have hEzero : E (x : X) = 0 := by
      by_contra hne
      exact hxNotE (Finsupp.mem_support_iff.mpr hne)
    have hxS : (x : X) ∈ insert P T := by
      rw [hxP]
      exact Finset.mem_insert_self P T
    have hEP : E (x : X) = D (x : X) + 1 := by
      dsimp [E]
      exact apply_add_sumPointDivisor_of_mem D (insert P T) hxS
    have hDval : D (x : X) = -1 := by
      rw [hEP] at hEzero
      omega
    have hxNotD : (x : X) ∉ (punctured D U : Set X) := by
      intro hxD
      exact hxD.2 (Finsupp.mem_support_iff.mpr (by rw [hDval]; norm_num))
    rw [ODSection.total_apply_of_not_mem s hxNotD]

end MultiPointKernel


section MultiPointSequence

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- The multi-point principal-part sheaf morphism
`O_X(D + ∑ P ∈ S, P) → ∏ P ∈ S, ℂ_P`. -/
noncomputable def multiPrincipalPartHom (D : AnalyticDivisor X) (S : Finset X) :
    RiemannSurface.SixTerm.SheafHom
      (analyticODSheaf (D + sumPointDivisor S)) (multiSkyscraperSheaf S) where
  app U : ODSection (D + sumPointDivisor S) U →+ MultiSkyscraperSection S U :=
    { toFun := fun s P => principalPartValueAt (D + sumPointDivisor S) (P : X) U s
      map_zero' := by
        funext P
        exact principalPartValueAt_zero (D + sumPointDivisor S) (P : X) U
      map_add' := by
        intro s t
        funext P
        exact principalPartValueAt_add (D + sumPointDivisor S) (P : X) U s t }
  naturality := by
    intro U V h s
    funext P
    exact principalPartValueAt_restrict (D + sumPointDivisor S) (P : X) h s

/-- The principal-part value at `P ∈ S` of a multi-point inclusion vanishes. -/
lemma principalPartValueAt_divisorInclFinsetSection_eq_zero (D : AnalyticDivisor X)
    (S : Finset X) (U : Opens X) (s : ODSection D U) (P : S) :
    principalPartValueAt (D + sumPointDivisor S) (P : X) U
      (divisorInclFinsetSection D S U s) = 0 := by
  classical
  let E : AnalyticDivisor X := D + sumPointDivisor S
  apply Subtype.ext
  by_cases hP : (P : X) ∈ U
  · let ψ := extChartAt 𝓘(ℂ) (P : X)
    let c := ψ (P : X)
    have hspec := principalPartExtensionAt_spec E (P : X) U
      (divisorInclFinsetSection D S U s) hP
    obtain ⟨g, hgAn, hgEq⟩ := s.extend (P : X) hP
    let g' : ℂ → ℂ := fun z => (z - c) * g z
    have hg'An : AnalyticAt ℂ g' c := analyticAt_mul_sub_of_analyticAt hgAn
    have hEq : principalPartExtensionAt E (P : X) U
        (divisorInclFinsetSection D S U s) hP =ᶠ[𝓝[≠] c] g' := by
      filter_upwards [hspec.2, hgEq,
        eventually_symm_mem_punctured (D := E) (U := U) (P := (P : X)) hP,
        eventually_symm_not_mem_finset (P : X) S,
        self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)]
        with z hzT hzS hzPunct hzNotS hzne
      have hzc : z ≠ c := by simpa using hzne
      have hzcD : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hxE : ψ.symm z ∈ (punctured E U : Set X) := hzPunct
      have hxD : ψ.symm z ∈ (punctured D U : Set X) :=
        mem_punctured_of_mem_punctured_add_sumPointDivisor_of_not_mem D S hxE hzNotS
      have hreadT : holoRead (punctured E U) (P : X)
          (divisorInclFinsetSection D S U s).toHolo z = s.total (ψ.symm z) := by
        unfold holoRead
        rw [extendByZero_apply_of_mem hzPunct]
        rw [← ODSection.total_apply_of_mem (divisorInclFinsetSection D S U s)
          (x := ψ.symm z) hzPunct]
        exact divisorInclFinsetSection_total_of_mem D S s hzPunct
      have hreadS : holoRead (punctured D U) (P : X) s.toHolo z = s.total (ψ.symm z) := rfl
      have hEP : E (P : X) = D (P : X) + 1 := by
        dsimp [E]
        exact apply_add_sumPointDivisor_of_mem D S P.2
      rw [hzT, show g' z = (z - c) * g z from rfl, hzS]
      simp only [chartExpr]
      rw [hreadS, hreadT, hEP, zpow_add₀ hzcD]
      have hzpow1 : (z - c) ^ (1 : ℤ) = (z - c) := by simp
      rw [hzpow1]
      ring
    have hval := analyticAt_value_eq_of_eventuallyEq_nhdsNE hspec.1 hg'An hEq
    rw [principalPartValueAt_of_mem E (P : X) U
      (divisorInclFinsetSection D S U s) hP, hval]
    change (c - c) * g c = 0
    ring
  · rw [principalPartValueAt_of_not_mem E (P : X) U
      (divisorInclFinsetSection D S U s) hP]

/-- The multi-point principal-part map vanishes on the image of the inclusion
`O_X(D) → O_X(D + ∑ S)`. -/
lemma multiPrincipalPartHom_of_inclusion_eq_zero (D : AnalyticDivisor X) (S : Finset X)
    (U : Opens X) (s : ODSection D U) :
    ((multiPrincipalPartHom D S).app U) (divisorInclFinsetSection D S U s) = 0 := by
  funext P
  exact principalPartValueAt_divisorInclFinsetSection_eq_zero D S U s P

/-- Kernel preimage for the multi-point principal-part map: a section of
`O_X(D + ∑ S)` with all principal parts at the points of `S` zero is the inclusion of a
section of `O_X(D)`. -/
theorem exists_preimage_of_multiPrincipalPart_eq_zero (D : AnalyticDivisor X) (S : Finset X)
    (U : Opens X) (s : ODSection (D + sumPointDivisor S) U)
    (hker : ∀ P : S, principalPartValueAt (D + sumPointDivisor S) (P : X) U s = 0) :
    ∃ s0 : ODSection D U, divisorInclFinsetSection D S U s0 = s := by
  classical
  revert D s
  refine Finset.induction_on S ?_ ?_
  · intro D s hker
    have h0 : D + sumPointDivisor ∅ = D := by simp [sumPointDivisor]
    refine ⟨ODSection.cast h0 s, ?_⟩
    apply ODSection.ext
    apply Subtype.ext
    funext x
    have hx : (x : X) ∈ (punctured (D + sumPointDivisor ∅) U : Set X) := x.2
    have hL : (divisorInclFinsetSection D ∅ U (ODSection.cast h0 s)).toHolo.1 x =
        (ODSection.cast h0 s).total (x : X) := by
      rw [← ODSection.total_apply_of_mem
        (divisorInclFinsetSection D ∅ U (ODSection.cast h0 s)) hx]
      exact divisorInclFinsetSection_total_of_mem D ∅ (ODSection.cast h0 s) hx
    have hR : s.toHolo.1 x = s.total (x : X) := by
      rw [← ODSection.total_apply_of_mem s (x := (x : X)) hx]
    rw [hL, hR]
    rw [ODSection.total_cast_apply]
  · intro P T hP ih D s hker
    let DT : AnalyticDivisor X := D + sumPointDivisor T
    let E : AnalyticDivisor X := D + sumPointDivisor (insert P T)
    let hE : DT + pointDivisor P = E := add_sumPointDivisor_insert D hP
    let s' : ODSection (DT + pointDivisor P) U := ODSection.cast hE.symm s
    have hkerP : principalPartValue DT P U s' = 0 := by
      rw [← principalPartValueAt_add_pointDivisor]
      have hcast : principalPartValueAt (DT + pointDivisor P) P U s' =
          principalPartValueAt E P U s := by
        dsimp [s']
        exact principalPartValueAt_cast hE.symm P U s
      rw [hcast]
      exact hker ⟨P, Finset.mem_insert_self P T⟩
    obtain ⟨s0P, hs0P⟩ := exists_preimage_of_principalPartValue_eq_zero DT P U s' hkerP
    have hkerT : ∀ Q : T, principalPartValueAt DT (Q : X) U s0P = 0 := by
      intro Q
      have hQP : (Q : X) ≠ P := by
        intro h
        apply hP
        rw [← h]
        exact Q.2
      rw [← principalPartValueAt_divisorInclSection_of_ne DT P (Q : X) U s0P hQP]
      rw [hs0P]
      have hcast : principalPartValueAt (DT + pointDivisor P) (Q : X) U s' =
          principalPartValueAt E (Q : X) U s := by
        dsimp [s']
        exact principalPartValueAt_cast hE.symm (Q : X) U s
      rw [hcast]
      exact hker ⟨(Q : X), Finset.mem_insert_of_mem Q.2⟩
    obtain ⟨s0, hs0⟩ := ih D s0P hkerT
    refine ⟨s0, ?_⟩
    rw [divisorInclFinsetSection_insert D hP U s0, hs0, hs0P]
    dsimp [s']
    exact ODSection.cast_symm_cast hE.symm s

/-- Exactness of the multi-point sequence at the middle term on every open set. -/
lemma multiPrincipalPartHom_exact_mid (D : AnalyticDivisor X) (S : Finset X) (U : Opens X) :
    ((divisorInclFinsetHom D S).app U).range =
      ((multiPrincipalPartHom D S).app U).ker := by
  classical
  apply AddSubgroup.ext
  intro s
  constructor
  · intro hs
    rw [AddMonoidHom.mem_range] at hs
    obtain ⟨s0, rfl⟩ := hs
    rw [AddMonoidHom.mem_ker]
    exact multiPrincipalPartHom_of_inclusion_eq_zero D S U s0
  · intro hs
    rw [AddMonoidHom.mem_ker] at hs
    have hker : ∀ P : S, principalPartValueAt (D + sumPointDivisor S) (P : X) U s = 0 := by
      intro P
      have h := congrFun hs P
      change principalPartValueAt (D + sumPointDivisor S) (P : X) U s = 0 at h
      exact h
    obtain ⟨s0, hs0⟩ := exists_preimage_of_multiPrincipalPart_eq_zero D S U s hker
    exact ⟨s0, hs0⟩

/-- Injectivity of the multi-point inclusion on every open set. -/
lemma divisorInclFinsetHom_injective (D : AnalyticDivisor X) (S : Finset X) (U : Opens X) :
    Function.Injective ((divisorInclFinsetHom D S).app U) := by
  classical
  revert D U
  refine Finset.induction_on S ?_ ?_
  · intro D U s t hst
    change ODSection D U at s t
    change divisorInclFinsetSection D ∅ U s =
      divisorInclFinsetSection D ∅ U t at hst
    apply ODSection.ext
    apply Subtype.ext
    funext x
    have hxE : (x : X) ∈ (punctured (D + sumPointDivisor ∅) U : Set X) := by
      have h0 : D + sumPointDivisor ∅ = D := by simp [sumPointDivisor]
      rw [h0]
      exact x.2
    have htot : (divisorInclFinsetSection D ∅ U s).total (x : X) =
        (divisorInclFinsetSection D ∅ U t).total (x : X) := by
      have h := congrArg
        (fun f : ODSection (D + sumPointDivisor ∅) U =>
          f.toHolo.1 ⟨(x : X), hxE⟩) hst
      rw [ODSection.total_apply_of_mem (divisorInclFinsetSection D ∅ U s) (x := (x : X)) hxE,
        ODSection.total_apply_of_mem (divisorInclFinsetSection D ∅ U t) (x := (x : X)) hxE]
      exact h
    rw [divisorInclFinsetSection_total_of_mem D ∅ s hxE,
      divisorInclFinsetSection_total_of_mem D ∅ t hxE] at htot
    rw [← ODSection.total_apply_of_mem s (x := (x : X)) x.2,
      ← ODSection.total_apply_of_mem t (x := (x : X)) x.2]
    exact htot
  · intro P T hP ih D U s t hst
    change ODSection D U at s t
    change divisorInclFinsetSection D (insert P T) U s =
      divisorInclFinsetSection D (insert P T) U t at hst
    let DT : AnalyticDivisor X := D + sumPointDivisor T
    let hE : DT + pointDivisor P = D + sumPointDivisor (insert P T) :=
      add_sumPointDivisor_insert D hP
    have h1 : divisorInclFinsetSection D (insert P T) U s =
        divisorInclFinsetSection D (insert P T) U t := hst
    rw [divisorInclFinsetSection_insert D hP U s,
      divisorInclFinsetSection_insert D hP U t] at h1
    have h2 : divisorInclSection DT P U (divisorInclFinsetSection D T U s) =
        divisorInclSection DT P U (divisorInclFinsetSection D T U t) :=
      ODSection.cast_injective hE h1
    have h3 : divisorInclFinsetSection D T U s = divisorInclFinsetSection D T U t :=
      divisorInclHom_injective DT P U h2
    exact ih D U h3

end MultiPointSequence


section MultiPointShortExact

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- **Multi-point sequence on an isolating cover.**  If the finite set `T` indexes an
isolating chart-disk cover, contains all points of `S`, and contains the support of
`D + ∑ S`, then the multi-point sequence
`0 → O_X(D) → O_X(D + ∑ S) → ∏ P ∈ S, ℂ_P → 0` is short exact on the inner cover. -/
theorem shortExactOnCover_of_isolating_multi
    (D : AnalyticDivisor X) (S : Finset X)
    (𝒟 : ChartDiskCover X) (T : Finset X)
    (hST : ∀ P : S, (P : X) ∈ T)
    (idx : T → Fin 𝒟.n)
    (_hidx : Function.Injective idx)
    (hcenter : ∀ Q : T, 𝒟.center (idx Q) = (Q : X))
    (hUdisj : ∀ Q R : T, Q ≠ R →
      Disjoint ((𝒟.U (idx Q) : Opens X) : Set X)
               ((𝒟.U (idx R) : Opens X) : Set X))
    (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
      ∀ Q : T, (Q : X) ∉ ((𝒟.U i : Opens X) : Set X))
    (hSupp : ∀ Q : X, Q ∈ ((D + sumPointDivisor S).support : Set X) → Q ∈ T) :
    RiemannSurface.SixTerm.ShortExactOnCover 𝒟.innerFiniteCover
      (divisorInclFinsetHom D S) (multiPrincipalPartHom D S) := by
  classical
  let E : AnalyticDivisor X := D + sumPointDivisor S
  refine
    { mono := fun U => divisorInclFinsetHom_injective D S U
      exact_mid := fun U => multiPrincipalPartHom_exact_mid D S U
      epi_cover := ?_ }
  intro i c
  by_cases hi : i ∈ Set.range idx
  · rcases hi with ⟨Q, rfl⟩
    by_cases hQinS : (Q : X) ∈ S
    · let P0 : S := ⟨Q, hQinS⟩
      have hcenterQ : 𝒟.center (idx Q) = (Q : X) := hcenter Q
      have hQmemU : (Q : X) ∈ (𝒟.innerFiniteCover.U (idx Q) : Set X) := by
        change (Q : X) ∈ (𝒟.innerDisk (idx Q) : Set X)
        rw [← hcenterQ]
        exact 𝒟.center_mem_innerDisk (idx Q)
      have hU_source : ((𝒟.innerFiniteCover.U (idx Q) : Opens X) : Set X) ⊆
          (extChartAt 𝓘(ℂ) (Q : X)).source := by
        change (𝒟.innerDisk (idx Q) : Set X) ⊆ _
        have hsub := 𝒟.inner_subset_chart_source (idx Q)
        rwa [hcenterQ] at hsub
      let DT : AnalyticDivisor X := D + sumPointDivisor (S.erase (Q : X))
      have hQnot : (Q : X) ∉ S.erase (Q : X) := Finset.notMem_erase _ _
      have hEeq : DT + pointDivisor (Q : X) = E := by
        have h0 := add_sumPointDivisor_insert D hQnot
        have hins : insert (Q : X) (S.erase (Q : X)) = S := Finset.insert_erase hQinS
        dsimp [DT, E]
        simpa [hins] using h0
      have hAvoid : ∀ R : X, R ∈ (𝒟.innerFiniteCover.U (idx Q) : Set X) →
          R ≠ (Q : X) → R ∉ ((DT + pointDivisor (Q : X)).support : Set X) := by
        intro R hR hRQ hRsupp
        have hRsuppE : R ∈ (E.support : Set X) := by
          rw [← hEeq]
          exact hRsupp
        have hRT : R ∈ T := hSupp R hRsuppE
        have hRinner : R ∈ (𝒟.innerDisk (idx Q) : Set X) := hR
        have hRouter : R ∈ ((𝒟.U (idx Q) : Opens X) : Set X) :=
          𝒟.inner_subset_outer (idx Q) hRinner
        have hEq : (⟨R, hRT⟩ : T) = Q :=
          (ChartDiskCover.isolated_outer_inter_S (X := X) hcenter hUdisj Q ⟨R, hRT⟩).mp
            (by simpa using hRouter)
        exact hRQ (congrArg Subtype.val hEq)
      obtain ⟨s0, hs0⟩ := exists_lift_of_principalPart DT (Q : X)
        (𝒟.innerFiniteCover.U (idx Q)) hQmemU hU_source hAvoid (c P0)
      let s : ODSection E (𝒟.innerFiniteCover.U (idx Q)) := ODSection.cast hEeq s0
      refine ⟨s, ?_⟩
      funext P
      apply Subtype.ext
      by_cases hPP0 : P = P0
      · subst hPP0
        change (principalPartValueAt E (Q : X)
          (𝒟.innerFiniteCover.U (idx Q)) s).1 = (c P0).1
        have hcast : principalPartValueAt E (Q : X)
            (𝒟.innerFiniteCover.U (idx Q)) s =
            principalPartValueAt (DT + pointDivisor (Q : X)) (Q : X)
              (𝒟.innerFiniteCover.U (idx Q)) s0 := by
          dsimp [s]
          exact principalPartValueAt_cast hEeq (Q : X) (𝒟.innerFiniteCover.U (idx Q)) s0
        rw [hcast, principalPartValueAt_add_pointDivisor]
        exact congrArg Subtype.val hs0
      · have hPnotU : (P : X) ∉ (𝒟.innerFiniteCover.U (idx Q) : Set X) := by
          intro hPU
          have hPinner : (P : X) ∈ (𝒟.innerDisk (idx Q) : Set X) := hPU
          have hPouter : (P : X) ∈ ((𝒟.U (idx Q) : Opens X) : Set X) :=
            𝒟.inner_subset_outer (idx Q) hPinner
          have hPT : (P : X) ∈ T := hST P
          have hEq : (⟨(P : X), hPT⟩ : T) = Q :=
            (ChartDiskCover.isolated_outer_inter_S (X := X) hcenter hUdisj Q
              ⟨(P : X), hPT⟩).mp (by simpa using hPouter)
          have hval : (P : X) = (Q : X) := congrArg Subtype.val hEq
          apply hPP0
          apply Subtype.ext
          exact hval
        change (principalPartValueAt E (P : X)
          (𝒟.innerFiniteCover.U (idx Q)) s).1 = (c P).1
        rw [principalPartValueAt_of_not_mem E (P : X)
          (𝒟.innerFiniteCover.U (idx Q)) s hPnotU]
        simpa using ((c P).2 hPnotU).symm
    · have hzeroP : ∀ P : S, (P : X) ∉ (𝒟.innerFiniteCover.U (idx Q) : Set X) := by
        intro P hPU
        have hPinner : (P : X) ∈ (𝒟.innerDisk (idx Q) : Set X) := hPU
        have hPouter : (P : X) ∈ ((𝒟.U (idx Q) : Opens X) : Set X) :=
          𝒟.inner_subset_outer (idx Q) hPinner
        have hPT : (P : X) ∈ T := hST P
        have hEq : (⟨(P : X), hPT⟩ : T) = Q :=
          (ChartDiskCover.isolated_outer_inter_S (X := X) hcenter hUdisj Q
            ⟨(P : X), hPT⟩).mp (by simpa using hPouter)
        have hval : (P : X) = (Q : X) := congrArg Subtype.val hEq
        exact hQinS (hval ▸ P.2)
      refine ⟨0, ?_⟩
      funext P
      apply Subtype.ext
      change (principalPartValueAt E (P : X)
        (𝒟.innerFiniteCover.U (idx Q)) (0 : ODSection E _)).1 = (c P).1
      rw [principalPartValueAt_zero]
      simpa using ((c P).2 (hzeroP P)).symm
  · have hzeroP : ∀ P : S, (P : X) ∉ (𝒟.innerFiniteCover.U i : Set X) := by
      intro P hPU
      have hPinner : (P : X) ∈ (𝒟.innerDisk i : Set X) := hPU
      have hPouter : (P : X) ∈ ((𝒟.U i : Opens X) : Set X) :=
        𝒟.inner_subset_outer i hPinner
      exact hnonimage i hi ⟨(P : X), hST P⟩ (by simpa using hPouter)
    refine ⟨0, ?_⟩
    funext P
    apply Subtype.ext
    change (principalPartValueAt E (P : X)
      (𝒟.innerFiniteCover.U i) (0 : ODSection E _)).1 = (c P).1
    rw [principalPartValueAt_zero]
    simpa using ((c P).2 (hzeroP P)).symm

/-- Existence of an adapted cover for the general multi-point sequence
`0 → O_X(D) → O_X(D + ∑ S) → ∏ P ∈ S, ℂ_P → 0` on a compact T2 complex manifold. -/
theorem exists_multiPointShortExactOnCover_of_divisor (D : AnalyticDivisor X) (S : Finset X) :
    ∃ 𝒟 : ChartDiskCover X,
      RiemannSurface.SixTerm.ShortExactOnCover 𝒟.innerFiniteCover
        (divisorInclFinsetHom D S) (multiPrincipalPartHom D S) := by
  classical
  let T : Finset X := D.support ∪ S
  have hST : ∀ P : S, (P : X) ∈ T := fun P => Finset.mem_union_right _ P.2
  obtain ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, hinner⟩ :=
    exists_isolating (X := X) T
  refine ⟨𝒟, ?_⟩
  refine shortExactOnCover_of_isolating_multi D S 𝒟 T hST idx hidx hcenter hUdisj
    hnonimage ?_
  intro Q hQ
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
  rw [Finset.mem_union]
  by_cases hD : Q ∈ D.support
  · exact Or.inl hD
  · right
    by_contra hQS
    apply hQ
    have hDQ0 : D Q = 0 := by
      by_contra hne
      exact hD (Finsupp.mem_support_iff.mpr hne)
    have hsum0 : sumPointDivisor S Q = 0 := by
      rw [sumPointDivisor_apply, ite_eq_right hQS]
    rw [Finsupp.add_apply, hDQ0, hsum0, add_zero]

/-- The multi-point inclusion `O_X → O_X(D_S)` for the sum-of-points divisor
`D_S = ∑ P ∈ S, P`. -/
noncomputable def multiPointInclHom (S : Finset X) :
    RiemannSurface.SixTerm.SheafHom (analyticODSheaf (0 : AnalyticDivisor X))
      (analyticODSheaf (0 + sumPointDivisor S)) :=
  divisorInclFinsetHom 0 S

/-- The multi-point principal-part map `O_X(D_S) → ∏ P ∈ S, ℂ_P`. -/
noncomputable def multiPointPrincipalPartHom (S : Finset X) :
    RiemannSurface.SixTerm.SheafHom (analyticODSheaf (0 + sumPointDivisor S))
      (multiSkyscraperSheaf S) :=
  multiPrincipalPartHom 0 S

/-- **Existence of an adapted cover for the multi-point sequence**
`0 → O_X → O_X(D_S) → ∏ P ∈ S, ℂ_P → 0` on a compact T2 complex manifold. -/
theorem exists_multiPointShortExactOnCover (S : Finset X) :
    ∃ 𝒟 : ChartDiskCover X,
      RiemannSurface.SixTerm.ShortExactOnCover 𝒟.innerFiniteCover
        (multiPointInclHom S) (multiPointPrincipalPartHom S) := by
  obtain ⟨𝒟, h⟩ := exists_multiPointShortExactOnCover_of_divisor (0 : AnalyticDivisor X) S
  exact ⟨𝒟, h⟩

end MultiPointShortExact


end RiemannSurface.AnalyticOD

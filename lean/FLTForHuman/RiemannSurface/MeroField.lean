/-
# The field of global meromorphic functions on a compact connected Riemann surface

This module constructs the field `MeroField X` of global meromorphic functions on a
compact connected complex manifold `X` (a Riemann surface), proves that it is a
one-variable function field over `ℂ` (`AlgebraicCurve.IsFunctionField ℂ (MeroField X)`)
from the analytic Riemann-existence theorems in `RiemannExistence.lean`, and constructs
the natural comparison map

* `MeroField X` with its field and `ℂ`-algebra structure;
* `orderAt : X → MeroField X → WithTop ℤ`, with `orderAt_mul`, `orderAt_add_le`,
  `orderAt_inv`, and the dictionary with the sections of `O_X(D)`
  (`orderAt_sectionClass_of_not_mem_support`,
  `orderAt_lt_zero_of_principalPartValueAt_ne_zero`,
  `orderAt_sectionClass_nonneg_of_ne`);
* `evalAtPoint`, the analytic continuation value at a point;
* `isFunctionField : AlgebraicCurve.IsFunctionField ℂ (MeroField X)`;
* the point-to-place map `toPlace : X → AlgebraicCurve.Place ℂ (MeroField X)`,
  which is proved injective, surjective, and hence bijective (`toPlace_bijective`),
  together with the sign dictionary for place orders
  (`placeAt_mem_iff`, `placeAt_ord_neg_iff`).

The analytic-topological comparison `X ≃ₜ AlgebraicCurve.Place ℂ (MeroField X)` is
completed in `Reserve.RiemannSurface.MeroFieldBridge`, which builds on this file:
there the analytic order is identified with the place order, every ramification index
is shown to be one, the evaluation dictionaries are proved, and the comparison
homeomorphism and its chart compatibility are established.  Everything proved here is
axiom-clean (no `sorry`, `admit`, new axiom, `opaque`, `unsafe`, `implemented_by`, or
`native_decide`).

## Conventions

A meromorphic function is represented by a total function `f : X → ℂ` whose chart
reading in every canonical chart is meromorphic at the centre.  Values at poles are
irrelevant (`MeromorphicAt` depends only on a punctured neighbourhood), so representatives
are quotiented by equality on a punctured neighbourhood of every point.  The quotient is
a field: on the dense open set where representatives are finite and nonzero, the field
operations are simply pointwise.
-/
module

public import FLTForHuman.RiemannSurface.RiemannExistence
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import FLTForHuman.Analysis.Complex.MeromorphicConstancy
public import FLTForHuman.FieldTheory.ValuationSubringFinrank
public import FLTForHuman.AlgebraicCurve.Genus.ConstantFieldExtensionDivisor

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology Cardinal
open TopologicalSpace Filter

namespace RiemannSurface.MeroField

open RiemannSurface.AnalyticOD
open AlgebraicCurve

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The canonical chart at `P`. -/
noncomputable abbrev φ (P : X) : PartialEquiv X ℂ := extChartAt 𝓘(ℂ) P

/-- The image of `P` in its own chart. -/
noncomputable abbrev ctr (P : X) : ℂ := extChartAt 𝓘(ℂ) P P

/-- The chart reading of a function `f : X → ℂ` at `P`. -/
noncomputable abbrev rd (f : X → ℂ) (P : X) : ℂ → ℂ :=
  fun z => f ((φ P).symm z)

/-- A total function whose chart reading is meromorphic at every point. -/
structure MeroFun (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The total function. -/
  toFun : X → ℂ
  /-- Meromorphy of the chart reading at every chart centre. -/
  meromorphic : ∀ P : X, MeromorphicAt (rd toFun P) (ctr P)

namespace MeroFun

@[ext] lemma ext {f g : MeroFun X} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

/-- Equality of germs at every point. -/
def GermEq (f g : MeroFun X) : Prop :=
  ∀ P : X, rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] rd g.toFun P

lemma germEq_refl (f : MeroFun X) : GermEq f f := fun _ => EventuallyEq.rfl

lemma germEq_symm {f g : MeroFun X} (h : GermEq f g) : GermEq g f :=
  fun P => (h P).symm

lemma germEq_trans {f g h : MeroFun X} (hfg : GermEq f g) (hgh : GermEq g h) :
    GermEq f h := fun P => (hfg P).trans (hgh P)

/-- Pointwise constant function. -/
noncomputable def const (c : ℂ) : MeroFun X where
  toFun := fun _ => c
  meromorphic := fun P => ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c) (ctr P))).meromorphicAt

/-- Pointwise zero function. -/
noncomputable def zeroFun : MeroFun X := const 0

/-- Pointwise one function. -/
noncomputable def oneFun : MeroFun X := const 1

/-- Pointwise addition of meromorphic functions. -/
noncomputable def addFun (f g : MeroFun X) : MeroFun X where
  toFun := fun x => f.toFun x + g.toFun x
  meromorphic := fun P => by
    have h := (f.meromorphic P).add (g.meromorphic P)
    exact h

/-- Pointwise negation. -/
noncomputable def negFun (f : MeroFun X) : MeroFun X where
  toFun := fun x => -f.toFun x
  meromorphic := fun P => by
    have h := (f.meromorphic P).neg
    exact h

/-- Pointwise multiplication. -/
noncomputable def mulFun (f g : MeroFun X) : MeroFun X where
  toFun := fun x => f.toFun x * g.toFun x
  meromorphic := fun P => by
    have h := (f.meromorphic P).mul (g.meromorphic P)
    exact h

/-- Pointwise scalar multiplication by `ℂ`. -/
noncomputable def smulFun (c : ℂ) (f : MeroFun X) : MeroFun X where
  toFun := fun x => c * f.toFun x
  meromorphic := fun P => by
    have h := (MeromorphicAt.const c (ctr P)).mul (f.meromorphic P)
    exact h

/-- Pointwise inverse, with the junk value `0` at zeros. -/
noncomputable def invFun (f : MeroFun X) : MeroFun X where
  toFun := fun x => (f.toFun x)⁻¹
  meromorphic := fun P => by
    have h := (f.meromorphic P).inv
    exact h

lemma germEq_add {f f' g g' : MeroFun X} (hf : GermEq f f') (hg : GermEq g g') :
    GermEq (addFun f g) (addFun f' g') := by
  intro P
  filter_upwards [hf P, hg P] with z hz hz'
  have hz1 : f.toFun ((φ P).symm z) = f'.toFun ((φ P).symm z) := hz
  have hz2 : g.toFun ((φ P).symm z) = g'.toFun ((φ P).symm z) := hz'
  simp only [rd, addFun]
  rw [hz1, hz2]

lemma germEq_neg {f f' : MeroFun X} (hf : GermEq f f') :
    GermEq (negFun f) (negFun f') := by
  intro P
  filter_upwards [hf P] with z hz
  have hz1 : f.toFun ((φ P).symm z) = f'.toFun ((φ P).symm z) := hz
  simp only [rd, negFun]
  rw [hz1]

lemma germEq_mul {f f' g g' : MeroFun X} (hf : GermEq f f') (hg : GermEq g g') :
    GermEq (mulFun f g) (mulFun f' g') := by
  intro P
  filter_upwards [hf P, hg P] with z hz hz'
  have hz1 : f.toFun ((φ P).symm z) = f'.toFun ((φ P).symm z) := hz
  have hz2 : g.toFun ((φ P).symm z) = g'.toFun ((φ P).symm z) := hz'
  simp only [rd, mulFun]
  rw [hz1, hz2]

lemma germEq_smul (c : ℂ) {f f' : MeroFun X} (hf : GermEq f f') :
    GermEq (smulFun c f) (smulFun c f') := by
  intro P
  filter_upwards [hf P] with z hz
  have hz1 : f.toFun ((φ P).symm z) = f'.toFun ((φ P).symm z) := hz
  simp only [rd, smulFun]
  rw [hz1]

lemma germEq_inv {f f' : MeroFun X} (hf : GermEq f f') :
    GermEq (invFun f) (invFun f') := by
  intro P
  filter_upwards [hf P] with z hz
  have hz1 : f.toFun ((φ P).symm z) = f'.toFun ((φ P).symm z) := hz
  simp only [rd, invFun]
  rw [hz1]

end MeroFun

section IdentityTheorem

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]

/-- The chart reading at one point is the chart reading at another composed with the
change of coordinates, on the common source. -/
private lemma rd_eq_comp {g : X → ℂ} {P Q : X} {w : ℂ}
    (h : (φ Q).symm w ∈ (φ P).source) :
    rd g Q w = rd g P (φ P ((φ Q).symm w)) := by
  simp only [rd]
  rw [(φ P).left_inv h]

/-- A meromorphic function which is eventually zero at one chart centre is eventually
zero at every chart centre, by the identity theorem and connectedness. -/
lemma eventuallyEq_zero_of_eventuallyEq_zero {g : X → ℂ}
    (hg : ∀ P : X, MeromorphicAt (rd g P) (ctr P)) {P₀ : X}
    (h₀ : rd g P₀ =ᶠ[𝓝[≠] (ctr P₀)] 0) :
    ∀ P : X, rd g P =ᶠ[𝓝[≠] (ctr P)] 0 := by
  classical
  let S : Set X := {P | rd g P =ᶠ[𝓝[≠] (ctr P)] 0}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro P hP
    -- `hP` gives an open neighbourhood `W` of the centre where the reading vanishes off centre
    have hPnhds : ∀ᶠ z in 𝓝 (ctr P), z ≠ ctr P → rd g P z = 0 := by
      have htmp : ∀ᶠ z in 𝓝[≠] (ctr P), rd g P z = 0 := hP
      rw [eventually_nhdsWithin_iff] at htmp
      exact htmp
    have hPmem : {z : ℂ | z ≠ ctr P → rd g P z = 0} ∈ 𝓝 (ctr P) := hPnhds
    obtain ⟨W, hWsub, hWopen, hcW⟩ := mem_nhds_iff.mp hPmem
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) P,
      (continuousAt_extChartAt' (mem_extChartAt_source P)).tendsto.eventually
        (hWopen.mem_nhds hcW)] with Q hQsrc hQW
    by_cases hQP : Q = P
    · subst hQP; exact hP
    have hz0 : φ P Q ≠ ctr P := by
      intro hz
      apply hQP
      have hQsrc' : Q ∈ (φ P).source := hQsrc
      have hPmem' : P ∈ (φ P).source := mem_extChartAt_source P
      exact (φ P).injOn hQsrc' hPmem' (by simpa [ctr] using hz)
    -- Show Q ∈ S
    change ∀ᶠ w in 𝓝[≠] (ctr Q), rd g Q w = 0
    rw [eventually_nhdsWithin_iff]
    have htrans_cont : Tendsto (fun w : ℂ => (φ Q).symm w) (𝓝 (ctr Q)) (𝓝 Q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
      exact h
    have hsrcP : ∀ᶠ w in 𝓝 (ctr Q), (φ Q).symm w ∈ (φ P).source := by
      apply htrans_cont.eventually
      exact (extChartAt_source_mem_nhds' (I := 𝓘(ℂ)) hQsrc)
    have hφ_cont : Tendsto (φ P) (𝓝 Q) (𝓝 (φ P Q)) :=
      (continuousAt_extChartAt' hQsrc).tendsto
    have hcoord_cont :
        Tendsto (fun w : ℂ => φ P ((φ Q).symm w)) (𝓝 (ctr Q))
          (𝓝 (φ P Q)) := hφ_cont.comp htrans_cont
    have hcoord_W : ∀ᶠ w in 𝓝 (ctr Q), φ P ((φ Q).symm w) ∈ W :=
      hcoord_cont.eventually (hWopen.mem_nhds hQW)
    have hcoord_ne : ∀ᶠ w in 𝓝 (ctr Q), φ P ((φ Q).symm w) ≠ ctr P := by
      have hcompl : ({ctr P}ᶜ : Set ℂ) ∈ 𝓝 (φ P Q) :=
        isOpen_compl_singleton.mem_nhds hz0
      filter_upwards [hcoord_cont.eventually hcompl] with w hw
      simpa using hw
    filter_upwards [hsrcP, hcoord_W, hcoord_ne] with w hw_src hw_W hw_ne hw_ne_center
    rw [rd_eq_comp (g := g) hw_src, hWsub hw_W hw_ne]
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro P hP
    have hP' : ¬ rd g P =ᶠ[𝓝[≠] (ctr P)] 0 := by simpa [S] using hP
    let c := ctr P
    let H : ℂ → ℂ := rd g P
    have hHm : MeromorphicAt H c := hg P
    have hHtop : meromorphicOrderAt H c ≠ ⊤ := by
      intro htop
      apply hP'
      rw [meromorphicOrderAt_eq_top_iff] at htop
      exact htop
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hHtop
    obtain ⟨G, hGan, hGne, hGeq⟩ := (meromorphicOrderAt_eq_int_iff hHm).1 hn.symm
    have hGevent : ∀ᶠ z in 𝓝 c, G z ≠ 0 := hGan.continuousAt.eventually_ne hGne
    have hHne : ∀ᶠ z in 𝓝[≠] c, H z ≠ 0 := by
      filter_upwards [hGeq, hGevent.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hz hGz hzne
      have hzc : z ≠ c := by simpa using hzne
      have hzpow : (z - c) ^ n ≠ 0 := zpow_ne_zero n (sub_ne_zero.mpr hzc)
      rw [hz, smul_eq_mul]
      exact mul_ne_zero hzpow hGz
    -- Extract an open neighbourhood of `P` on which `g` is nonzero off `P`.
    change ∀ᶠ z in 𝓝[≠] c, H z ≠ 0 at hHne
    rw [eventually_nhdsWithin_iff] at hHne
    have hev : ∀ᶠ z in 𝓝 c, z ∈ (φ P).target ∧ (z ≠ c → H z ≠ 0) := by
      filter_upwards [hHne, extChartAt_target_mem_nhds (I := 𝓘(ℂ)) P] with z hz hzt
      exact ⟨hzt, hz⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let U0 : Set X := (φ P).source ∩ (φ P) ⁻¹' Metric.ball c r
    let U : Set X := U0 \ {P}
    have hU0open : IsOpen U0 :=
      isOpen_extChartAt_preimage' (I := 𝓘(ℂ)) P Metric.isOpen_ball
    have hUopen : IsOpen U := hU0open.sdiff isClosed_singleton
    have hUsub : U ⊆ Sᶜ := by
      intro x hx
      have hxU : x ∈ U := hx
      rcases hx with ⟨hx0, hxP⟩
      have hxP' : x ≠ P := by simpa using hxP
      change ¬ rd g x =ᶠ[𝓝[≠] (ctr x)] 0
      intro hxS
      -- Put the germ condition in chart coordinates at `x`
      change ∀ᶠ z in 𝓝[≠] (ctr x), rd g x z = 0 at hxS
      rw [eventually_nhdsWithin_iff] at hxS
      -- `hxS` holds on a ball around `ctr x` (inside the chart target)
      have hevx : ∀ᶠ z in 𝓝 (ctr x),
          z ∈ (φ x).target ∧ (z ≠ ctr x → g ((φ x).symm z) = 0) := by
        filter_upwards [hxS, extChartAt_target_mem_nhds (I := 𝓘(ℂ)) x] with z hz hzt
        refine ⟨hzt, ?_⟩
        intro hzne
        have h := hz hzne
        simp only [rd, H] at h
        exact h
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hevx
      -- `U` is a neighbourhood of `x`; pull it back to a ball in the chart at `x`
      have hUnhds : U ∈ 𝓝 x := hUopen.mem_nhds hxU
      have hψ_cont : Tendsto (fun z : ℂ => (φ x).symm z) (𝓝 (ctr x)) (𝓝 x) := by
        have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) x).tendsto
        rw [extChartAt_to_inv (I := 𝓘(ℂ)) x] at h
        exact h
      have hUev : ∀ᶠ z in 𝓝 (ctr x), (φ x).symm z ∈ U := hψ_cont.eventually hUnhds
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hUev
      -- choose an explicit point of the intersection of both balls, off the centre
      let δ : ℝ := min r₁ r₂
      have hδ : 0 < δ := lt_min hr₁ hr₂
      let e : ℝ := δ / 2
      let z : ℂ := ctr x + (e : ℂ)
      have hz_ne : z ≠ ctr x := by
        intro hz
        have heC : (e : ℂ) = 0 := by
          have := congrArg (fun w : ℂ => w - ctr x) hz
          simpa [z] using this
        have heR : e = 0 := Complex.ofReal_eq_zero.mp heC
        have : 0 < e := by dsimp [e]; linarith
        linarith
      have hz_dist : dist z (ctr x) = e := by
        rw [dist_eq_norm]
        have hsub : z - ctr x = (e : ℂ) := by simp [z]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
          dsimp [e]; linarith)]
      have hz_lt₁ : z ∈ Metric.ball (ctr x) r₁ := by
        rw [Metric.mem_ball, hz_dist]
        have : δ ≤ r₁ := min_le_left _ _
        dsimp [e]; linarith
      have hz_lt₂ : z ∈ Metric.ball (ctr x) r₂ := by
        rw [Metric.mem_ball, hz_dist]
        have : δ ≤ r₂ := min_le_right _ _
        dsimp [e]; linarith
      obtain ⟨hztarget, hzzero⟩ := hball₁ z hz_lt₁
      have hyzero : g ((φ x).symm z) = 0 := hzzero hz_ne
      have hyU : (φ x).symm z ∈ U := hball₂ z hz_lt₂
      rcases hyU with ⟨⟨hy0, hyballP⟩, hyP⟩
      have hyP' : (φ x).symm z ≠ P := by simpa using hyP
      have hcoord : φ P ((φ x).symm z) ≠ c := by
        intro hc
        apply hyP'
        have hPmem : P ∈ (φ P).source := mem_extChartAt_source P
        exact (φ P).injOn hy0 hPmem (by simpa [c, ctr] using hc)
      have hH := (hball (φ P ((φ x).symm z)) hyballP).2 hcoord
      simp only [H, rd] at hH
      rw [(φ P).left_inv hy0] at hH
      exact hH hyzero
    -- Every point of `U0` differs from `P` or is `P` itself; this gives a neighbourhood.
    have hU0nhds : U0 ∈ 𝓝 P :=
      hU0open.mem_nhds ⟨mem_extChartAt_source P, Metric.mem_ball_self hr⟩
    filter_upwards [hU0nhds] with Q hQ
    by_cases hQP : Q = P
    · subst hQP; exact hP
    · exact hUsub ⟨hQ, by simpa using hQP⟩
  have hSclopen : IsClopen S := ⟨hSclosed, hSopen⟩
  have hnonempty : S.Nonempty := ⟨P₀, h₀⟩
  have huniv : S = Set.univ := by
    rcases (isClopen_iff.mp hSclopen) with hempty | huniv
    · exact absurd (hempty ▸ hnonempty) (by simp)
    · exact huniv
  intro P
  have : P ∈ S := by rw [huniv]; trivial
  exact this

end IdentityTheorem

namespace MeroFun

/-- Equality of representatives implies equality of chart readings off the centre at each
point; this is the key identity-theorem input for the inverse. -/
lemma germEq_of_eventuallyEq [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]
    {f g : MeroFun X} {P₀ : X}
    (h : rd f.toFun P₀ =ᶠ[𝓝[≠] (ctr P₀)] rd g.toFun P₀) :
    GermEq f g := by
  let hfun : MeroFun X := addFun f (negFun g)
  have hh : rd hfun.toFun P₀ =ᶠ[𝓝[≠] (ctr P₀)] 0 := by
    filter_upwards [h] with z hz
    have hz1 : f.toFun ((φ P₀).symm z) = g.toFun ((φ P₀).symm z) := hz
    simp only [hfun, addFun, negFun, rd]
    rw [hz1]
    simp
  have hzero := eventuallyEq_zero_of_eventuallyEq_zero
    (g := hfun.toFun) hfun.meromorphic hh
  intro P
  have hP := hzero P
  filter_upwards [hP] with z hz
  have hz' : hfun.toFun ((φ P).symm z) = 0 := hz
  have hdiff : hfun.toFun ((φ P).symm z) =
      f.toFun ((φ P).symm z) - g.toFun ((φ P).symm z) := rfl
  have : f.toFun ((φ P).symm z) = g.toFun ((φ P).symm z) := by
    rw [hdiff] at hz'
    exact sub_eq_zero.mp hz'
  exact this

end MeroFun


/-! ## The quotient field of global meromorphic functions -/

section QuotientField

/-- The setoid identifying meromorphic functions with the same germ at every point. -/
instance meroSetoid (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Setoid (MeroFun X) where
  r := MeroFun.GermEq
  iseqv := ⟨MeroFun.germEq_refl, fun h => MeroFun.germEq_symm h,
    fun h₁ h₂ => MeroFun.germEq_trans h₁ h₂⟩

/-- The field of global meromorphic functions on `X`, as total functions modulo equality
of germs at every point. -/
abbrev MeroField (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] : Type :=
  Quotient (meroSetoid X)

/-- The class of a meromorphic representative. -/
noncomputable abbrev mk (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (f : MeroFun X) :
    MeroField X := Quotient.mk _ f

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]

@[simp] lemma mk_eq_mk_iff {f g : MeroFun X} :
    mk X f = mk X g ↔ MeroFun.GermEq f g :=
  Quotient.eq

lemma mk_eq_of_germEq {f g : MeroFun X} (h : MeroFun.GermEq f g) :
    mk X f = mk X g := Quotient.sound h

lemma germEq_of_mk_eq {f g : MeroFun X} (h : mk X f = mk X g) :
    MeroFun.GermEq f g := Quotient.exact h

/-- Addition of meromorphic functions on the quotient. -/
noncomputable def add : MeroField X → MeroField X → MeroField X :=
  Quotient.map₂ (fun f g => MeroFun.addFun f g)
    (fun _ _ hf _ _ hg => MeroFun.germEq_add hf hg)

/-- Negation of meromorphic functions on the quotient. -/
noncomputable def neg : MeroField X → MeroField X :=
  Quotient.map (fun f => MeroFun.negFun f)
    (fun _ _ hf => MeroFun.germEq_neg hf)

/-- Multiplication of meromorphic functions on the quotient. -/
noncomputable def mul : MeroField X → MeroField X → MeroField X :=
  Quotient.map₂ (fun f g => MeroFun.mulFun f g)
    (fun _ _ hf _ _ hg => MeroFun.germEq_mul hf hg)

/-- Inversion of meromorphic functions on the quotient. -/
noncomputable def inv : MeroField X → MeroField X :=
  Quotient.map (fun f => MeroFun.invFun f)
    (fun _ _ hf => MeroFun.germEq_inv hf)

/-- Zero in `MeroField X`. -/
noncomputable def zero : MeroField X := mk X MeroFun.zeroFun

/-- One in `MeroField X`. -/
noncomputable def one : MeroField X := mk X MeroFun.oneFun

noncomputable instance : Zero (MeroField X) := ⟨zero⟩
noncomputable instance : One (MeroField X) := ⟨one⟩
noncomputable instance : Add (MeroField X) := ⟨add⟩
noncomputable instance : Neg (MeroField X) := ⟨neg⟩
noncomputable instance : Mul (MeroField X) := ⟨mul⟩
noncomputable instance : Inv (MeroField X) := ⟨inv⟩

@[simp] lemma mk_zero : mk X MeroFun.zeroFun = (0 : MeroField X) := rfl
@[simp] lemma mk_one : mk X MeroFun.oneFun = (1 : MeroField X) := rfl
@[simp] lemma mk_add (f g : MeroFun X) :
    mk X (MeroFun.addFun f g) = mk X f + mk X g := rfl
@[simp] lemma mk_neg (f : MeroFun X) :
    mk X (MeroFun.negFun f) = -(mk X f) := rfl
@[simp] lemma mk_mul (f g : MeroFun X) :
    mk X (MeroFun.mulFun f g) = mk X f * mk X g := rfl
@[simp] lemma mk_inv (f : MeroFun X) :
    mk X (MeroFun.invFun f) = (mk X f)⁻¹ := rfl

/-- A quotient equality is proved by checking germ equality on representatives. -/
lemma ext_mk {f g : MeroFun X} (h : MeroFun.GermEq f g) :
    mk X f = mk X g := mk_eq_of_germEq h

/-- The meromorphic order of a class at a point, as a `WithTop ℤ`. -/
noncomputable def orderAt (P : X) : MeroField X → WithTop ℤ :=
  Quotient.lift (fun f => analyticOrd f.toFun P)
    (fun f g h => by
      have hP := h P
      unfold analyticOrd
      exact meromorphicOrderAt_congr hP)

lemma orderAt_mk (P : X) (f : MeroFun X) :
    orderAt P (mk X f) = analyticOrd f.toFun P := rfl

/-- The integer order of a nonzero class (using `untop₀`; for nonzero classes it is finite). -/
noncomputable def orderAtInt (P : X) (f : MeroField X) : ℤ :=
  (orderAt P f).untop₀

lemma analyticOrd_congr_zero {f g : MeroFun X} (h : MeroFun.GermEq f g) (P : X) :
    analyticOrd f.toFun P = analyticOrd g.toFun P := by
  unfold analyticOrd
  exact meromorphicOrderAt_congr (h P)

/-- The class of a constant function. -/
noncomputable def const (c : ℂ) : MeroField X := mk X (MeroFun.const c)

lemma const_zero : const (X := X) 0 = 0 := rfl
lemma const_one : const (X := X) 1 = 1 := rfl

lemma mk_const_apply (c : ℂ) : const c = mk X (MeroFun.const c) := rfl

/-- Addition on the quotient is compatible with representatives. -/
@[simp] lemma add_mk (f g : MeroFun X) :
    mk X f + mk X g = mk X (MeroFun.addFun f g) := rfl

@[simp] lemma neg_mk (f : MeroFun X) :
    -(mk X f) = mk X (MeroFun.negFun f) := rfl

@[simp] lemma mul_mk (f g : MeroFun X) :
    mk X f * mk X g = mk X (MeroFun.mulFun f g) := rfl

@[simp] lemma inv_mk (f : MeroFun X) :
    (mk X f)⁻¹ = mk X (MeroFun.invFun f) := rfl

/-- The quotient is a field. -/
noncomputable instance : Field (MeroField X) := by
  refine Field.ofMinimalAxioms (MeroField X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c
    refine Quotient.inductionOn a (fun f => ?_)
    refine Quotient.inductionOn b (fun g => ?_)
    refine Quotient.inductionOn c (fun h => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.addFun]
    ring
  · intro a
    refine Quotient.inductionOn a (fun f => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.zeroFun, MeroFun.const, MeroFun.addFun]
    simp
  · intro a
    refine Quotient.inductionOn a (fun f => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.negFun, MeroFun.addFun, MeroFun.zeroFun, MeroFun.const, rd]
    ring
  · intro a b c
    refine Quotient.inductionOn a (fun f => ?_)
    refine Quotient.inductionOn b (fun g => ?_)
    refine Quotient.inductionOn c (fun h => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.mulFun]
    ring
  · intro a b
    refine Quotient.inductionOn a (fun f => ?_)
    refine Quotient.inductionOn b (fun g => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.mulFun]
    ring
  · intro a
    refine Quotient.inductionOn a (fun f => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.oneFun, MeroFun.const, MeroFun.mulFun]
    simp
  · intro a
    induction a using Quotient.inductionOn with
    | h f =>
      intro ha
      have hfne : ¬ MeroFun.GermEq f MeroFun.zeroFun := by
        intro h
        apply ha
        exact mk_eq_of_germEq h
      apply mk_eq_of_germEq
      intro P
      have hnotzero : ¬ rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] 0 := by
        intro hzero
        apply hfne
        exact MeroFun.germEq_of_eventuallyEq hzero
      have hM : MeromorphicAt (rd f.toFun P) (ctr P) := f.meromorphic P
      have hne : ∀ᶠ z in 𝓝[≠] (ctr P), rd f.toFun P z ≠ 0 :=
        (MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero hM).resolve_left hnotzero
      filter_upwards [hne] with z hz
      simp only [MeroFun.mulFun, MeroFun.invFun, MeroFun.oneFun, MeroFun.const, rd]
      exact mul_inv_cancel₀ hz
  · apply mk_eq_of_germEq
    intro P
    filter_upwards with z
    simp only [MeroFun.invFun, MeroFun.zeroFun, MeroFun.const, rd]
    simp
  · intro a b c
    refine Quotient.inductionOn a (fun f => ?_)
    refine Quotient.inductionOn b (fun g => ?_)
    refine Quotient.inductionOn c (fun h => ?_)
    apply Quotient.sound
    intro P
    filter_upwards with z
    simp only [MeroFun.mulFun, MeroFun.addFun, rd]
    ring
  · -- `0 ≠ 1`
    classical
    obtain ⟨P⟩ := (inferInstance : Nonempty X)
    refine ⟨(0 : MeroField X), (1 : MeroField X), ?_⟩
    intro h01
    have hg : MeroFun.GermEq MeroFun.zeroFun MeroFun.oneFun := Quotient.exact h01
    have hP := hg P
    have hM0 : MeromorphicAt (rd MeroFun.zeroFun.toFun P) (ctr P) :=
      (MeroFun.zeroFun).meromorphic P
    have hM1 : MeromorphicAt (rd MeroFun.oneFun.toFun P) (ctr P) :=
      (MeroFun.oneFun).meromorphic P
    have h0 : meromorphicOrderAt (rd MeroFun.zeroFun.toFun P) (ctr P) = ⊤ := by
      change meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) (ctr P) = ⊤
      rw [meromorphicOrderAt_const]
      simp
    have h1 : meromorphicOrderAt (rd MeroFun.oneFun.toFun P) (ctr P) = 0 := by
      change meromorphicOrderAt (fun _ : ℂ => (1 : ℂ)) (ctr P) = 0
      rw [meromorphicOrderAt_const]
      simp
    have heq := meromorphicOrderAt_congr hP
    rw [h0, h1] at heq
    exact WithTop.top_ne_coe heq


/-- The pointwise constant `ℂ`-algebra structure on `MeroField X`. -/
noncomputable def constRingHom : ℂ →+* MeroField X where
  toFun := const
  map_zero' := by
    apply mk_eq_of_germEq
    intro P
    filter_upwards with z
    simp [MeroFun.const, MeroFun.zeroFun]
  map_one' := by
    apply mk_eq_of_germEq
    intro P
    filter_upwards with z
    simp [MeroFun.const, MeroFun.oneFun]
  map_add' a b := by
    change mk X (MeroFun.const (a + b)) =
      mk X (MeroFun.const a) + mk X (MeroFun.const b)
    apply mk_eq_of_germEq
    intro P
    filter_upwards with z
    simp [MeroFun.const, MeroFun.addFun]
  map_mul' a b := by
    change mk X (MeroFun.const (a * b)) =
      mk X (MeroFun.const a) * mk X (MeroFun.const b)
    apply mk_eq_of_germEq
    intro P
    filter_upwards with z
    simp [MeroFun.const, MeroFun.mulFun]

noncomputable instance instAlgebra : Algebra ℂ (MeroField X) :=
  (constRingHom (X := X)).toAlgebra

lemma algebraMap_apply (c : ℂ) : algebraMap ℂ (MeroField X) c = const c := by
  rw [show algebraMap ℂ (MeroField X) = (constRingHom (X := X)) from
    RingHom.algebraMap_toAlgebra _]
  rfl

@[simp] lemma const_mul (c : ℂ) (x : MeroField X) :
    const c * x = c • x := by
  simp [Algebra.smul_def, algebraMap_apply]

@[simp] lemma mk_smul (c : ℂ) (f : MeroFun X) :
    c • mk X f = mk X (MeroFun.smulFun c f) := by
  rw [← const_mul, const, ← mk_mul (MeroFun.const c) f]
  apply mk_eq_of_germEq
  intro P
  filter_upwards with z
  rfl

end QuotientField

/-! ## Order properties and point evaluation -/

section OrderEval

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]

lemma orderAt_zero (P : X) : orderAt P (0 : MeroField X) = ⊤ := by
  change orderAt P (mk X MeroFun.zeroFun) = ⊤
  rw [orderAt_mk]
  change meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) (ctr P) = ⊤
  rw [meromorphicOrderAt_const]
  simp

lemma orderAt_one (P : X) : orderAt P (1 : MeroField X) = 0 := by
  change orderAt P (mk X MeroFun.oneFun) = 0
  rw [orderAt_mk]
  change meromorphicOrderAt (fun _ : ℂ => (1 : ℂ)) (ctr P) = 0
  rw [meromorphicOrderAt_const]
  simp

lemma orderAt_const (P : X) (c : ℂ) :
    orderAt P (const c) = if c = 0 then ⊤ else 0 := by
  unfold const
  rw [orderAt_mk]
  change meromorphicOrderAt (fun _ : ℂ => c) (ctr P) = _
  rw [meromorphicOrderAt_const]

lemma orderAt_add_le (P : X) (x y : MeroField X) :
    min (orderAt P x) (orderAt P y) ≤ orderAt P (x + y) := by
  induction x using Quotient.inductionOn with
  | h f =>
    induction y using Quotient.inductionOn with
    | h g =>
      rw [← mk_add f g, orderAt_mk, orderAt_mk, orderAt_mk]
      exact analyticOrd_add_le (f.meromorphic P) (g.meromorphic P)

lemma orderAt_neg (P : X) (x : MeroField X) :
    orderAt P (-x) = orderAt P x := by
  induction x using Quotient.inductionOn with
  | h f =>
    rw [← mk_neg f, orderAt_mk, orderAt_mk]
    exact analyticOrd_neg f.toFun P

lemma orderAt_mul (P : X) (x y : MeroField X) :
    orderAt P (x * y) = orderAt P x + orderAt P y := by
  induction x using Quotient.inductionOn with
  | h f =>
    induction y using Quotient.inductionOn with
    | h g =>
      rw [← mk_mul f g, orderAt_mk, orderAt_mk, orderAt_mk]
      unfold analyticOrd
      have hfun : (fun z : ℂ => (MeroFun.mulFun f g).toFun ((φ P).symm z)) =
          (fun z : ℂ => f.toFun ((φ P).symm z)) *
            (fun z : ℂ => g.toFun ((φ P).symm z)) := rfl
      rw [hfun]
      exact meromorphicOrderAt_mul (f.meromorphic P) (g.meromorphic P)

lemma orderAt_inv (P : X) (x : MeroField X) :
    orderAt P x⁻¹ = -orderAt P x := by
  induction x using Quotient.inductionOn with
  | h f =>
    rw [← mk_inv f, orderAt_mk, orderAt_mk]
    unfold analyticOrd
    have hfun : (fun z : ℂ => (MeroFun.invFun f).toFun ((φ P).symm z)) =
        (fun z : ℂ => f.toFun ((φ P).symm z))⁻¹ := rfl
    rw [hfun]
    exact meromorphicOrderAt_inv

lemma orderAt_eq_top_iff_zero (P : X) (x : MeroField X) :
    orderAt P x = ⊤ ↔ x = 0 := by
  constructor
  · induction x using Quotient.inductionOn with
    | h f =>
      intro htop
      rw [orderAt_mk] at htop
      have hzero : rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] 0 :=
        analyticOrd_eq_top_iff.mp htop
      change mk X f = mk X MeroFun.zeroFun
      apply mk_eq_of_germEq
      exact MeroFun.germEq_of_eventuallyEq hzero
  · intro hx
    rw [hx]
    exact orderAt_zero P

lemma orderAt_ne_top_of_ne_zero (P : X) {x : MeroField X} (hx : x ≠ 0) :
    orderAt P x ≠ ⊤ :=
  fun h => hx ((orderAt_eq_top_iff_zero P x).mp h)

lemma orderAtInt_coe (P : X) (x : MeroField X) (hx : orderAt P x ≠ ⊤) :
    (orderAtInt P x : WithTop ℤ) = orderAt P x := by
  unfold orderAtInt
  exact WithTop.coe_untop₀_of_ne_top hx

lemma orderAtInt_mul (P : X) {x y : MeroField X} (hx : x ≠ 0) (hy : y ≠ 0) :
    orderAtInt P (x * y) = orderAtInt P x + orderAtInt P y := by
  have hx' := orderAt_ne_top_of_ne_zero P hx
  have hy' := orderAt_ne_top_of_ne_zero P hy
  have hprod' : orderAt P (x * y) ≠ ⊤ := by
    apply orderAt_ne_top_of_ne_zero P
    exact mul_ne_zero hx hy
  apply WithTop.coe_inj.mp
  rw [WithTop.coe_add, orderAtInt_coe P (x * y) hprod',
    orderAtInt_coe P x hx', orderAtInt_coe P y hy', orderAt_mul]

lemma orderAtInt_inv (P : X) {x : MeroField X} (hx : x ≠ 0) :
    orderAtInt P x⁻¹ = -orderAtInt P x := by
  have hx' := orderAt_ne_top_of_ne_zero P hx
  have hinv' : orderAt P x⁻¹ ≠ ⊤ := by
    intro h
    exact (orderAt_ne_top_of_ne_zero P (inv_ne_zero hx)) h
  have hcast : ((-orderAtInt P x : ℤ) : WithTop ℤ) =
      -((orderAtInt P x : ℤ) : WithTop ℤ) := by push_cast; ring
  apply WithTop.coe_inj.mp
  rw [orderAtInt_coe P x⁻¹ hinv', orderAt_inv, hcast, orderAtInt_coe P x hx']

lemma orderAt_pow (P : X) (x : MeroField X) (n : ℕ) :
    orderAt P (x ^ n) = n • orderAt P x := by
  induction n with
  | zero => simp [orderAt_one]
  | succ n ih =>
      rw [pow_succ, orderAt_mul, ih, succ_nsmul]

lemma orderAtInt_pow (P : X) {x : MeroField X} (hx : x ≠ 0) (n : ℕ) :
    orderAtInt P (x ^ n) = n * orderAtInt P x := by
  induction n with
  | zero =>
      have : orderAtInt P (1 : MeroField X) = 0 := by
        unfold orderAtInt
        rw [orderAt_one]
        rfl
      simpa using this
  | succ n ih =>
      rw [pow_succ, orderAtInt_mul P (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

lemma orderAtInt_const_ne_zero (P : X) {c : ℂ} (hc : c ≠ 0) :
    orderAtInt P (const c) = 0 := by
  have hord : orderAt P (const c) = 0 := by
    rw [orderAt_const]
    simp [hc]
  unfold orderAtInt
  rw [hord]
  rfl

lemma orderAtInt_const_mul (P : X) {c : ℂ} (hc : c ≠ 0) (x : MeroField X) :
    orderAtInt P (const c * x) = orderAtInt P x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hconst_ne : const (X := X) c ≠ 0 := by
      intro h0
      have hord : orderAt P (const (X := X) c) = 0 := by
        rw [orderAt_const]
        simp [hc]
      rw [h0, orderAt_zero] at hord
      exact WithTop.top_ne_coe hord
    rw [orderAtInt_mul P (x := const (X := X) c) (y := x) hconst_ne hx,
      orderAtInt_const_ne_zero P (X := X) hc]
    ring


/-- A meromorphic function of nonnegative order at `P` has an analytic extension across the
chart centre. -/
lemma exists_analytic_extension (P : X) (f : MeroFun X)
    (h0 : (0 : WithTop ℤ) ≤ analyticOrd f.toFun P) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (ctr P) ∧
      rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] G := by
  let c := ctr P
  let H : ℂ → ℂ := rd f.toFun P
  have hM : MeromorphicAt H c := f.meromorphic P
  have h0' : (0 : WithTop ℤ) ≤ meromorphicOrderAt H c := h0
  by_cases htop : meromorphicOrderAt H c = ⊤
  · exact ⟨0, analyticAt_const, meromorphicOrderAt_eq_top_iff.mp htop⟩
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hn0 : 0 ≤ n := by
      rw [← hn] at h0'
      exact_mod_cast h0'
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    obtain ⟨G, hG, -, hev⟩ := (meromorphicOrderAt_eq_int_iff hM).1 hn.symm
    have h1 : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (k : ℤ)) c := by
      simp_rw [zpow_natCast]
      exact (analyticAt_id.sub analyticAt_const).pow k
    refine ⟨fun z => (z - c) ^ (k : ℤ) • G z, h1.smul hG, ?_⟩
    exact hev

/-- The value at `P` of a representative, obtained by analytic continuation. -/
noncomputable def evalAtRep (P : X) (f : MeroFun X) : ℂ :=
  if h : (0 : WithTop ℤ) ≤ analyticOrd f.toFun P then
    (Classical.choose (exists_analytic_extension P f h)) (ctr P)
  else 0

lemma evalAtRep_eq_of_analyticAt (P : X) (f : MeroFun X)
    (hG : AnalyticAt ℂ (rd f.toFun P) (ctr P)) :
    evalAtRep P f = f.toFun P := by
  have h0 : (0 : WithTop ℤ) ≤ analyticOrd f.toFun P := by
    unfold analyticOrd
    exact hG.meromorphicOrderAt_nonneg
  unfold evalAtRep
  rw [dif_pos h0]
  let G := Classical.choose (exists_analytic_extension P f h0)
  have hspec := Classical.choose_spec (exists_analytic_extension P f h0)
  have hGeq : G =ᶠ[𝓝[≠] (ctr P)] rd f.toFun P := hspec.2.symm
  have hval : G (ctr P) = rd f.toFun P (ctr P) :=
    tendsto_nhds_unique_of_eventuallyEq
      (hspec.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hGeq
  change G (ctr P) = f.toFun P
  rw [hval]
  change f.toFun ((φ P).symm (ctr P)) = f.toFun P
  rw [extChartAt_to_inv (I := 𝓘(ℂ)) P]

lemma evalAtRep_congr {P : X} {f g : MeroFun X} (hfg : MeroFun.GermEq f g) :
    evalAtRep P f = evalAtRep P g := by
  have hord : analyticOrd f.toFun P = analyticOrd g.toFun P :=
    analyticOrd_congr_zero hfg P
  by_cases h0f : (0 : WithTop ℤ) ≤ analyticOrd f.toFun P
  · have h0g : (0 : WithTop ℤ) ≤ analyticOrd g.toFun P := by rwa [← hord]
    unfold evalAtRep
    rw [dif_pos h0f, dif_pos h0g]
    let Gf := Classical.choose (exists_analytic_extension P f h0f)
    let Gg := Classical.choose (exists_analytic_extension P g h0g)
    have hf := Classical.choose_spec (exists_analytic_extension P f h0f)
    have hg := Classical.choose_spec (exists_analytic_extension P g h0g)
    have hfGf : rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] Gf := hf.2
    have hgGg : rd g.toFun P =ᶠ[𝓝[≠] (ctr P)] Gg := hg.2
    have heq : Gf =ᶠ[𝓝[≠] (ctr P)] Gg := by
      filter_upwards [hfGf, hgGg, hfg P] with z hfz hgz hfgz
      have hfz' : rd f.toFun P z = Gf z := hfz
      have hgz' : rd g.toFun P z = Gg z := hgz
      rw [← hfz', hfgz, hgz']
    exact tendsto_nhds_unique_of_eventuallyEq
      (hf.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) heq
  · have h0g : ¬ (0 : WithTop ℤ) ≤ analyticOrd g.toFun P := by rwa [← hord]
    unfold evalAtRep
    rw [dif_neg h0f, dif_neg h0g]

/-- Evaluation at a point `P` of a global meromorphic function regular at `P`.  The value is
the analytic continuation to the chart centre; it is independent of the representative. -/
noncomputable def evalAtPoint (P : X) : MeroField X → ℂ :=
  Quotient.lift (evalAtRep P) (fun _ _ h => evalAtRep_congr h)

@[simp] lemma evalAtPoint_mk (P : X) (f : MeroFun X) :
    evalAtPoint P (mk X f) = evalAtRep P f := rfl

lemma evalAtPoint_mk_eq_of_analyticAt (P : X) (f : MeroFun X)
    (hG : AnalyticAt ℂ (rd f.toFun P) (ctr P)) :
    evalAtPoint P (mk X f) = f.toFun P := by
  rw [evalAtPoint_mk]
  exact evalAtRep_eq_of_analyticAt P f hG

lemma evalAtPoint_const (P : X) (c : ℂ) :
    evalAtPoint P (const c) = c := by
  change evalAtPoint P (mk X (MeroFun.const c)) = c
  rw [evalAtPoint_mk_eq_of_analyticAt P (MeroFun.const c) analyticAt_const]
  rfl

lemma evalAtPoint_eq_of_analyticAt_rep (P : X) {f : MeroFun X}
    (hG : AnalyticAt ℂ (rd f.toFun P) (ctr P)) :
    evalAtPoint P (mk X f) = f.toFun P :=
  evalAtPoint_mk_eq_of_analyticAt P f hG

/-- If a representative agrees off the centre with an analytic function `G`, its value is
`G` at the centre. -/
lemma evalAtRep_eq_of_eventuallyEq_analytic (P : X) (f : MeroFun X)
    {G : ℂ → ℂ} (hG : AnalyticAt ℂ G (ctr P))
    (h : rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] G) : evalAtRep P f = G (ctr P) := by
  have h0 : (0 : WithTop ℤ) ≤ analyticOrd f.toFun P := by
    unfold analyticOrd
    rw [meromorphicOrderAt_congr h]
    exact hG.meromorphicOrderAt_nonneg
  unfold evalAtRep
  rw [dif_pos h0]
  let H := Classical.choose (exists_analytic_extension P f h0)
  have hspec := Classical.choose_spec (exists_analytic_extension P f h0)
  have hH : rd f.toFun P =ᶠ[𝓝[≠] (ctr P)] H := hspec.2
  have hHeq : H =ᶠ[𝓝[≠] (ctr P)] G := by
    filter_upwards [hH, h] with z hz hzG
    rw [← hz, hzG]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hspec.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hHeq
end OrderEval

/-! ## Local order behaviour and finiteness of the pole set -/

section LocalOrder

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]

/-- Analyticity of the transition between two canonical charts. -/
private lemma analyticAt_transition (P Q : X) {w : ℂ}
    (hw : w ∈ (φ Q).target)
    (hx : (φ Q).symm w ∈ (φ P).source) :
    AnalyticAt ℂ (φ P ∘ (φ Q).symm) w := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ)) (n := ω) P Q
  have hsrc : ((φ Q).symm ≫ φ P).source ∈ 𝓝 w := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hw) ?_
    exact (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hx)
  exact (hcd.contDiffAt hsrc).analyticAt

private lemma analyticOrd_nonneg_of_eventuallyEq_analytic {P : X} {f0 : MeroFun X}
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (ctr P))
    (hev : rd f0.toFun P =ᶠ[𝓝[≠] (ctr P)] H) :
    (0 : WithTop ℤ) ≤ analyticOrd f0.toFun P := by
  unfold analyticOrd
  rw [meromorphicOrderAt_congr hev]
  exact hH.meromorphicOrderAt_nonneg

/-- Near a point where a meromorphic function has nonnegative order, it has nonnegative
order on a neighbourhood. -/
lemma exists_open_orderAt_nonneg (P : X) (x : MeroField X)
    (hP : (0 : WithTop ℤ) ≤ orderAt P x) :
    ∃ U : Set X, IsOpen U ∧ P ∈ U ∧ ∀ Q ∈ U, (0 : WithTop ℤ) ≤ orderAt Q x := by
  classical
  induction x using Quotient.inductionOn with
  | h f0 =>
    let c := ctr P
    have h0 : (0 : WithTop ℤ) ≤ analyticOrd f0.toFun P := hP
    obtain ⟨G, hGan, hGev⟩ := exists_analytic_extension P f0 h0
    -- choose a ball around the centre on which `G` is analytic and agrees with the reading
    have hGev_nhds : ∀ᶠ z in 𝓝 c, z ≠ c → rd f0.toFun P z = G z := by
      have htmp : ∀ᶠ z in 𝓝[≠] c, rd f0.toFun P z = G z := hGev
      rw [eventually_nhdsWithin_iff] at htmp
      exact htmp
    have hev : ∀ᶠ z in 𝓝 c,
        z ∈ (φ P).target ∧ AnalyticAt ℂ G z ∧ (z ≠ c → rd f0.toFun P z = G z) := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) P,
        hGan.eventually_analyticAt, hGev_nhds] with z hzt hzG hzeq
      exact ⟨hzt, hzG, hzeq⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let U : Set X := (φ P).source ∩ (φ P) ⁻¹' Metric.ball c r
    have hUopen : IsOpen U :=
      isOpen_extChartAt_preimage' (I := 𝓘(ℂ)) P Metric.isOpen_ball
    refine ⟨U, hUopen, ⟨mem_extChartAt_source P, Metric.mem_ball_self hr⟩, ?_⟩
    intro Q hQ
    rcases hQ with ⟨hQsrc, hQball⟩
    by_cases hQP : Q = P
    · subst hQP; exact hP
    have hz0_ne : φ P Q ≠ c := by
      intro hz
      apply hQP
      exact (φ P).injOn hQsrc (mem_extChartAt_source P) (by simpa [c, ctr] using hz)
    have hz0_ball : φ P Q ∈ Metric.ball c r := hQball
    have hGz0 : AnalyticAt ℂ G (φ P Q) := (hball _ hz0_ball).2.1
    -- the reading at Q agrees with the analytic function `G ∘ transition`
    have htrans_cont : Tendsto (fun w : ℂ => (φ Q).symm w) (𝓝 (ctr Q)) (𝓝 Q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
      exact h
    have hsrcP : ∀ᶠ w in 𝓝 (ctr Q), (φ Q).symm w ∈ (φ P).source := by
      apply htrans_cont.eventually
      exact extChartAt_source_mem_nhds' (I := 𝓘(ℂ)) hQsrc
    have hφ_cont : Tendsto (φ P) (𝓝 Q) (𝓝 (φ P Q)) :=
      (continuousAt_extChartAt' hQsrc).tendsto
    have hcoord_cont : Tendsto (fun w : ℂ => φ P ((φ Q).symm w)) (𝓝 (ctr Q))
        (𝓝 (φ P Q)) := hφ_cont.comp htrans_cont
    have hcoord_ball : ∀ᶠ w in 𝓝 (ctr Q),
        φ P ((φ Q).symm w) ∈ Metric.ball c r :=
      hcoord_cont.eventually (Metric.isOpen_ball.mem_nhds hz0_ball)
    have hcoord_ne : ∀ᶠ w in 𝓝 (ctr Q), φ P ((φ Q).symm w) ≠ c := by
      have hcompl : ({c}ᶜ : Set ℂ) ∈ 𝓝 (φ P Q) :=
        isOpen_compl_singleton.mem_nhds hz0_ne
      filter_upwards [hcoord_cont.eventually hcompl] with w hw
      simpa using hw
    have heqQ : rd f0.toFun Q =ᶠ[𝓝[≠] (ctr Q)]
        (fun w : ℂ => G (φ P ((φ Q).symm w))) := by
      filter_upwards [hsrcP.filter_mono nhdsWithin_le_nhds,
        hcoord_ball.filter_mono nhdsWithin_le_nhds,
        hcoord_ne.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (a := ctr Q) (s := ({ctr Q} : Set ℂ)ᶜ)]
        with w hw_src hw_ball hw_ne hw_ne_center
      have hw_ball_info := (hball _ hw_ball).2.2 hw_ne
      rw [rd_eq_comp (g := f0.toFun) hw_src]
      exact hw_ball_info
    -- analyticity of the right-hand side
    have hTan : AnalyticAt ℂ (φ P ∘ (φ Q).symm) (ctr Q) := by
      apply analyticAt_transition P Q (mem_extChartAt_target Q)
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
      exact hQsrc
    have hTanVal : (φ P ∘ (φ Q).symm) (ctr Q) = φ P Q := by
      show φ P ((φ Q).symm (ctr Q)) = φ P Q
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    have hHan : AnalyticAt ℂ (fun w : ℂ => G (φ P ((φ Q).symm w))) (ctr Q) := by
      have hGcomp : AnalyticAt ℂ (G ∘ (φ P ∘ (φ Q).symm)) (ctr Q) := by
        apply AnalyticAt.comp ?_ hTan
        rw [hTanVal]
        exact hGz0
      simpa [Function.comp_def] using hGcomp
    change (0 : WithTop ℤ) ≤ analyticOrd f0.toFun Q
    exact analyticOrd_nonneg_of_eventuallyEq_analytic hHan heqQ

/-- Away from a pole, a meromorphic function has nonnegative order on a neighbourhood. -/
lemma exists_open_orderAt_nonneg_of_neg (P : X) (x : MeroField X)
    (hP : orderAt P x < 0) :
    ∃ U : Set X, IsOpen U ∧ P ∈ U ∧
      ∀ Q ∈ U, Q ≠ P → (0 : WithTop ℤ) ≤ orderAt Q x := by
  classical
  induction x using Quotient.inductionOn with
  | h f0 =>
    change analyticOrd f0.toFun P < 0 at hP
    let c := ctr P
    let H : ℂ → ℂ := rd f0.toFun P
    have hM : MeromorphicAt H c := f0.meromorphic P
    have hPne_top : orderAt P (mk X f0) ≠ ⊤ := by
      intro htop
      rw [orderAt_eq_top_iff_zero] at htop
      have htop' : orderAt P (mk X f0) = ⊤ := by rw [htop]; exact orderAt_zero P
      have hord : analyticOrd f0.toFun P = orderAt P (mk X f0) := rfl
      have htop'' : analyticOrd f0.toFun P = ⊤ := by rw [hord, htop']
      rw [htop''] at hP
      exact absurd hP (not_lt_of_ge (le_top : (0 : WithTop ℤ) ≤ ⊤))
    have htop : meromorphicOrderAt H c ≠ ⊤ := by
      intro h
      apply hPne_top
      have hord : analyticOrd f0.toFun P = orderAt P (mk X f0) := rfl
      rw [← hord]
      unfold analyticOrd
      exact h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hn_neg : n < 0 := by
      have hle : (n : WithTop ℤ) < 0 := by
        unfold analyticOrd at hP
        rw [hn]
        exact hP
      exact_mod_cast hle
    obtain ⟨G, hGan, hGne, hGev⟩ := (meromorphicOrderAt_eq_int_iff hM).1 hn.symm
    have hGev_nhds : ∀ᶠ z in 𝓝 c, z ≠ c → H z = (z - c) ^ n * G z := by
      have htmp : ∀ᶠ z in 𝓝[≠] c, H z = (z - c) ^ n * G z := by
        filter_upwards [hGev] with z hz
        simpa [smul_eq_mul] using hz
      rw [eventually_nhdsWithin_iff] at htmp
      exact htmp
    have hev : ∀ᶠ z in 𝓝 c,
        z ∈ (φ P).target ∧ AnalyticAt ℂ G z ∧ G z ≠ 0 ∧
          (z ≠ c → H z = (z - c) ^ n * G z) := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) P,
        hGan.eventually_analyticAt, hGan.continuousAt.eventually_ne hGne, hGev_nhds]
        with z hzt hzG hzGne hzeq
      exact ⟨hzt, hzG, hzGne, hzeq⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let U : Set X := (φ P).source ∩ (φ P) ⁻¹' Metric.ball c r
    have hUopen : IsOpen U :=
      isOpen_extChartAt_preimage' (I := 𝓘(ℂ)) P Metric.isOpen_ball
    refine ⟨U, hUopen, ⟨mem_extChartAt_source P, Metric.mem_ball_self hr⟩, ?_⟩
    intro Q hQ hQP
    rcases hQ with ⟨hQsrc, hQball⟩
    change (0 : WithTop ℤ) ≤ orderAt Q (mk X f0)
    change (0 : WithTop ℤ) ≤ analyticOrd f0.toFun Q
    have hz0_ne : φ P Q ≠ c := by
      intro hz
      apply hQP
      exact (φ P).injOn hQsrc (mem_extChartAt_source P) (by simpa [c, ctr] using hz)
    have hGz0 : AnalyticAt ℂ G (φ P Q) := (hball _ hQball).2.1
    have hGz0_ne : G (φ P Q) ≠ 0 := (hball _ hQball).2.2.1
    have htrans_cont : Tendsto (fun w : ℂ => (φ Q).symm w) (𝓝 (ctr Q)) (𝓝 Q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
      exact h
    have hsrcP : ∀ᶠ w in 𝓝 (ctr Q), (φ Q).symm w ∈ (φ P).source := by
      apply htrans_cont.eventually
      exact extChartAt_source_mem_nhds' (I := 𝓘(ℂ)) hQsrc
    have hφ_cont : Tendsto (φ P) (𝓝 Q) (𝓝 (φ P Q)) :=
      (continuousAt_extChartAt' hQsrc).tendsto
    have hcoord_cont : Tendsto (fun w : ℂ => φ P ((φ Q).symm w)) (𝓝 (ctr Q))
        (𝓝 (φ P Q)) := hφ_cont.comp htrans_cont
    have hcoord_ball : ∀ᶠ w in 𝓝 (ctr Q),
        φ P ((φ Q).symm w) ∈ Metric.ball c r :=
      hcoord_cont.eventually (Metric.isOpen_ball.mem_nhds hQball)
    have hcoord_ne : ∀ᶠ w in 𝓝 (ctr Q), φ P ((φ Q).symm w) ≠ c := by
      have hcompl : ({c}ᶜ : Set ℂ) ∈ 𝓝 (φ P Q) :=
        isOpen_compl_singleton.mem_nhds hz0_ne
      filter_upwards [hcoord_cont.eventually hcompl] with w hw
      simpa using hw
    have heqQ : rd f0.toFun Q =ᶠ[𝓝[≠] (ctr Q)]
        (fun w : ℂ =>
          (φ P ((φ Q).symm w) - c) ^ n * G (φ P ((φ Q).symm w))) := by
      filter_upwards [hsrcP.filter_mono nhdsWithin_le_nhds,
        hcoord_ball.filter_mono nhdsWithin_le_nhds,
        hcoord_ne.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (a := ctr Q) (s := ({ctr Q} : Set ℂ)ᶜ)]
        with w hw_src hw_ball hw_ne hw_ne_center
      rw [rd_eq_comp (g := f0.toFun) hw_src]
      exact (hball _ hw_ball).2.2.2 hw_ne
    have hTan : AnalyticAt ℂ (φ P ∘ (φ Q).symm) (ctr Q) := by
      apply analyticAt_transition P Q (mem_extChartAt_target Q)
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
      exact hQsrc
    have hTanVal : (φ P ∘ (φ Q).symm) (ctr Q) = φ P Q := by
      show φ P ((φ Q).symm (ctr Q)) = φ P Q
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    have hsuban : AnalyticAt ℂ (fun w : ℂ =>
        (φ P ∘ (φ Q).symm) w - c) (ctr Q) := hTan.sub analyticAt_const
    have hsubne : (φ P ∘ (φ Q).symm) (ctr Q) - c ≠ 0 := by
      rw [hTanVal]; exact sub_ne_zero.mpr hz0_ne
    have hGcomp : AnalyticAt ℂ (G ∘ (φ P ∘ (φ Q).symm)) (ctr Q) := by
      apply AnalyticAt.comp ?_ hTan
      rw [hTanVal]
      exact hGz0
    have hHan : AnalyticAt ℂ (fun w : ℂ =>
        (φ P ((φ Q).symm w) - c) ^ n * G (φ P ((φ Q).symm w))) (ctr Q) := by
      have hpow : AnalyticAt ℂ (fun w : ℂ =>
          ((φ P ∘ (φ Q).symm) w - c) ^ n) (ctr Q) :=
        hsuban.zpow hsubne
      have hGcomp' : AnalyticAt ℂ (fun w : ℂ =>
          G ((φ P ∘ (φ Q).symm) w)) (ctr Q) := by
        simpa [Function.comp_def] using hGcomp
      exact hpow.mul hGcomp'
    exact analyticOrd_nonneg_of_eventuallyEq_analytic hHan heqQ

end LocalOrder

/-! ## Finiteness of the pole set and sections of `O_X(D)` -/

section PolesAndSections

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- The set of poles of a nonzero global meromorphic function is finite. -/
lemma finite_poles (f : MeroField X) : {P : X | orderAt P f < 0}.Finite := by
  classical
  have hcover : ∀ P : X, ∃ U : Set X, IsOpen U ∧ P ∈ U ∧
      ∀ Q ∈ U, Q ≠ P → (0 : WithTop ℤ) ≤ orderAt Q f := by
    intro P
    by_cases hP : orderAt P f < 0
    · exact exists_open_orderAt_nonneg_of_neg P f hP
    · have hP0 : (0 : WithTop ℤ) ≤ orderAt P f := le_of_not_gt hP
      obtain ⟨U, hUo, hPU, hUord⟩ := exists_open_orderAt_nonneg P f hP0
      exact ⟨U, hUo, hPU, fun Q hQ _ => hUord Q hQ⟩
  choose U hU using hcover
  have hUopen : ∀ P : X, IsOpen (U P) := fun P => (hU P).1
  have hPU : ∀ P : X, P ∈ U P := fun P => (hU P).2.1
  have hUprop : ∀ P Q : X, Q ∈ U P → Q ≠ P → (0 : WithTop ℤ) ≤ orderAt Q f :=
    fun P Q hQ hne => (hU P).2.2 Q hQ hne
  have hcov : (Set.univ : Set X) ⊆ ⋃ P : X, U P := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hPU x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hcov
  refine (t.finite_toSet).subset ?_
  intro Q hQ
  have hQmem : Q ∈ (Set.univ : Set X) := trivial
  have hmem := ht hQmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨P, hPt, hQU⟩ := hmem
  have hQP : Q = P := by
    by_contra hne
    have hnonneg := hUprop P Q hQU hne
    exact not_lt_of_ge hnonneg hQ
  rw [hQP]
  exact hPt

/-- A global section of `O_X(D)` as a meromorphic function. -/
noncomputable def sectionMeroFun (D : AnalyticDivisor X)
    (s : ODSection D (⊤ : Opens X)) : MeroFun X where
  toFun := s.total
  meromorphic := fun P => by
    change MeromorphicAt (holoRead (punctured D (⊤ : Opens X)) P s.toHolo)
      (extChartAt 𝓘(ℂ) P P)
    exact s.meromorphic P trivial

/-- The class of a global section of `O_X(D)` in `MeroField X`. -/
noncomputable def sectionClass (D : AnalyticDivisor X)
    (s : ODSection D (⊤ : Opens X)) : MeroField X :=
  mk X (sectionMeroFun D s)

lemma orderAt_sectionClass_of_not_mem_support {D : AnalyticDivisor X}
    {s : ODSection D (⊤ : Opens X)} {P : X} (hP : P ∉ D.support) :
    (0 : WithTop ℤ) ≤ orderAt P (sectionClass D s) := by
  change (0 : WithTop ℤ) ≤ analyticOrd (sectionMeroFun D s).toFun P
  unfold analyticOrd
  change (0 : WithTop ℤ) ≤
    meromorphicOrderAt (fun z : ℂ => s.total ((φ P).symm z)) (ctr P)
  have hmem : P ∈ (punctured D (⊤ : Opens X) : Set X) := ⟨trivial, hP⟩
  have hAn : AnalyticAt ℂ (holoRead (punctured D (⊤ : Opens X)) P s.toHolo)
      (ctr P) := analyticAt_holoRead P s.toHolo hmem
  have hfun : (fun z : ℂ => s.total ((φ P).symm z)) =
      holoRead (punctured D (⊤ : Opens X)) P s.toHolo := rfl
  rw [hfun]
  exact hAn.meromorphicOrderAt_nonneg

/-- A section of `O_X(E)` with a nonzero principal part at `P` (for `E(P) > 0`) has a pole at
`P`. -/
lemma orderAt_lt_zero_of_principalPartValueAt_ne_zero {E : AnalyticDivisor X} {P : X}
    {s : ODSection E (⊤ : Opens X)} (hEpos : 0 < E P)
    (hpp : (principalPartValueAt E P (⊤ : Opens X) s).1 ≠ 0) :
    orderAt P (sectionClass E s) < 0 := by
  classical
  by_contra hnot
  have hnonneg : (0 : WithTop ℤ) ≤ orderAt P (sectionClass E s) := le_of_not_gt hnot
  let f0 := sectionMeroFun E s
  have h0 : (0 : WithTop ℤ) ≤ analyticOrd f0.toFun P := hnonneg
  obtain ⟨G, hGan, hGev⟩ := exists_analytic_extension P f0 h0
  let c := ctr P
  let g := principalPartExtensionAt E P (⊤ : Opens X) s trivial
  have hgspec := principalPartExtensionAt_spec E P (⊤ : Opens X) s trivial
  have hgAn : AnalyticAt ℂ g c := hgspec.1
  have hgEq : g =ᶠ[𝓝[≠] c] fun z : ℂ =>
      (z - c) ^ (E P) * G z := by
    filter_upwards [hgspec.2, hGev] with z hz hzG
    have hchart : g z = chartExpr E (⊤ : Opens X) s.toHolo P z := hz
    -- `rd f0 P` is `holoRead`, and agrees with `G` at `z`
    have hrd : rd f0.toFun P z = holoRead (punctured E (⊤ : Opens X)) P s.toHolo z := rfl
    have hzG' : holoRead (punctured E (⊤ : Opens X)) P s.toHolo z = G z := by
      rw [← hrd]
      exact hzG
    rw [hchart]
    simp only [chartExpr]
    rw [hzG']
  have hpowAn : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (E P)) c :=
    (analyticAt_id.sub analyticAt_const).zpow_nonneg (le_of_lt hEpos)
  have hprodAn : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (E P) * G z) c :=
    hpowAn.mul hGan
  have hvalEq : g c = ((c - c) ^ (E P) * G c) :=
    tendsto_nhds_unique_of_eventuallyEq
      (hgAn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hprodAn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hgEq
  have hgc : g c = (principalPartValueAt E P (⊤ : Opens X) s).1 := by
    rw [principalPartValueAt_of_mem E P (⊤ : Opens X) s trivial]
  have hprod0 : ((c - c) ^ (E P) * G c) = 0 := by
    have hne : E P ≠ 0 := ne_of_gt hEpos
    simp [zero_zpow _ hne]
  rw [hprod0] at hvalEq
  exact hpp (by rw [← hgc]; exact hvalEq)

/-- A section of `O_X(D)` with nonzero principal part at `P` has a pole only at `P`. -/
lemma orderAt_sectionClass_nonneg_of_ne {E : AnalyticDivisor X} {P Q : X}
    {s : ODSection E (⊤ : Opens X)} (hE : ∀ Q ≠ P, E Q = 0) (hQP : Q ≠ P) :
    (0 : WithTop ℤ) ≤ orderAt Q (sectionClass E s) := by
  apply orderAt_sectionClass_of_not_mem_support
  rw [Finsupp.mem_support_iff, hE Q hQP]
  simp

end PolesAndSections

/-! ## Linear dependence of functions with bounded poles -/

section LinearDependence

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

private lemma exists_rep_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (g : ι → MeroFun X) :
    ∃ h : MeroFun X, mk X h = ∑ i ∈ s, c i • mk X (g i) ∧
      h.toFun = fun x => ∑ i ∈ s, c i * (g i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨MeroFun.zeroFun, ?_, ?_⟩
      · exact mk_zero (X := X)
      · funext x
        simp [MeroFun.zeroFun, MeroFun.const]
  | insert a s ha ih =>
      obtain ⟨h, hh, hfun⟩ := ih
      let h' : MeroFun X :=
        MeroFun.addFun (MeroFun.smulFun (c a) (g a)) h
      refine ⟨h', ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        change mk X (MeroFun.smulFun (c a) (g a)) + mk X h =
          c a • mk X (g a) + ∑ i ∈ s, c i • mk X (g i)
        rw [hh, ← mk_smul]
      · funext x
        simp only [h', MeroFun.addFun, MeroFun.smulFun, hfun]
        rw [Finset.sum_insert ha]

/-- A family of meromorphic functions with poles bounded by an effective divisor `D` is
linearly dependent as soon as its cardinality exceeds `deg D + 1`. -/
lemma linear_dependence_of_card_gt {ι : Type*} [Fintype ι]
    (D : X →₀ ℕ) (f : ι → MeroField X)
    (hord : ∀ i Q, ((-(D Q : ℤ) : ℤ) : WithTop ℤ) ≤ orderAt Q (f i))
    (hcard : (D.sum fun _ n => n) + 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∑ i, c i • f i = 0 := by
  classical
  let g : ι → MeroFun X := fun i => Quotient.out (f i)
  have hgmk : ∀ i, mk X (g i) = f i := by
    intro i
    exact Quotient.out_eq (f i)
  have hψ : ∀ i Q, MeromorphicAt
      (fun z : ℂ => (g i).toFun ((extChartAt 𝓘(ℂ) Q).symm z))
      (extChartAt 𝓘(ℂ) Q Q) := fun i Q => (g i).meromorphic Q
  have hord' : ∀ i Q, ((-(D Q : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => (g i).toFun ((extChartAt 𝓘(ℂ) Q).symm z))
        (extChartAt 𝓘(ℂ) Q Q) := by
    intro i Q
    have h1 := hord i Q
    change ((-(D Q : ℤ) : ℤ) : WithTop ℤ) ≤ analyticOrd (g i).toFun Q
    rw [← orderAt_mk Q (g i), hgmk i]
    exact h1
  obtain ⟨c, hcne, hrel⟩ :=
    Manifold.exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card
      (M := X) D (fun i => (g i).toFun) hψ hord' hcard
  obtain ⟨h, hh, hfun⟩ := exists_rep_sum_smul Finset.univ c g
  -- `h` has germ zero at any point, so its class is zero
  have hzero_mk : mk X h = 0 := by
    classical
    obtain ⟨P₀⟩ := (inferInstance : Nonempty X)
    have hrel0 := hrel P₀
    have hzero : rd h.toFun P₀ =ᶠ[𝓝[≠] (ctr P₀)] 0 := by
      have hrel0' : (fun z : ℂ => ∑ i, c i * (g i).toFun ((φ P₀).symm z))
          =ᶠ[𝓝[≠] (ctr P₀)] 0 := hrel0
      filter_upwards [hrel0'] with z hz
      simp only [rd, hfun]
      exact hz
    have hzeroOne : MeroFun.GermEq h MeroFun.zeroFun := by
      apply MeroFun.germEq_of_eventuallyEq (P₀ := P₀)
      have hz' : rd h.toFun P₀ =ᶠ[𝓝[≠] (ctr P₀)]
          rd MeroFun.zeroFun.toFun P₀ := by
        filter_upwards [hzero] with z hz
        simpa [MeroFun.zeroFun, MeroFun.const, rd] using hz
      exact hz'
    calc
      mk X h = mk X MeroFun.zeroFun := mk_eq_of_germEq hzeroOne
      _ = 0 := rfl
  refine ⟨c, hcne, ?_⟩
  calc
    ∑ i, c i • f i = ∑ i, c i • mk X (g i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgmk i]
    _ = mk X h := by
      have := hh.symm
      simpa using this
    _ = 0 := hzero_mk

end LinearDependence

/-! ## The field of meromorphic functions is a one-variable function field -/

section FunctionField

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- Any `m+1` elements of `MeroField X` are linearly dependent over `ℂ(x)` when `x` has a
pole of order `m` at `P₀` and no other poles. -/
private lemma dependent_over_adjoin {P₀ : X} {x : MeroField X}
    (hx : Transcendental ℂ x) (m : ℕ) (hm : 0 < m)
    (hx_away : ∀ Q : X, Q ≠ P₀ → (0 : WithTop ℤ) ≤ orderAt Q x)
    (hxP : orderAt P₀ x = (-(m : ℤ) : WithTop ℤ)) :
    ∀ f : Fin (m + 1) → MeroField X,
      (∀ i, f i ≠ 0) →
      ∃ r : Fin (m + 1) → IntermediateField.adjoin ℂ ({x} : Set (MeroField X)),
        (∃ i, r i ≠ 0) ∧ ∑ i, r i • f i = 0 := by
  classical
  intro f hfne
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h : (⊤ : WithTop ℤ) = orderAt P₀ x := by rw [hx0, orderAt_zero]
    rw [hxP] at h
    have h' : (⊤ : WithTop ℤ) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      simpa using h
    exact WithTop.top_ne_coe h'
  let B : X →₀ ℕ := Finsupp.single P₀ m
  have hB_apply : ∀ Q : X, B Q = if Q = P₀ then m else 0 := by
    intro Q
    by_cases h : Q = P₀
    · subst h; simp [B]
    · have h' : P₀ ≠ Q := Ne.symm h
      simp [B, h, h']
  -- the pole divisor bound for the finite family
  let Dfun : X → ℕ := fun Q =>
    ∑ i : Fin (m + 1),
      if orderAt Q (f i) < 0 then (-orderAtInt Q (f i)).toNat else 0
  have hfinUnion : (⋃ i : Fin (m + 1), {Q : X | orderAt Q (f i) < 0}).Finite := by
    haveI : Finite (Fin (m + 1)) := inferInstance
    exact Set.finite_iUnion (fun i => finite_poles (f i))
  have hsuppD : (Function.support Dfun).Finite := by
    apply hfinUnion.subset
    intro Q hQ
    simp only [Function.mem_support] at hQ
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    by_contra hall
    apply hQ
    simp only [Dfun]
    apply Finset.sum_eq_zero
    intro i _
    have hnot : ¬ orderAt Q (f i) < 0 := fun h => hall ⟨i, h⟩
    simp [hnot]
  let D : X →₀ ℕ := Finsupp.ofSupportFinite Dfun hsuppD
  have hD_apply : ∀ Q : X, D Q = Dfun Q := fun Q => rfl
  have hDbound_int : ∀ i Q, -(D Q : ℤ) ≤ orderAtInt Q (f i) := by
    intro i Q
    by_cases hneg : orderAt Q (f i) < 0
    · have hne := orderAt_ne_top_of_ne_zero Q (hfne i)
      have hcoe : (orderAtInt Q (f i) : WithTop ℤ) = orderAt Q (f i) :=
        orderAtInt_coe Q (f i) hne
      have hnegint : orderAtInt Q (f i) < 0 := by
        have hlt : (orderAtInt Q (f i) : WithTop ℤ) < 0 := by
          rw [hcoe]; exact hneg
        exact_mod_cast hlt
      have hterm_le : (-orderAtInt Q (f i)).toNat ≤ D Q := by
        rw [hD_apply]
        simp only [Dfun]
        have hle : (if orderAt Q (f i) < 0 then (-orderAtInt Q (f i)).toNat else 0) ≤
            ∑ j : Fin (m + 1),
              if orderAt Q (f j) < 0 then (-orderAtInt Q (f j)).toNat else 0 := by
          exact Finset.single_le_sum
            (f := fun j : Fin (m + 1) =>
              if orderAt Q (f j) < 0 then (-orderAtInt Q (f j)).toNat else 0)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        simpa [hneg] using hle
      have hcast : ((-orderAtInt Q (f i)).toNat : ℤ) = -orderAtInt Q (f i) := by
        rw [Int.toNat_of_nonneg]
        omega
      omega
    · have hnonneg : (0 : WithTop ℤ) ≤ orderAt Q (f i) := le_of_not_gt hneg
      have hne := orderAt_ne_top_of_ne_zero Q (hfne i)
      have hcoe : (orderAtInt Q (f i) : WithTop ℤ) = orderAt Q (f i) :=
        orderAtInt_coe Q (f i) hne
      have hnonnegint : 0 ≤ orderAtInt Q (f i) := by
        apply WithTop.coe_le_coe.mp
        rw [hcoe]
        exact hnonneg
      have hDnonneg : (0 : ℤ) ≤ D Q := by exact_mod_cast Nat.zero_le (D Q)
      omega
  -- the integer order bound for `x`
  have hxB_int : ∀ Q, -(B Q : ℤ) ≤ orderAtInt Q x := by
    intro Q
    by_cases hQP : Q = P₀
    · subst hQP
      have hxne := orderAt_ne_top_of_ne_zero Q hx_ne
      have hcoe : (orderAtInt Q x : WithTop ℤ) = orderAt Q x :=
        orderAtInt_coe Q x hxne
      have : (orderAtInt Q x : WithTop ℤ) = (-(m : ℤ) : WithTop ℤ) := by
        rw [hcoe, hxP]
      have hint : orderAtInt Q x = -(m : ℤ) := WithTop.coe_inj.mp this
      have hBQ : B Q = m := by simp [hB_apply]
      rw [hint, hBQ]
    · have hBQ : B Q = 0 := by simp [hB_apply, hQP]
      have hnonneg : (0 : WithTop ℤ) ≤ orderAt Q x := hx_away Q hQP
      have hne := orderAt_ne_top_of_ne_zero Q hx_ne
      have hcoe := orderAtInt_coe Q x hne
      have hnonnegint : 0 ≤ orderAtInt Q x := by
        apply WithTop.coe_le_coe.mp
        rw [hcoe]
        exact hnonneg
      rw [hBQ]
      simp
      exact hnonnegint
  let degD : ℕ := D.sum fun _ n => n
  let J : ℕ := degD
  let Dtot : X →₀ ℕ := D + Finsupp.single P₀ (J * m)
  have hDtot_apply : ∀ Q, Dtot Q = D Q + (if Q = P₀ then J * m else 0) := by
    intro Q
    by_cases h : Q = P₀
    · subst h; simp [Dtot, Finsupp.add_apply]
    · have h' : P₀ ≠ Q := Ne.symm h
      simp [Dtot, Finsupp.add_apply, h, h']
  have hDtot_sum : (Dtot.sum fun _ n => n) = degD + J * m := by
    simp only [Dtot, degD]
    rw [Finsupp.sum_add_index']
    · simp [Finsupp.sum_single_index]
    · intro _
      rfl
    · intro _ _ _
      rfl
  -- the family `f i * x^j`
  let F : Fin (m + 1) × Fin (J + 1) → MeroField X :=
    fun ij => f ij.1 * x ^ (ij.2 : ℕ)
  have hordF : ∀ ij Q, ((-(Dtot Q : ℤ) : ℤ) : WithTop ℤ) ≤ orderAt Q (F ij) := by
    intro ij Q
    rcases ij with ⟨i, j⟩
    have hxpow_ne : x ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hx_ne
    have hprod_ne : f i * x ^ (j : ℕ) ≠ 0 := mul_ne_zero (hfne i) hxpow_ne
    change ((-(Dtot Q : ℤ) : ℤ) : WithTop ℤ) ≤ orderAt Q (f i * x ^ (j : ℕ))
    rw [← orderAtInt_coe Q (f i * x ^ (j : ℕ)) (orderAt_ne_top_of_ne_zero Q hprod_ne)]
    apply WithTop.coe_le_coe.mpr
    have hmul : orderAtInt Q (f i * x ^ (j : ℕ)) =
        orderAtInt Q (f i) + orderAtInt Q (x ^ (j : ℕ)) :=
      orderAtInt_mul Q (hfne i) hxpow_ne
    have hpow : orderAtInt Q (x ^ (j : ℕ)) = (j : ℤ) * orderAtInt Q x := by
      rw [orderAtInt_pow Q _ (j : ℕ)]
      norm_cast
    have hpow_bound : (j : ℤ) * (-(B Q : ℤ)) ≤ orderAtInt Q (x ^ (j : ℕ)) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (hxB_int Q) (Nat.cast_nonneg _)
    have hmul_bound1 : -(D Q : ℤ) + (j : ℤ) * (-(B Q : ℤ)) ≤
        orderAtInt Q (f i) + orderAtInt Q (x ^ (j : ℕ)) := by
      have := hDbound_int i Q
      linarith
    have hbound1 : -(D Q : ℤ) + (j : ℤ) * (-(B Q : ℤ)) ≤
        orderAtInt Q (f i * x ^ (j : ℕ)) := by
      rw [hmul, hpow]
      have := hDbound_int i Q
      linarith [hpow_bound]
    have hJj : (j : ℕ) ≤ J := Nat.le_of_lt_succ j.isLt
    have hBnonneg : 0 ≤ B Q := Nat.zero_le _
    have hprod_le : (j : ℤ) * (B Q : ℤ) ≤ (J : ℤ) * (B Q : ℤ) := by
      have : (j : ℤ) ≤ (J : ℤ) := by exact_mod_cast hJj
      exact mul_le_mul_of_nonneg_right this (by exact_mod_cast hBnonneg)
    have hDtotQ : (Dtot Q : ℤ) = (D Q : ℤ) + (J : ℤ) * (B Q : ℤ) := by
      rw [hDtot_apply Q, hB_apply Q]
      by_cases hQ : Q = P₀
      · simp [hQ]
      · simp [hQ]
    have hle : -(Dtot Q : ℤ) ≤ orderAtInt Q (f i * x ^ (j : ℕ)) := by
      have hcalc : -(D Q : ℤ) + (j : ℤ) * (-(B Q : ℤ)) =
          -(D Q : ℤ) - (j : ℤ) * (B Q : ℤ) := by ring
      rw [hcalc] at hbound1
      rw [hDtotQ]
      linarith
    exact hle
  have hcard : (Dtot.sum fun _ n => n) + 1 < Fintype.card (Fin (m + 1) × Fin (J + 1)) := by
    rw [hDtot_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hJ : J = degD := rfl
    have hcalc2 : (m + 1) * (J + 1) = m * degD + m + degD + 1 := by
      rw [hJ]; ring
    rw [hcalc2, hJ]
    have hmul : degD * m = m * degD := Nat.mul_comm _ _
    omega
  obtain ⟨c, hcne, hrel⟩ := linear_dependence_of_card_gt Dtot F hordF hcard
  -- group the relation by `i`
  let rElem : Fin (m + 1) → MeroField X := fun i =>
    ∑ j : Fin (J + 1), c (i, j) • x ^ (j : ℕ)
  have hgroup : ∑ i : Fin (m + 1), rElem i * f i =
      ∑ p : Fin (m + 1) × Fin (J + 1), c p • F p := by
    calc
      ∑ i : Fin (m + 1), rElem i * f i =
          ∑ i : Fin (m + 1), ∑ j : Fin (J + 1), (c (i, j) • x ^ (j : ℕ)) * f i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [rElem, Finset.sum_mul]
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (J + 1), c (i, j) • (f i * x ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [← const_mul, ← const_mul]
        ring
      _ = ∑ p : Fin (m + 1) × Fin (J + 1), c p • F p := by
        rw [Fintype.sum_prod_type]
  -- membership in `ℂ(x)`
  let Kx := IntermediateField.adjoin ℂ ({x} : Set (MeroField X))
  have hmem_x : x ∈ Kx := IntermediateField.mem_adjoin_simple_self ℂ x
  have hmem_rElem : ∀ i, rElem i ∈ Kx := by
    intro i
    apply IntermediateField.sum_mem
    intro j _
    rw [← const_mul]
    apply IntermediateField.mul_mem
    · exact IntermediateField.algebraMap_mem Kx (c (i, j))
    · have hpow : x ^ (j : ℕ) ∈ Kx := by
        have h := Kx.pow_mem hmem_x (j : ℤ)
        simpa [zpow_natCast] using h
      exact hpow
  let r : Fin (m + 1) → Kx := fun i => ⟨rElem i, hmem_rElem i⟩
  have hrel_group : ∑ i, r i • f i = 0 := by
    have hsmul : ∀ i, r i • f i = rElem i * f i := by
      intro i
      rw [Algebra.smul_def]
      rfl
    simp_rw [hsmul]
    rw [hgroup]
    exact hrel
  -- find a nonzero coefficient
  have hexists_nonzero : ∃ i, r i ≠ 0 := by
    obtain ⟨p, hpne⟩ := Function.ne_iff.mp hcne
    rcases p with ⟨i, j⟩
    refine ⟨i, ?_⟩
    intro hri0
    have hmem0 : rElem i = 0 := by
      have := congrArg Subtype.val hri0
      simpa [r] using this
    -- `rElem i = ∑_j c (i,j) • x^j`; use transcendence of `x`
    let P : Polynomial ℂ := ∑ l : Fin (J + 1),
      Polynomial.C (c (i, l)) * Polynomial.X ^ (l : ℕ)
    have hPeval : Polynomial.aeval x P = rElem i := by
      simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      apply Finset.sum_congr rfl
      intro l _
      rw [← const_mul]
      rfl
    have hPne : P ≠ 0 := by
      intro hPzero
      have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (j : ℕ)) hPzero
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hcoeff
      have hsum_one : (∑ l : Fin (J + 1),
          if (j : ℕ) = (l : ℕ) then c (i, l) else 0) = c (i, j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          have hne : (j : ℕ) ≠ (l : ℕ) := fun h => hlj (Fin.ext h.symm)
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum_one] at hcoeff
      exact hpne hcoeff
    have hPaeval_ne : Polynomial.aeval x P ≠ 0 := by
      intro hzero
      apply hPne
      have hinj := transcendental_iff_injective.mp hx
      exact hinj (by simpa using hzero)
    rw [hPeval] at hPaeval_ne
    exact hPaeval_ne hmem0
  refine ⟨r, hexists_nonzero, hrel_group⟩

/-- **The field of global meromorphic functions on a compact connected Riemann surface is a
one-variable function field over `ℂ`.** -/
theorem isFunctionField : AlgebraicCurve.IsFunctionField ℂ (MeroField X) := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨n, hnpos, s, hpp⟩ := exists_meromorphic_function_pole_at (X := X) P₀
  let E : AnalyticDivisor X := n • pointDivisor P₀
  let x : MeroField X := sectionClass E s
  have hEpos : 0 < E P₀ := by
    simp [E, pointDivisor, hnpos]
  have hxneg : orderAt P₀ x < 0 :=
    orderAt_lt_zero_of_principalPartValueAt_ne_zero hEpos hpp
  have hx_nonzero : x ≠ 0 := by
    intro hx0
    rw [hx0, orderAt_zero] at hxneg
    exact absurd hxneg (not_lt_of_ge (le_top : (0 : WithTop ℤ) ≤ ⊤))
  have hx_away : ∀ Q : X, Q ≠ P₀ → (0 : WithTop ℤ) ≤ orderAt Q x := by
    intro Q hQ
    apply orderAt_sectionClass_nonneg_of_ne (E := E)
    · intro R hR
      have hne : pointDivisor P₀ R = 0 :=
        Finsupp.single_eq_of_ne (a := P₀) (a' := R) hR
      simp [E, Finsupp.smul_apply, hne]
    · exact hQ
  have htr : Transcendental ℂ x := by
    intro halg
    have hint : IsIntegral ℂ x := halg.isIntegral
    have hirr : Irreducible (minpoly ℂ x) := minpoly.irreducible hint
    have hdeg : (minpoly ℂ x).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible ℂ hirr
    have hmem : x ∈ (algebraMap ℂ (MeroField X)).range :=
      (minpoly.degree_eq_one_iff).mp hdeg
    obtain ⟨a, ha⟩ := hmem
    have hxeq : x = algebraMap ℂ (MeroField X) a := ha.symm
    rw [hxeq, algebraMap_apply, orderAt_const] at hxneg
    split_ifs at hxneg <;> simp at hxneg
  -- order of `x` at `P₀`
  have hxP_ne_top : orderAt P₀ x ≠ ⊤ := orderAt_ne_top_of_ne_zero P₀ hx_nonzero
  have hxint_coe : (orderAtInt P₀ x : WithTop ℤ) = orderAt P₀ x :=
    orderAtInt_coe P₀ x hxP_ne_top
  have hxint_neg : orderAtInt P₀ x < 0 := by
    have : (orderAtInt P₀ x : WithTop ℤ) < 0 := by rw [hxint_coe]; exact hxneg
    exact_mod_cast this
  let m : ℕ := (-orderAtInt P₀ x).toNat
  have hm_cast : (m : ℤ) = -orderAtInt P₀ x := by
    apply Int.toNat_of_nonneg
    omega
  have hmpos : 0 < m := by
    have : (0 : ℤ) < (m : ℤ) := by rw [hm_cast]; omega
    exact_mod_cast this
  have hxP : orderAt P₀ x = (-(m : ℤ) : WithTop ℤ) := by
    rw [← hxint_coe]
    have : orderAtInt P₀ x = -(m : ℤ) := by rw [hm_cast]; ring
    rw [this]
    norm_num
  -- reduce finite-dimensionality over `ℂ(x)` to the dependence lemma
  let Kx := IntermediateField.adjoin ℂ ({x} : Set (MeroField X))
  have hdep := dependent_over_adjoin htr m hmpos hx_away hxP
  refine ⟨x, htr, ?_⟩
  change FiniteDimensional Kx (MeroField X)
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  by_contra hnotlt
  have hrank : ℵ₀ ≤ Module.rank Kx (MeroField X) := le_of_not_gt hnotlt
  have hle : (m + 1 : ℕ) ≤ Module.rank Kx (MeroField X) := by
    have h1 : ((m + 1 : ℕ) : Cardinal) ≤ (ℵ₀ : Cardinal) := Cardinal.natCast_le_aleph0
    exact le_trans h1 hrank
  obtain ⟨v, hv⟩ := natCast_le_rank_iff.mp hle
  have hvne : ∀ i, v i ≠ 0 := fun i => hv.ne_zero i
  obtain ⟨r, hrne, hrrel⟩ := hdep v hvne
  have hcoeff_zero : ∀ i, r i = 0 :=
    (Fintype.linearIndependent_iff.mp hv) r hrrel
  obtain ⟨i, hi⟩ := hrne
  exact hi (hcoeff_zero i)

end FunctionField

/-! ## Places and the comparison map `X → Place ℂ (MeroField X)` -/

section PlaceMap

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- The chosen function-field structure on `MeroField X`. -/
noncomputable instance instIsFunctionField : AlgebraicCurve.IsFunctionField ℂ (MeroField X) :=
  isFunctionField

/-- The valuation subring of functions regular at `P`. -/
noncomputable def valuationSubringAt (P : X) : ValuationSubring (MeroField X) where
  carrier := {f : MeroField X | (0 : WithTop ℤ) ≤ orderAt P f}
  mul_mem' := by
    intro x y hx hy
    change (0 : WithTop ℤ) ≤ orderAt P (x * y)
    rw [orderAt_mul]
    exact add_nonneg hx hy
  add_mem' := by
    intro x y hx hy
    change (0 : WithTop ℤ) ≤ orderAt P (x + y)
    exact le_trans (le_min hx hy) (orderAt_add_le P x y)
  zero_mem' := by
    change (0 : WithTop ℤ) ≤ orderAt P 0
    rw [orderAt_zero]
    exact le_top
  one_mem' := by
    change (0 : WithTop ℤ) ≤ orderAt P 1
    rw [orderAt_one]
  neg_mem' := by
    intro x hx
    change (0 : WithTop ℤ) ≤ orderAt P (-x)
    rw [orderAt_neg]
    exact hx
  mem_or_inv_mem' := by
    intro x
    by_cases hx0 : x = 0
    · left
      change (0 : WithTop ℤ) ≤ orderAt P x
      rw [hx0, orderAt_zero]
      exact le_top
    · by_cases hx : (0 : WithTop ℤ) ≤ orderAt P x
      · exact Or.inl hx
      · right
        have hlt : orderAt P x < 0 := lt_of_not_ge hx
        change (0 : WithTop ℤ) ≤ orderAt P x⁻¹
        rw [orderAt_inv]
        cases hcase : orderAt P x with
        | top => simp [hcase] at hlt
        | coe n =>
          have hn : n < 0 := by simpa [hcase] using hlt
          have hcast : -((n : ℤ) : WithTop ℤ) = ((-n : ℤ) : WithTop ℤ) := by
            push_cast
            ring
          rw [hcast]
          exact WithTop.coe_le_coe.mpr (by omega)

/-- There is always a meromorphic function with a pole at a prescribed point. -/
lemma exists_orderAt_neg (P : X) : ∃ x : MeroField X, orderAt P x < 0 := by
  classical
  obtain ⟨n, hnpos, s, hpp⟩ := exists_meromorphic_function_pole_at (X := X) P
  refine ⟨sectionClass (n • pointDivisor P) s, ?_⟩
  apply orderAt_lt_zero_of_principalPartValueAt_ne_zero
  · simp [pointDivisor, hnpos]
  · exact hpp

lemma algebraMap_mem_valuationSubringAt (P : X) (a : ℂ) :
    algebraMap ℂ (MeroField X) a ∈ valuationSubringAt P := by
  change (0 : WithTop ℤ) ≤ orderAt P (algebraMap ℂ (MeroField X) a)
  rw [algebraMap_apply, orderAt_const]
  by_cases ha : a = 0 <;> simp [ha]

lemma valuationSubringAt_ne_top (P : X) : valuationSubringAt P ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := exists_orderAt_neg P
  have hxnot : x ∉ valuationSubringAt P := by
    change ¬ (0 : WithTop ℤ) ≤ orderAt P x
    exact not_le.mpr hx
  rw [htop] at hxnot
  exact hxnot trivial

lemma valuationSubringAt_isPrincipalIdealRing (P : X) :
    IsPrincipalIdealRing (valuationSubringAt P) := by
  obtain ⟨x, hx, hfd⟩ :=
    AlgebraicCurve.IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)
  haveI : FiniteDimensional
      (IntermediateField.adjoin ℂ ({x} : Set (MeroField X))) (MeroField X) := hfd
  exact ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin x
    (valuationSubringAt P) (algebraMap_mem_valuationSubringAt P)
    (valuationSubringAt_ne_top P)

/-- The place of `F = MeroField X` attached to a point `P ∈ X`: the valuation subring of
germs regular at `P`. -/
noncomputable def placeAt (P : X) : AlgebraicCurve.Place ℂ (MeroField X) where
  toValuationSubring := valuationSubringAt P
  algebraMap_mem' := algebraMap_mem_valuationSubringAt P
  ne_top' := valuationSubringAt_ne_top P
  isPrincipalIdealRing' := valuationSubringAt_isPrincipalIdealRing P

/-- The natural comparison map `X → Place ℂ (MeroField X)`. -/
noncomputable def toPlace : X → AlgebraicCurve.Place ℂ (MeroField X) := placeAt

@[simp] lemma toPlace_apply (P : X) : toPlace P = placeAt P := rfl

lemma orderAt_nonneg_iff_mem_valuationSubringAt (P : X) (f : MeroField X) :
    f ∈ valuationSubringAt P ↔ (0 : WithTop ℤ) ≤ orderAt P f := Iff.rfl

lemma toPlace_injective : Function.Injective (toPlace (X := X)) := by
  classical
  intro P Q hPQ
  by_contra hne
  -- a separating function has a pole at `P` and is regular at `Q`
  obtain ⟨n, hnpos, s, hpp, hQpunct, hnonconst⟩ :=
    exists_separating_meromorphic_function (X := X) hne
  let E : AnalyticDivisor X := n • pointDivisor P
  let x : MeroField X := sectionClass E s
  have hEpos : 0 < E P := by
    simp [E, pointDivisor, hnpos]
  have hxP : orderAt P x < 0 :=
    orderAt_lt_zero_of_principalPartValueAt_ne_zero hEpos hpp
  have hxQ : (0 : WithTop ℤ) ≤ orderAt Q x := by
    apply orderAt_sectionClass_nonneg_of_ne (E := E)
    · intro R hR
      have hsingle : pointDivisor P R = 0 :=
        Finsupp.single_eq_of_ne (a := P) (a' := R) hR
      simp [E, Finsupp.smul_apply, hsingle]
    · intro hQP
      exact hne hQP.symm
  have hsub : valuationSubringAt P = valuationSubringAt Q := by
    have := congrArg AlgebraicCurve.Place.toValuationSubring hPQ
    simpa [toPlace, placeAt] using this
  have hmemQ : x ∈ valuationSubringAt Q := hxQ
  rw [← hsub] at hmemQ
  have hmemP : ¬ x ∈ valuationSubringAt P := by
    change ¬ (0 : WithTop ℤ) ≤ orderAt P x
    exact not_le.mpr hxP
  exact hmemP hmemQ


/-- A global meromorphic function with nonnegative order at every point is constant. -/
lemma eq_const_of_forall_orderAt_nonneg (t : MeroField X)
    (ht : ∀ P : X, (0 : WithTop ℤ) ≤ orderAt P t) :
    ∃ C : ℂ, t = const C := by
  classical
  let m : MeroFun X := Quotient.out t
  have hmk : mk X m = t := Quotient.out_eq t
  have hm0 : ∀ P : X, (0 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => m.toFun ((extChartAt 𝓘(ℂ) P).symm z))
        (extChartAt 𝓘(ℂ) P P) := by
    intro P
    have h := ht P
    rw [← hmk] at h
    rw [orderAt_mk P m] at h
    simpa [analyticOrd] using h
  obtain ⟨C, hC⟩ :=
    Manifold.exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg
      m.toFun m.meromorphic hm0
  refine ⟨C, ?_⟩
  rw [← hmk]
  apply mk_eq_of_germEq
  intro P
  filter_upwards [hC P] with z hz
  show rd m.toFun P z = C
  simpa [rd, MeroFun.const] using hz

/-- Surjectivity of the comparison map: every place of the meromorphic function field is
attached to a point of `X`. -/
theorem toPlace_surjective : Function.Surjective (toPlace (X := X)) := by
  classical
  intro v
  have hfg : ∃ x : MeroField X, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set (MeroField X)))
        (MeroField X) :=
    AlgebraicCurve.IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)
  obtain ⟨t, ht0, hvneg, huv⟩ :=
    AlgebraicCurve.DivisibilityDescent.exists_ord_neg_and_forall_ord_nonneg
      (K := ℂ) (F := MeroField X) hfg v
  have hexistsP : ∃ P : X, orderAt P t < 0 := by
    by_contra h
    have hnon : ∀ P : X, (0 : WithTop ℤ) ≤ orderAt P t := by
      intro P
      exact le_of_not_gt (fun hP => h ⟨P, hP⟩)
    obtain ⟨C, hC⟩ := eq_const_of_forall_orderAt_nonneg t hnon
    have hv : v.ord (algebraMap ℂ (MeroField X) C) < 0 := by
      rw [algebraMap_apply]
      rwa [hC] at hvneg
    rw [AlgebraicCurve.Place.ord_algebraMap] at hv
    exact lt_irrefl _ hv
  obtain ⟨P, hP⟩ := hexistsP
  have hwneg : (placeAt P).ord t < 0 := by
    apply AlgebraicCurve.Place.ord_neg_of_not_mem
    change ¬ (0 : WithTop ℤ) ≤ orderAt P t
    exact not_le.mpr hP
  have hwv : placeAt P = v := by
    by_contra hne
    have hnon := huv (placeAt P) hne
    exact not_lt_of_ge hnon hwneg
  exact ⟨P, hwv⟩

theorem toPlace_bijective : Function.Bijective (toPlace (X := X)) :=
  ⟨toPlace_injective, toPlace_surjective⟩

/-- Membership dictionary: an element is regular at `placeAt P` exactly when its analytic
order at `P` is nonnegative. -/
lemma placeAt_mem_iff (P : X) (f : MeroField X) :
    f ∈ (placeAt P).toValuationSubring ↔ (0 : WithTop ℤ) ≤ orderAt P f := Iff.rfl

/-- Order-sign dictionary between the algebraic place order and the analytic order. -/
lemma placeAt_ord_neg_iff (P : X) (f : MeroField X) :
    (placeAt P).ord f < 0 ↔ orderAt P f < 0 := by
  constructor
  · intro h
    by_contra hnot
    have hnonneg : (0 : WithTop ℤ) ≤ orderAt P f := le_of_not_gt hnot
    have hmem : f ∈ (placeAt P).toValuationSubring := (placeAt_mem_iff P f).mpr hnonneg
    exact not_lt_of_ge (AlgebraicCurve.Place.ord_nonneg_of_mem (placeAt P) hmem) h
  · intro h
    by_contra hnot
    have hnonneg : 0 ≤ (placeAt P).ord f := le_of_not_gt hnot
    have hf0 : f ≠ 0 := by
      intro hzero
      rw [hzero, orderAt_zero] at h
      exact not_lt_of_ge le_top h
    have hfmem : f ∈ (placeAt P).toValuationSubring := by
      rw [AlgebraicCurve.Place.mem_iff_ord_nonneg (placeAt P) hf0]
      exact hnonneg
    have hnonneg' : (0 : WithTop ℤ) ≤ orderAt P f := (placeAt_mem_iff P f).mp hfmem
    exact not_lt_of_ge hnonneg' h
end PlaceMap
end RiemannSurface.MeroField

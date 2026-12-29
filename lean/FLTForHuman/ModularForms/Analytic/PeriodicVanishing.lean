/-
  The vanishing of the integral of a periodic holomorphic function over its period, and the
  unfolding of a plane integral along the horizontal lines.

  The first subject is the level-one vanishing: let `ω : ℍ → ℂ` be of period one
  (`ω ((1 : ℝ) +ᵥ τ) = ω τ`), holomorphic above the horizontal line `{τ | Y < τ.im}`, and
  decaying at the cusp `i∞`.  Then for every `y > Y` the integral `∫ x in 0..1, ω (x + y i)`
  vanishes.  The proof replaces `ω ∘ ofComplex` by its removable-singularity value `reg`,
  which is analytic above `Y` (`reg_spec`), periodic, and still small at `i∞`; the integral of
  the regularization over the horizontal segment is independent of the height, because the
  rectangle `[0,1] × [y₁, y₂]` contributes nothing: its two vertical sides cancel by
  periodicity (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).  Sending the
  height to infinity makes the segment integral small, so it is zero, and the regularization
  agrees with `ω` on the segment off a finite set (`finite_inter_of_locally_subsingleton`).

  The second subject is the unfolding `∫ z : ℂ, ω (ofComplex z) * (p z.re * ρ z.im) = 0` for
  a partition of unity `p` on `ℝ/ℤ` (`p (x - 1) + p x = 1`, support in `(-1, 1)`) and a
  cutoff `ρ` supported in `(Y, ∞)`: after transporting the plane integral to `ℝ × ℝ` along
  `Complex.measurableEquivRealProd` and swapping the order of integration, each horizontal
  line integral is a telescoping sum of two translates of the vanishing section integral.

  Provenance, pinned at `aa2d8b3`:
  * `Theorems/Thm_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean`
  * `P2M/Sol/S_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean`
  * `Theorems/Thm_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean`
  * `P2M/Sol/S_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean`

  spec-pin: Theorems/Thm_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean
  spec-pin: P2M/Sol/S_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean
  spec-pin: Theorems/Thm_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean
  spec-pin: P2M/Sol/S_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

open UpperHalfPlane Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace UpperHalfPlane

namespace ConstantTermVanishing

/-- The removable-singularity value of `f` at `z`: the limit of `f` at `z` along the punctured
neighbourhood, which for an analytic `f` is the value of any analytic germ agreeing with `f`
there. -/
def reg (f : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) f

/-- If `f` agrees with an analytic germ `g` on a punctured neighbourhood of `z`, then `reg f`
agrees with `g` on a neighbourhood of `z`, and `f` agrees with `reg f` on a punctured
neighbourhood of `z`.

Both statements are localizations of the identity `reg f = g` near `z`: at a point `w` of the
open set where `g` is analytic and where `f = g`, the limit defining `reg f` is `g w`. -/
theorem reg_spec {f g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (h : ∀ᶠ w in 𝓝[≠] z, f w = g w) :
    (∀ᶠ w in 𝓝 z, reg f w = g w) ∧ ∀ᶠ w in 𝓝[≠] z, f w = reg f w := by
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h
  obtain ⟨U, hU, hUo, hzU⟩ := h
  set A : Set ℂ := {w | AnalyticAt ℂ g w}
  have hAo : IsOpen A := isOpen_analyticAt ℂ g
  have hzA : z ∈ A := hg
  have key : ∀ w ∈ U ∩ A, reg f w = g w := by
    rintro w ⟨hwU, hwA⟩
    apply Tendsto.limUnder_eq
    have hgc : Tendsto g (𝓝[≠] w) (𝓝 (g w)) :=
      (hwA : AnalyticAt ℂ g w).continuousAt.continuousWithinAt.tendsto
    refine hgc.congr' ?_
    have h1 : ∀ᶠ w' in 𝓝[≠] w, w' ∈ U := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hwU)
    have h2 : ∀ᶠ w' in 𝓝[≠] w, w' ≠ z := by
      by_cases hwz : w = z
      · subst hwz; exact self_mem_nhdsWithin
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hwz)
    filter_upwards [h1, h2] with w' h1 h2
    exact (hU w' h1 h2).symm
  have hUA : U ∩ A ∈ 𝓝 z := (hUo.inter hAo).mem_nhds ⟨hzU, hzA⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hUA] with w hw
    exact key w hw
  · have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∩ A := mem_nhdsWithin_of_mem_nhds hUA
    filter_upwards [h1, self_mem_nhdsWithin] with w hw hwz
    rw [key w hw, hU w hw.1 hwz]

/-- Adding one to a complex number of positive imaginary part, read in the upper half plane,
is the translation `1 +ᵥ ·` there. -/
theorem ofComplex_add_one {w : ℂ} (hw : 0 < w.im) :
    ofComplex (w + 1) = (1 : ℝ) +ᵥ ofComplex w := by
  have h1 : 0 < (w + 1).im := by simpa using hw
  apply UpperHalfPlane.ext
  rw [coe_vadd, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos hw, coe_mk, coe_mk]
  push_cast
  ring

/-- The set of accumulation points of a set `D ⊆ ℝ`, met along a compact set `K`, is finite: at
every point `x` the set `D` is locally away from `x` except possibly at `x` itself, so a finite
subcover of `K` by such neighbourhoods captures `D ∩ K` in the finitely many centres. -/
theorem finite_inter_of_locally_subsingleton {D K : Set ℝ} (hK : IsCompact K)
    (hD : ∀ x : ℝ, ∀ᶠ x' in 𝓝[≠] x, x' ∉ D) : (D ∩ K).Finite := by
  have hU : ∀ x : ℝ, ∃ U ∈ 𝓝 x, U ∩ D ⊆ {x} := by
    intro x
    have := hD x
    rw [eventually_nhdsWithin_iff] at this
    exact ⟨_, this, fun x' ⟨h1, h2⟩ => by
      by_contra h3
      exact h1 h3 h2⟩
  choose U hUn hUD using hU
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover U fun x _ => hUn x
  refine (t.finite_toSet).subset ?_
  rintro x ⟨hxD, hxK⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hKt hxK)
  have : x ∈ ({i} : Set ℝ) := hUD i ⟨hxi, hxD⟩
  rw [mem_singleton_iff] at this
  subst this
  exact hi

/-- The section integral of a periodic holomorphic function vanishing at the cusp is zero.

Regularize `ω ∘ ofComplex` above `Y` by `reg`; the regularization is analytic, periodic and
small at `i∞`.  Its integral over the horizontal segment at height `t` does not depend on `t`:
the integral over the boundary of the rectangle `[0,1] × [y₁,y₂]` vanishes, and the two
vertical sides cancel by periodicity.  Taking the height past the decay threshold bounds the
integral by `ε` for every `ε > 0`.  The regularized and the original integrals agree off the
finite set where `ω ∘ ofComplex` and `reg` differ on the segment. -/
theorem main
    (ω : ℍ → ℂ) (Y : ℝ) (hY : 0 ≤ Y)
    (hper : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
    (hcusp : Tendsto ω atImInfty (𝓝 0))
    (hhol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
    (y : ℝ) (hy : Y < y) :
    ∫ x in (0 : ℝ)..1, ω (ofComplex (x + y * Complex.I)) = 0 := by
  set F : ℂ → ℂ := fun z => ω (ofComplex z) with hF
  set G : ℂ → ℂ := reg F with hG
  have hholC : ∀ z : ℂ, Y < z.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝[≠] z, F w = g w := fun z hz => hhol ⟨z, hY.trans_lt hz⟩ hz
  have hGan : ∀ z : ℂ, Y < z.im → AnalyticAt ℂ G z := by
    intro z hz
    obtain ⟨g, hg, hev⟩ := hholC z hz
    exact hg.congr ((reg_spec hg hev).1.mono fun w hw => hw.symm)
  have hGeq : ∀ z : ℂ, Y < z.im → ∀ᶠ w in 𝓝[≠] z, F w = G w := by
    intro z hz
    obtain ⟨g, hg, hev⟩ := hholC z hz
    exact (reg_spec hg hev).2
  have hGt : ∀ z : ℂ, Y < z.im → Tendsto F (𝓝[≠] z) (𝓝 (G z)) := by
    intro z hz
    have hc : Tendsto G (𝓝[≠] z) (𝓝 (G z)) :=
      (hGan z hz).continuousAt.continuousWithinAt.tendsto
    exact hc.congr' ((hGeq z hz).mono fun w hw => hw.symm)
  have hGper : ∀ z : ℂ, Y < z.im → G (z + 1) = G z := by
    intro z hz
    apply Tendsto.limUnder_eq
    have hsh : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (z + 1)) (𝓝[≠] z) := by
      have := ((continuous_sub_right (1 : ℂ)).continuousWithinAt (s := {z + 1}ᶜ)
        (x := z + 1)).tendsto_nhdsWithin (t := {z}ᶜ) (fun w hw => by
          simp only [mem_compl_iff, mem_singleton_iff] at hw ⊢
          intro h; exact hw (by rw [← h]; ring))
      simpa using this
    have h1 : Tendsto (fun w => F (w - 1)) (𝓝[≠] (z + 1)) (𝓝 (G z)) := (hGt z hz).comp hsh
    refine h1.congr' ?_
    have hpos : ∀ᶠ w in 𝓝[≠] (z + 1), 0 < (w - 1).im := by
      apply mem_nhdsWithin_of_mem_nhds
      have : 0 < ((z + 1) - 1).im := by simpa using hY.trans_lt hz
      exact (Complex.continuous_im.comp (continuous_sub_right (1 : ℂ))).isOpen_preimage _ isOpen_Ioi
        |>.mem_nhds this
    filter_upwards [hpos] with w hw
    show ω (ofComplex (w - 1)) = ω (ofComplex w)
    rw [← hper (ofComplex (w - 1)), ← ofComplex_add_one hw, sub_add_cancel]
  have hGsmall : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ z : ℂ, A ≤ z.im → Y < z.im → ‖G z‖ ≤ ε := by
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 hcusp) ε hε
    rw [Filter.Eventually, atImInfty_mem] at h1
    obtain ⟨A₀, hA₀⟩ := h1
    refine ⟨A₀ + 1, fun z hzA hzY => ?_⟩
    have hz0 : 0 < z.im := hY.trans_lt hzY
    have hopen : Complex.im ⁻¹' Ioi (max A₀ 0) ∈ 𝓝 z :=
      (Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds (by
        show max A₀ 0 < z.im
        exact max_lt (by linarith) hz0)
    have hev : ∀ᶠ w in 𝓝[≠] z, ‖F w‖ ≤ ε := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hopen] with w hw
      have hw' : max A₀ 0 < w.im := hw
      have hw0 : 0 < w.im := (le_max_right _ _).trans_lt hw'
      have hwA : A₀ ≤ (ofComplex w).im := by
        rw [ofComplex_apply_of_im_pos hw0]
        exact (le_max_left _ _).trans hw'.le
      have := hA₀ _ hwA
      simp only [dist_zero_right] at this
      exact this.le
    exact le_of_tendsto (hGt z hzY).norm hev
  set V : ℝ → ℂ := fun t => ∫ x in (0 : ℝ)..1, G (x + t * Complex.I) with hV
  have hVeq : ∀ y₁ y₂ : ℝ, Y < y₁ → Y < y₂ → V y₁ = V y₂ := by
    intro y₁ y₂ h1 h2
    have hdiff : DifferentiableOn ℂ G (uIcc (0 : ℝ) 1 ×ℂ uIcc y₁ y₂) := by
      intro s hs
      rw [mem_reProdIm] at hs
      have hsY : Y < s.im := by
        rcases mem_uIcc.1 hs.2 with h | h <;> linarith [h.1]
      exact (hGan s hsY).differentiableAt.differentiableWithinAt
    have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨0, y₁⟩ ⟨1, y₂⟩
      hdiff
    dsimp only at key
    have hside : (∫ t in y₁..y₂, G (((1 : ℝ) : ℂ) + t * Complex.I))
        = ∫ t in y₁..y₂, G (((0 : ℝ) : ℂ) + t * Complex.I) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hYt : Y < t := by
        rcases mem_uIcc.1 ht with h | h <;> linarith [h.1]
      show G (((1 : ℝ) : ℂ) + t * Complex.I) = G (((0 : ℝ) : ℂ) + t * Complex.I)
      rw [← hGper (((0 : ℝ) : ℂ) + t * Complex.I) (by simpa using hYt)]
      congr 1
      push_cast
      ring
    rw [hside, add_sub_cancel_right, sub_eq_zero] at key
    exact key
  have hVsmall : ∀ ε : ℝ, 0 < ε → ‖V y‖ ≤ ε := by
    intro ε hε
    obtain ⟨A, hA⟩ := hGsmall ε hε
    set y₂ : ℝ := max A (Y + 1) with hy₂def
    have hy₂ : Y < y₂ := lt_max_iff.2 (Or.inr (by linarith))
    rw [hVeq y y₂ hy hy₂]
    have : ‖V y₂‖ ≤ ε * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      have him : ((x : ℂ) + y₂ * Complex.I).im = y₂ := by simp
      apply hA
      · rw [him]; exact le_max_left _ _
      · rw [him]; exact hy₂
    simpa using this
  have hV0 : V y = 0 := by
    have : ‖V y‖ ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact hVsmall ε hε
    exact norm_le_zero_iff.1 this
  have hD : ∀ x : ℝ, ∀ᶠ x' in 𝓝[≠] x,
      x' ∉ {x : ℝ | F (x + y * Complex.I) ≠ G (x + y * Complex.I)} := by
    intro x
    have hℓ : Tendsto (fun x' : ℝ => (x' : ℂ) + y * Complex.I) (𝓝[≠] x)
        (𝓝[≠] ((x : ℂ) + y * Complex.I)) := by
      refine ((continuous_ofReal.add continuous_const).continuousWithinAt).tendsto_nhdsWithin
        ?_
      intro x' hx'
      simp only [mem_compl_iff, mem_singleton_iff] at hx' ⊢
      intro h
      apply hx'
      have := congrArg Complex.re h
      simpa using this
    have hev := hGeq ((x : ℂ) + y * Complex.I) (by simpa using hy)
    filter_upwards [hℓ.eventually hev] with x' hx'
    intro hne
    exact hne hx'
  have hfin := finite_inter_of_locally_subsingleton (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hD
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) 1 →
      F (x + y * Complex.I) = G (x + y * Complex.I) := by
    filter_upwards [hfin.countable.ae_notMem volume] with x hx hxI
    by_contra hne
    exact hx ⟨hne, Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hxI)⟩
  calc ∫ x in (0 : ℝ)..1, F (x + y * Complex.I) = V y := intervalIntegral.integral_congr_ae hae
    _ = 0 := hV0

end ConstantTermVanishing

/-- The integral of a periodic holomorphic function over its period vanishes: for `ω` of period
one, holomorphic above `im = Y` and vanishing at the cusp `i∞`, and every `y > Y`,
`∫ x in 0..1, ω (x + y i) = 0`. -/
theorem intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty
    (ω : ℍ → ℂ) (Y : ℝ) (hY : 0 ≤ Y) (hper : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
    (hcusp : Tendsto ω atImInfty (𝓝 0))
    (hhol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
    (y : ℝ) (hy : Y < y) :
    ∫ x in (0 : ℝ)..1, ω (ofComplex (x + y * Complex.I)) = 0 :=
  ConstantTermVanishing.main ω Y hY hper hcusp hhol y hy

namespace StripUnfolding

/-- Translating a complex number of positive imaginary part by `1` on the left, read in the
upper half plane, adds `1` to its real part. -/
theorem vadd_ofComplex {x y : ℝ} (hy : 0 < y) :
    (1 : ℝ) +ᵥ ofComplex ((x : ℂ) + y * Complex.I) = ofComplex (((x + 1 : ℝ) : ℂ) + y * Complex.I) := by
  have h1 : 0 < ((x : ℂ) + y * Complex.I).im := by simpa using hy
  rw [← ConstantTermVanishing.ofComplex_add_one h1]
  congr 1
  push_cast
  ring

/-- The section integral of a cutoff `p * ρ y` against `ω` vanishes on every horizontal line
whose height `y` is in the support of the vertical cutoff.

If `ρ y = 0` there is nothing to prove.  Otherwise `y > Y`, so the line lies in the
holomorphy half plane; `p` is supported in `(-1, 1)`, so the plane integral of `g = p * ω` is
the integral over `(-1, 1)`, which splits at `0`; the left half is the translate by one of the
right half by periodicity of `ω`, and the sum telescopes through the partition of unity
`p (x - 1) + p x = 1` to the section integral `∫ x in 0..1, ω (x + y i)`, which vanishes. -/
theorem section_eq_zero (ω : ℍ → ℂ) (Y : ℝ) (hY : 0 ≤ Y)
    (hper : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
    (hcusp : Tendsto ω atImInfty (𝓝 0))
    (hhol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
    (p ρ : ℝ → ℝ) (hp : Function.support p ⊆ Ioo (-1) 1)
    (hp1 : ∀ x ∈ Icc (0 : ℝ) 1, p (x - 1) + p x = 1)
    (hρ : Function.support ρ ⊆ Ioi Y) (y : ℝ)
    (hyi : Integrable fun x : ℝ => ω (ofComplex (x + y * Complex.I)) * (p x * ρ y : ℝ)) :
    ∫ x : ℝ, ω (ofComplex (x + y * Complex.I)) * (p x * ρ y : ℝ) = 0 := by
  by_cases hρy : ρ y = 0
  · simp [hρy]
  have hy : Y < y := hρ hρy
  have hy0 : 0 < y := hY.trans_lt hy
  set W : ℝ → ℂ := fun x => ω (ofComplex (x + y * Complex.I)) with hW
  set g : ℝ → ℂ := fun x => (p x : ℂ) * W x with hg
  have hρC : (ρ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρy
  have hgi : Integrable g := by
    refine (hyi.const_mul ((ρ y : ℂ)⁻¹)).congr (ae_of_all _ fun x => ?_)
    simp only [hg, hW]
    push_cast
    field_simp
  have hWper : ∀ x : ℝ, W (x + 1) = W x := by
    intro x
    simp only [hW]
    rw [← hper (ofComplex (x + y * Complex.I)), vadd_ofComplex hy0]
  have hshift : ∀ x : ℝ, g (x - 1) = (p (x - 1) : ℂ) * W x := by
    intro x
    simp only [hg]
    rw [← hWper (x - 1), sub_add_cancel]
  have hsupp : Function.support g ⊆ Ioc (-1 : ℝ) 1 := by
    intro x hx
    have hx' : p x ≠ 0 := fun h0 => hx (by simp [hg, h0])
    exact Ioo_subset_Ioc_self (hp hx')
  have hfold : ∫ x, g x = ∫ x in (0 : ℝ)..1, W x := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0) hgi.intervalIntegrable
        hgi.intervalIntegrable]
    have h1 : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g (x - 1) := by
      rw [intervalIntegral.integral_comp_sub_right g 1]
      norm_num
    rw [h1, ← intervalIntegral.integral_add (hgi.comp_sub_right 1).intervalIntegrable
      hgi.intervalIntegrable]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    show g (x - 1) + g x = W x
    rw [hshift]
    simp only [hg]
    rw [← add_mul, ← Complex.ofReal_add, hp1 x hx, Complex.ofReal_one, one_mul]
  calc ∫ x : ℝ, W x * ((p x * ρ y : ℝ) : ℂ) = (ρ y : ℂ) * ∫ x, g x := by
        rw [← integral_const_mul]
        congr 1 with x
        simp only [hg]
        push_cast
        ring
    _ = 0 := by
        rw [hfold, intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty ω Y hY
          hper hcusp hhol y hy, mul_zero]

end StripUnfolding

/-- The plane integral of a periodic holomorphic function against a product cutoff vanishes:
for `ω` of period one, holomorphic above `im = Y` and vanishing at the cusp, a partition of
unity `p` of `ℝ/ℤ` supported in `(-1, 1)` and a cutoff `ρ` supported in `(Y, ∞)`,
`∫ z : ℂ, ω (ofComplex z) * (p z.re * ρ z.im) = 0`.

Transport the integral to `ℝ × ℝ` along the measure-preserving equivalence
`ℂ ≃ᵐ ℝ × ℝ`, then swap the two integrations; for almost every height `y` the horizontal
section integral vanishes by `section_eq_zero`. -/
theorem integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty
    (ω : ℍ → ℂ) (Y : ℝ) (hY : 0 ≤ Y) (hper : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
    (hcusp : Tendsto ω atImInfty (𝓝 0))
    (hhol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
    (p ρ : ℝ → ℝ) (hp : Function.support p ⊆ Ioo (-1) 1)
    (hp1 : ∀ x ∈ Icc (0 : ℝ) 1, p (x - 1) + p x = 1) (hρ : Function.support ρ ⊆ Ioi Y)
    (hint : Integrable fun z : ℂ => ω (ofComplex z) * (p z.re * ρ z.im : ℝ)) :
    ∫ z : ℂ, ω (ofComplex z) * (p z.re * ρ z.im : ℝ) = 0 := by
  have hmp : MeasurePreserving (⇑Complex.measurableEquivRealProd.symm) volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hme := Complex.measurableEquivRealProd.symm.measurableEmbedding
  set f : ℂ → ℂ := fun z => ω (ofComplex z) * (p z.re * ρ z.im : ℝ) with hf
  have hint' : Integrable (fun q : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm q))
      (volume.prod volume) := (hmp.integrable_comp_emb hme).2 hint
  have hfq : ∀ q : ℝ × ℝ, f (Complex.measurableEquivRealProd.symm q) =
      ω (ofComplex (q.1 + q.2 * Complex.I)) * ((p q.1 * ρ q.2 : ℝ) : ℂ) := by
    intro q
    simp only [hf, Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
    congr 3 <;> simp
  have hint'' : Integrable (fun q : ℝ × ℝ => ω (ofComplex (q.1 + q.2 * Complex.I)) * ((p q.1 * ρ q.2 : ℝ) : ℂ))
      (volume.prod volume) := hint'.congr (ae_of_all _ hfq)
  calc ∫ z, f z = ∫ q : ℝ × ℝ, f (Complex.measurableEquivRealProd.symm q) :=
        (hmp.integral_comp hme f).symm
    _ = ∫ q : ℝ × ℝ, ω (ofComplex (q.1 + q.2 * Complex.I)) * ((p q.1 * ρ q.2 : ℝ) : ℂ)
          ∂(volume.prod volume) := integral_congr_ae (ae_of_all _ hfq)
    _ = ∫ y : ℝ, ∫ x : ℝ, ω (ofComplex (x + y * Complex.I)) * ((p x * ρ y : ℝ) : ℂ) :=
        integral_prod_symm _ hint''
    _ = 0 := integral_eq_zero_of_ae (hint''.prod_left_ae.mono fun y hy =>
        StripUnfolding.section_eq_zero ω Y hY hper hcusp hhol p ρ hp hp1 hρ y hy)

end UpperHalfPlane

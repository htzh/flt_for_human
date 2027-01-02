/-
# Local integer winding numbers for grid boundaries

This module supplies the one-chart winding layer used in the local-degree proof of the
exhaustion splitting.  For a finite closed grid edge walk mapped into the punctured
complex plane, the sum of the principal angle increments of the ratios
`(z (e.end) - c) / (z (e.start) - c)` is an integer multiple of `2π`.  We package the
integer multiplier as `closedWalkWinding`, prove local constancy of the angle sum on a
ball where all steps stay inside the slit plane, and record scaling invariance under
affine changes of chart.
-/
module

public import Reserve.RiemannSurface.GridFactorization
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology
open Real

namespace RiemannSurface

/-- The principal angle increment of the nonzero complex number `(w₂ - c)/(w₁ - c)`. -/
def angleDelta (c w₁ w₂ : ℂ) : ℝ :=
  Complex.log ((w₂ - c) / (w₁ - c)) |>.im

/-- The unit-circle exponential of a real angle. -/
def circleExp (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ))

/-- The angle increment of an oriented grid edge under a vertex map `z`. -/
abbrev edgeAngleDelta {n : ℕ} (c : ℂ) (z : GridVertex n → ℂ) (e : GridEdge n) : ℝ :=
  angleDelta c (z e.start) (z e.end)

/-- The complex ratio associated to an oriented grid edge. -/
def edgeRatio {n : ℕ} (c : ℂ) (z : GridVertex n → ℂ) (e : GridEdge n) : ℂ :=
  (z e.end - c) / (z e.start - c)

lemma edgeAngleDelta_eq (c : ℂ) {n : ℕ} (z : GridVertex n → ℂ) (e : GridEdge n) :
    edgeAngleDelta c z e = (edgeRatio c z e).log.im := rfl

/-- Exponential of `I` times an angle increment recovers the normalized ratio. -/
lemma exp_I_mul_angleDelta {c w₁ w₂ : ℂ} (h₁ : w₁ - c ≠ 0) (h₂ : w₂ - c ≠ 0) :
    Complex.exp (Complex.I * (angleDelta c w₁ w₂ : ℂ)) =
      ((w₂ - c) / (w₁ - c)) / ((‖(w₂ - c) / (w₁ - c)‖ : ℝ) : ℂ) := by
  let r : ℂ := (w₂ - c) / (w₁ - c)
  have hr : r ≠ 0 := div_ne_zero h₂ h₁
  have hnorm_ne : ((‖r‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hr
  have hlogre : Complex.exp ((Complex.log r).re : ℂ) = ((‖r‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Complex.log_re, Real.exp_log (norm_pos_iff.mpr hr)]
  have hdecomp : Complex.log r = ((Complex.log r).re : ℂ) +
      Complex.I * ((Complex.log r).im : ℂ) := by
    apply Complex.ext <;> simp
  have hangle : angleDelta c w₁ w₂ = (Complex.log r).im := rfl
  change Complex.exp (Complex.I * ((Complex.log r).im : ℂ)) = r / ((‖r‖ : ℝ) : ℂ)
  rw [eq_div_iff hnorm_ne]
  conv_rhs => rw [← Complex.exp_log hr]
  rw [← hlogre, ← Complex.exp_add]
  congr 1
  conv_rhs => rw [hdecomp]
  ring

lemma exp_I_mul_list_sum_angleDelta (L : List ℝ) :
    Complex.exp (Complex.I * ((L.sum : ℝ) : ℂ)) = (L.map circleExp).prod := by
  induction L with
  | nil => simp
  | cons t ts ih =>
      have hcast : ((t + ts.sum : ℝ) : ℂ) = (t : ℂ) + (ts.sum : ℂ) := by
        push_cast
        rfl
      rw [List.sum_cons, hcast, mul_add, Complex.exp_add, List.map_cons, List.prod_cons,
        circleExp, ih]

/-- The product of edge ratios along a grid walk telescopes to the ratio of the
endpoint differences. -/
lemma prod_edgeRatio_eq_of_edgeWalkFrom {n : ℕ} {c : ℂ} {z : GridVertex n → ℂ}
    (hnz : ∀ v, z v - c ≠ 0) {l : List (GridEdge n)} {v w : GridVertex n}
    (h : EdgeWalkFrom v l w) :
    (l.map (edgeRatio c z)).prod = (z w - c) / (z v - c) := by
  induction l generalizing v with
  | nil =>
      simp only [EdgeWalkFrom, List.map_nil, List.prod_nil] at h ⊢
      subst h
      exact (div_self (hnz v)).symm
  | cons e es ih =>
      simp only [EdgeWalkFrom, List.map_cons, List.prod_cons] at h ⊢
      rcases h with ⟨rfl, htail⟩
      rw [ih htail]
      unfold edgeRatio
      have h1 : z e.end - c ≠ 0 := hnz e.end
      have h2 : z e.start - c ≠ 0 := hnz e.start
      field_simp [h1, h2]

lemma prod_edgeRatio_eq_one_of_closedEdgeWalk {n : ℕ} {c : ℂ}
    {z : GridVertex n → ℂ} (hnz : ∀ v, z v - c ≠ 0) {l : List (GridEdge n)}
    (h : IsClosedEdgeWalk l) :
    (l.map (edgeRatio c z)).prod = 1 := by
  rcases h with ⟨v, hv⟩
  rw [prod_edgeRatio_eq_of_edgeWalkFrom hnz hv, div_self (hnz v)]

lemma norm_prod_edgeRatio_eq_one_of_closedEdgeWalk {n : ℕ} {c : ℂ}
    {z : GridVertex n → ℂ} (hnz : ∀ v, z v - c ≠ 0) {l : List (GridEdge n)}
    (h : IsClosedEdgeWalk l) :
    ((l.map (edgeRatio c z)).map (fun r : ℂ => ‖r‖)).prod = 1 := by
  have hprod : (l.map (edgeRatio c z)).prod = 1 :=
    prod_edgeRatio_eq_one_of_closedEdgeWalk hnz h
  calc
    ((l.map (edgeRatio c z)).map (fun r : ℂ => ‖r‖)).prod
        = ((l.map (edgeRatio c z)).map norm).prod := rfl
    _ = ‖(l.map (edgeRatio c z)).prod‖ := (List.norm_prod _).symm
    _ = 1 := by rw [hprod, norm_one]

/-- The sum of angle increments along a closed grid walk is an integer multiple of
`2π`. -/
theorem exists_int_mul_two_pi_of_closedEdgeWalk {n : ℕ} {c : ℂ}
    {z : GridVertex n → ℂ} (hnz : ∀ v, z v - c ≠ 0) {l : List (GridEdge n)}
    (h : IsClosedEdgeWalk l) :
    ∃ k : ℤ, (l.map (edgeAngleDelta c z)).sum = (k : ℝ) * (2 * π) := by
  classical
  let ratios : List ℂ := l.map (edgeRatio c z)
  have hratne : ∀ r ∈ ratios, r ≠ 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨e, _he, rfl⟩
    exact div_ne_zero (hnz e.end) (hnz e.start)
  have hprod := prod_edgeRatio_eq_one_of_closedEdgeWalk hnz h
  have hnormprod := norm_prod_edgeRatio_eq_one_of_closedEdgeWalk hnz h
  have hexp_each : ∀ e : GridEdge n,
      Complex.exp (Complex.I * (edgeAngleDelta c z e : ℂ)) =
        edgeRatio c z e / ((‖edgeRatio c z e‖ : ℝ) : ℂ) := by
    intro e
    exact exp_I_mul_angleDelta (hnz e.start) (hnz e.end)
  have hmap : l.map (fun e : GridEdge n =>
        Complex.exp (Complex.I * (edgeAngleDelta c z e : ℂ))) =
      ratios.map (fun r : ℂ => r / ((‖r‖ : ℝ) : ℂ)) := by
    simp only [ratios, List.map_map]
    apply List.map_congr_left
    intro e _he
    exact hexp_each e
  have hprod_div : (ratios.map (fun r : ℂ => r / ((‖r‖ : ℝ) : ℂ))).prod =
      ratios.prod / (ratios.map (fun r : ℂ => ((‖r‖ : ℝ) : ℂ))).prod := by
    induction ratios with
    | nil => simp
    | cons r rs ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        rw [div_mul_div_comm]
  have hden : (ratios.map (fun r : ℂ => ((‖r‖ : ℝ) : ℂ))).prod = 1 := by
    have hcast : (((ratios.map (fun r : ℂ => ‖r‖)).prod : ℝ) : ℂ) =
        (ratios.map (fun r : ℂ => ((‖r‖ : ℝ) : ℂ))).prod := by
      have hmap := map_list_prod (Complex.ofRealHom : ℝ →* ℂ)
        (ratios.map (fun r : ℂ => ‖r‖))
      simpa [List.map_map, Function.comp_def] using hmap
    rw [← hcast]
    have hnorm' : (ratios.map (fun r : ℂ => ‖r‖)).prod = 1 := by
      simpa [ratios] using hnormprod
    simp [hnorm']
  have hexp1 : Complex.exp (Complex.I * (((l.map (edgeAngleDelta c z)).sum : ℝ) : ℂ)) = 1 := by
    rw [exp_I_mul_list_sum_angleDelta]
    have hmap2 : (List.map circleExp (List.map (edgeAngleDelta c z) l)) =
        l.map (fun e : GridEdge n => circleExp (edgeAngleDelta c z e)) := by
      rw [List.map_map]
      rfl
    rw [hmap2]
    change (l.map (fun e : GridEdge n =>
      Complex.exp (Complex.I * (edgeAngleDelta c z e : ℂ)))).prod = 1
    rw [hmap]
    rw [hprod_div, hprod, hden]
    simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simpa [Complex.mul_im, Complex.mul_re] using him

/-- The integer winding number of a closed grid walk around a point `c` in a chart. -/
noncomputable def closedWalkWinding {n : ℕ} (c : ℂ) (z : GridVertex n → ℂ)
    (l : List (GridEdge n)) : ℤ := by
  classical
  exact if h : IsClosedEdgeWalk l ∧ ∀ v, z v - c ≠ 0 then
    Classical.choose (exists_int_mul_two_pi_of_closedEdgeWalk h.2 h.1)
  else 0

lemma closedWalkWinding_spec {n : ℕ} {c : ℂ} {z : GridVertex n → ℂ}
    {l : List (GridEdge n)} (hnz : ∀ v, z v - c ≠ 0)
    (h : IsClosedEdgeWalk l) :
    (l.map (edgeAngleDelta c z)).sum =
      (closedWalkWinding c z l : ℝ) * (2 * π) := by
  unfold closedWalkWinding
  rw [dite_eq_left (show IsClosedEdgeWalk l ∧ ∀ v, z v - c ≠ 0 from ⟨h, hnz⟩)]
  exact Classical.choose_spec (exists_int_mul_two_pi_of_closedEdgeWalk hnz h)


/-- Between two distinct integer multiples of `2π` there is a real number which is not an
integer multiple of `2π`. -/
lemma exists_between_not_mul_two_pi {a b : ℝ} {ka kb : ℤ}
    (ha : a = (ka : ℝ) * (2 * π)) (hb : b = (kb : ℝ) * (2 * π)) (hab : a < b) :
    ∃ y ∈ Set.Icc a b, ∀ k : ℤ, y ≠ (k : ℝ) * (2 * π) := by
  have htwopi : 0 < (2 * π : ℝ) := by positivity
  have hkab : ka < kb := by
    by_contra hnot
    have hle : kb ≤ ka := le_of_not_gt hnot
    have hcast : (kb : ℝ) ≤ (ka : ℝ) := by exact_mod_cast hle
    have hba : b ≤ a := by
      rw [ha, hb]
      nlinarith
    linarith
  let d : ℤ := kb - ka
  have hdpos : 0 < d := by omega
  let N : ℤ := d + 2
  have hNpos : 0 < N := by omega
  have hNd : d < N := by omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNreal
  have hbdiff : b - a = ((d : ℝ) * (2 * π)) := by
    rw [ha, hb]
    have hdcast : (d : ℝ) = (kb : ℝ) - (ka : ℝ) := by
      dsimp [d]
      push_cast
      ring
    rw [hdcast]
    ring
  let y : ℝ := a + (b - a) / (N : ℝ)
  have hdivpos : 0 < (b - a) / (N : ℝ) := by
    apply div_pos (sub_pos.mpr hab) hNreal
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · dsimp [y]
    linarith
  · dsimp [y]
    have hdivlt : (b - a) / (N : ℝ) < b - a := by
      have hNgt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < N)
      rw [div_lt_iff₀ hNreal]
      nlinarith
    linarith
  · intro k hk
    have hkeq2 : ((ka : ℝ) + (d : ℝ) / (N : ℝ)) * (2 * π) = (k : ℝ) * (2 * π) := by
      have hstep : ((ka : ℝ) + (d : ℝ) / (N : ℝ)) * (2 * π) =
          a + (b - a) / (N : ℝ) := by
        rw [hbdiff, ha]
        field_simp [hNne]
      rw [hstep]
      simpa [y] using hk
    have hkeq : (ka : ℝ) + (d : ℝ) / (N : ℝ) = (k : ℝ) :=
      mul_right_cancel₀ (ne_of_gt htwopi) hkeq2
    have hmul : (d : ℝ) = (N : ℝ) * ((k : ℝ) - (ka : ℝ)) := by
      have hm := congrArg (fun t : ℝ => t * (N : ℝ)) hkeq
      field_simp [hNne] at hm
      linarith
    let m : ℤ := k - ka
    have hmcast : (m : ℝ) = (k : ℝ) - (ka : ℝ) := by
      dsimp [m]
      push_cast
      ring
    have hd_eq : (d : ℝ) = (N : ℝ) * (m : ℝ) := by
      rw [hmcast]
      exact hmul
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hNdR : (d : ℝ) < (N : ℝ) := by exact_mod_cast hNd
    have hcases : m ≤ 0 ∨ 1 ≤ m := by omega
    rcases hcases with hm | hm
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      nlinarith
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hNle : (N : ℝ) ≤ (N : ℝ) * (m : ℝ) := by nlinarith
      nlinarith

/-- A continuous real function on a preconnected set, all of whose values are integer
multiples of `2π`, is constant. -/
lemma eq_of_continuousOn_mem_two_pi_int
    {E : Type*} [TopologicalSpace E] {s : Set E} {f : E → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hmem : ∀ x ∈ s, ∃ k : ℤ, f x = (k : ℝ) * (2 * π))
    {q₀ q : E} (hq₀ : q₀ ∈ s) (hq : q ∈ s) : f q = f q₀ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hmem q hq with ⟨kq, hqk⟩
    rcases hmem q₀ hq₀ with ⟨kq₀, hq₀k⟩
    obtain ⟨y, hyIcc, hynot⟩ := exists_between_not_mul_two_pi hqk hq₀k hlt
    obtain ⟨x, hx, hfx⟩ := hs.intermediate_value hq hq₀ hf hyIcc
    rcases hmem x hx with ⟨kx, hkx⟩
    exact hynot kx (hfx ▸ hkx)
  · rcases hmem q hq with ⟨kq, hqk⟩
    rcases hmem q₀ hq₀ with ⟨kq₀, hq₀k⟩
    obtain ⟨y, hyIcc, hynot⟩ := exists_between_not_mul_two_pi hq₀k hqk hgt
    obtain ⟨x, hx, hfx⟩ := hs.intermediate_value hq₀ hq hf hyIcc
    rcases hmem x hx with ⟨kx, hkx⟩
    exact hynot kx (hfx ▸ hkx)

/-- On a ball where the first endpoint stays at distance at least `r` from the centre
and the edge has length below `r/4`, the angle increment of the edge is continuous in the
centre. -/
lemma continuousOn_angleDelta_ball {c : ℂ} {r : ℝ} (hr : 0 < r) {w₁ w₂ : ℂ}
    (h₁ : r ≤ ‖w₁ - c‖) (hdiff : ‖w₂ - w₁‖ < r / 4) :
    ContinuousOn (fun q : ℂ => angleDelta q w₁ w₂) (Metric.ball c (r / 2)) := by
  have hdenpos : ∀ q ∈ Metric.ball c (r / 2), r / 2 < ‖w₁ - q‖ := by
    intro q hq
    have hqnorm : ‖q - c‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hq
    have htri : ‖w₁ - c‖ ≤ ‖w₁ - q‖ + ‖q - c‖ := by
      have hcalc : (w₁ - q) + (q - c) = w₁ - c := by ring
      rw [← hcalc]
      exact norm_add_le (w₁ - q) (q - c)
    nlinarith
  have hden : ∀ q ∈ Metric.ball c (r / 2), w₁ - q ≠ 0 := by
    intro q hq
    have hpos := hdenpos q hq
    exact norm_pos_iff.mp (by linarith)
  have hratio_cont : ContinuousOn (fun q : ℂ => (w₂ - q) / (w₁ - q))
      (Metric.ball c (r / 2)) := by
    have hnum : ContinuousOn (fun q : ℂ => w₂ - q) (Metric.ball c (r / 2)) :=
      (continuous_const.sub continuous_id).continuousOn
    have hdencont : ContinuousOn (fun q : ℂ => w₁ - q) (Metric.ball c (r / 2)) :=
      (continuous_const.sub continuous_id).continuousOn
    exact hnum.div hdencont hden
  have hslit : ∀ q ∈ Metric.ball c (r / 2),
      (w₂ - q) / (w₁ - q) ∈ Complex.slitPlane := by
    intro q hq
    have hdenp := hdenpos q hq
    have hre : (w₂ - q) / (w₁ - q) - 1 = (w₂ - w₁) / (w₁ - q) := by
      have hne : w₁ - q ≠ 0 := hden q hq
      field_simp [hne]
      ring
    have hnear : ‖(w₂ - q) / (w₁ - q) - 1‖ < 1 / 2 := by
      rw [hre, norm_div]
      have hbound : ‖w₂ - w₁‖ / ‖w₁ - q‖ < (r / 4) / (r / 2) :=
        div_lt_div₀ hdiff hdenp.le (by linarith) (by linarith)
      have hhalf : (r / 4) / (r / 2) = 1 / 2 := by
        field_simp [ne_of_gt hr]
        ring
      linarith
    have hball : (w₂ - q) / (w₁ - q) ∈ Metric.ball (1 : ℂ) (1 / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hnear
    exact Complex.ball_one_subset_slitPlane (Metric.ball_subset_ball (by norm_num) hball)
  have hlog : ContinuousOn (fun q : ℂ => Complex.log ((w₂ - q) / (w₁ - q)))
      (Metric.ball c (r / 2)) := hratio_cont.clog hslit
  have him : ContinuousOn (fun q : ℂ => (Complex.log ((w₂ - q) / (w₁ - q))).im)
      (Metric.ball c (r / 2)) :=
    Complex.continuous_im.comp_continuousOn hlog
  simpa [angleDelta] using him

/-- Local constancy of the integer winding number of a closed grid walk on the ball
`B(c, r/2)`, provided all vertices stay at distance at least `r` from `c` and every edge
has length below `r/4`. -/
theorem closedWalkWinding_eq_of_mem_ball {n : ℕ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {z : GridVertex n → ℂ} {l : List (GridEdge n)} (hclosed : IsClosedEdgeWalk l)
    (hann : ∀ v, r ≤ ‖z v - c‖)
    (hstep : ∀ e ∈ l, ‖z e.end - z e.start‖ < r / 4)
    {q : ℂ} (hq : q ∈ Metric.ball c (r / 2)) :
    closedWalkWinding q z l = closedWalkWinding c z l := by
  have hnzc : ∀ v, z v - c ≠ 0 := by
    intro v
    have hpos : 0 < ‖z v - c‖ := lt_of_lt_of_le hr (hann v)
    exact norm_pos_iff.mp hpos
  have hqnorm : ‖q - c‖ < r / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hnzq : ∀ v, z v - q ≠ 0 := by
    intro v
    have htri : r ≤ ‖z v - q‖ + ‖q - c‖ := by
      have hcalc : (z v - q) + (q - c) = z v - c := by ring
      calc r ≤ ‖z v - c‖ := hann v
        _ = ‖(z v - q) + (q - c)‖ := by rw [hcalc]
        _ ≤ ‖z v - q‖ + ‖q - c‖ := norm_add_le _ _
    have hpos : 0 < ‖z v - q‖ := by nlinarith
    exact norm_pos_iff.mp hpos
  have hsum_cont : ContinuousOn
      (fun q' : ℂ => (l.map (fun e : GridEdge n =>
        angleDelta q' (z e.start) (z e.end))).sum) (Metric.ball c (r / 2)) := by
    have aux : ∀ (l' : List (GridEdge n)),
        (∀ e ∈ l', ‖z e.end - z e.start‖ < r / 4) →
        ContinuousOn (fun q' : ℂ => (l'.map (fun e : GridEdge n =>
          angleDelta q' (z e.start) (z e.end))).sum) (Metric.ball c (r / 2)) := by
      intro l' hl'
      induction l' with
      | nil => simpa using continuousOn_const
      | cons e es ih =>
          have he : ContinuousOn (fun q' : ℂ =>
              angleDelta q' (z e.start) (z e.end)) (Metric.ball c (r / 2)) :=
            continuousOn_angleDelta_ball hr (hann e.start) (hl' e (by simp))
          have hes : ContinuousOn (fun q' : ℂ => (es.map (fun e' : GridEdge n =>
              angleDelta q' (z e'.start) (z e'.end))).sum) (Metric.ball c (r / 2)) :=
            ih (fun e' he' => hl' e' (by simp [he']))
          have hsum := he.add hes
          have hfun : (fun q' : ℂ => ((e :: es).map (fun e' : GridEdge n =>
              angleDelta q' (z e'.start) (z e'.end))).sum) =
              (fun q' : ℂ => angleDelta q' (z e.start) (z e.end) +
                (es.map (fun e' : GridEdge n =>
                  angleDelta q' (z e'.start) (z e'.end))).sum) := by
            funext q'
            simp [List.map_cons, List.sum_cons]
          rw [hfun]
          exact hsum
    exact aux l hstep
  have hmem : ∀ q' ∈ Metric.ball c (r / 2),
      ∃ k : ℤ, (l.map (fun e : GridEdge n => angleDelta q' (z e.start) (z e.end))).sum =
        (k : ℝ) * (2 * π) := by
    intro q' hq'
    have hqnorm' : ‖q' - c‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hq'
    have hnzq' : ∀ v, z v - q' ≠ 0 := by
      intro v
      have htri : r ≤ ‖z v - q'‖ + ‖q' - c‖ := by
        have hcalc : (z v - q') + (q' - c) = z v - c := by ring
        calc r ≤ ‖z v - c‖ := hann v
          _ = ‖(z v - q') + (q' - c)‖ := by rw [hcalc]
          _ ≤ ‖z v - q'‖ + ‖q' - c‖ := norm_add_le _ _
      have hpos : 0 < ‖z v - q'‖ := by nlinarith
      exact norm_pos_iff.mp hpos
    refine ⟨closedWalkWinding q' z l, ?_⟩
    have hspec := closedWalkWinding_spec hnzq' hclosed
    simpa only [] using hspec
  have hconst := eq_of_continuousOn_mem_two_pi_int
    (E := ℂ) (s := Metric.ball c (r / 2))
    (convex_ball c (r / 2)).isPreconnected hsum_cont hmem
    (Metric.mem_ball_self (half_pos hr)) hq
  have hspecq := closedWalkWinding_spec hnzq hclosed
  have hspecc := closedWalkWinding_spec hnzc hclosed
  have hreal : (closedWalkWinding q z l : ℝ) * (2 * π) =
      (closedWalkWinding c z l : ℝ) * (2 * π) := by
    rw [← hspecq, ← hspecc]
    simpa only [] using hconst
  have htwopi : (2 * π : ℝ) ≠ 0 := by positivity
  have hreal' : (closedWalkWinding q z l : ℝ) = (closedWalkWinding c z l : ℝ) :=
    mul_right_cancel₀ htwopi hreal
  exact_mod_cast hreal'

/-- Scaling invariance of an angle increment under a nonzero affine map of the chart. -/
lemma angleDelta_affine (a b c w₁ w₂ : ℂ) (ha : a ≠ 0) :
    angleDelta (a * c + b) (a * w₁ + b) (a * w₂ + b) = angleDelta c w₁ w₂ := by
  unfold angleDelta
  have h₁ : a * w₁ + b - (a * c + b) = a * (w₁ - c) := by ring
  have h₂ : a * w₂ + b - (a * c + b) = a * (w₂ - c) := by ring
  rw [h₁, h₂]
  have hratio : (a * (w₂ - c)) / (a * (w₁ - c)) = (w₂ - c) / (w₁ - c) := by
    field_simp [ha]
  rw [hratio]


/-- Affine changes of chart preserve the winding number of a closed grid walk. -/
theorem closedWalkWinding_affine (a b c : ℂ) (ha : a ≠ 0) {n : ℕ}
    {z : GridVertex n → ℂ} {l : List (GridEdge n)} (hclosed : IsClosedEdgeWalk l)
    (hnz : ∀ v, z v - c ≠ 0) :
    closedWalkWinding (a * c + b) (fun v => a * z v + b) l =
      closedWalkWinding c z l := by
  have hnz' : ∀ v, (fun v => a * z v + b) v - (a * c + b) ≠ 0 := by
    intro v
    have hdiff : a * z v + b - (a * c + b) = a * (z v - c) := by ring
    rw [hdiff]
    exact mul_ne_zero ha (hnz v)
  have hsum : (l.map (edgeAngleDelta (a * c + b) (fun v => a * z v + b))).sum =
      (l.map (edgeAngleDelta c z)).sum := by
    congr 1
    apply List.map_congr_left
    intro e _he
    simpa [edgeAngleDelta] using
      angleDelta_affine a b c (z e.start) (z e.end) ha
  have hspec1 := closedWalkWinding_spec hnz' hclosed
  have hspec2 := closedWalkWinding_spec hnz hclosed
  have hreal : (closedWalkWinding (a * c + b) (fun v => a * z v + b) l : ℝ) * (2 * π) =
      (closedWalkWinding c z l : ℝ) * (2 * π) := by
    rw [← hspec1, ← hspec2]
    exact hsum
  have htwopi : (2 * π : ℝ) ≠ 0 := by positivity
  have hreal' : (closedWalkWinding (a * c + b) (fun v => a * z v + b) l : ℝ) =
      (closedWalkWinding c z l : ℝ) := mul_right_cancel₀ htwopi hreal
  exact_mod_cast hreal'

/-- Integer winding number of the full bad boundary of a finite set of cells, defined as
the sum over the cycles of the bad-boundary permutation. -/
noncomputable def badBoundaryWinding {n : ℕ} (B : Finset (GridCell n)) (c : ℂ)
    (z : GridVertex n → ℂ) : ℤ :=
  ∑ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
    closedWalkWinding c z ((cycleFactorListOfPerm perm).map Subtype.val)

/-- The bad-boundary winding number is locally constant on `B(c, r/2)` when all vertices
stay at distance at least `r` from `c` and all boundary edges have length below `r/4`. -/
theorem badBoundaryWinding_eq_of_mem_ball {n : ℕ} {B : Finset (GridCell n)}
    {c : ℂ} {r : ℝ} (hr : 0 < r) {z : GridVertex n → ℂ}
    (hann : ∀ v, r ≤ ‖z v - c‖)
    (hstep : ∀ e ∈ badBoundaryEdges n B, ‖z e.end - z e.start‖ < r / 4)
    {q : ℂ} (hq : q ∈ Metric.ball c (r / 2)) :
    badBoundaryWinding B q z = badBoundaryWinding B c z := by
  unfold badBoundaryWinding
  apply Finset.sum_congr rfl
  intro perm hperm
  refine closedWalkWinding_eq_of_mem_ball (q := q) hr
    (cycleFactorList_isClosedEdgeWalk hperm) hann ?_ hq
  intro e he
  rcases List.mem_map.mp he with ⟨x, _hx, rfl⟩
  exact hstep x.1 x.2

/-- Affine changes of chart preserve the bad-boundary winding number. -/
theorem badBoundaryWinding_affine {n : ℕ} {B : Finset (GridCell n)}
    (a b c : ℂ) (ha : a ≠ 0) {z : GridVertex n → ℂ}
    (hnz : ∀ v, z v - c ≠ 0) :
    badBoundaryWinding B (a * c + b) (fun v => a * z v + b) =
      badBoundaryWinding B c z := by
  unfold badBoundaryWinding
  apply Finset.sum_congr rfl
  intro perm hperm
  exact closedWalkWinding_affine a b c ha (cycleFactorList_isClosedEdgeWalk hperm) hnz


/-- The bad-boundary winding number is the sum of the angle increments over all oriented
bad-boundary edges, divided by `2π`. -/
lemma sum_badBoundaryEdges_edgeAngleDelta_eq {n : ℕ} {B : Finset (GridCell n)}
    {c : ℂ} {z : GridVertex n → ℂ} (hnz : ∀ v, z v - c ≠ 0) :
    (∑ e ∈ badBoundaryEdges n B, edgeAngleDelta c z e) =
      (badBoundaryWinding B c z : ℝ) * (2 * π) := by
  classical
  let w : GridEdge n → Multiplicative ℝ := fun e =>
    Multiplicative.ofAdd (edgeAngleDelta c z e)
  have hprod := badBoundaryEdges_prod_cycleFactorLists (n := n) (B := B) w
  have hL : (∏ e ∈ badBoundaryEdges n B, w e) =
      Multiplicative.ofAdd (∑ e ∈ badBoundaryEdges n B, edgeAngleDelta c z e) := by
    rw [ofAdd_sum]
  rw [hL] at hprod
  have hR : (∏ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)).prod) =
      Multiplicative.ofAdd ((badBoundaryWinding B c z : ℝ) * (2 * π)) := by
    have hsum : (∑ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} =>
            edgeAngleDelta c z x.1)).sum) =
        (badBoundaryWinding B c z : ℝ) * (2 * π) := by
      unfold badBoundaryWinding
      rw [Int.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro perm hperm
      have hspec := closedWalkWinding_spec hnz (cycleFactorList_isClosedEdgeWalk hperm)
      simpa [List.map_map, Function.comp_def] using hspec
    rw [← hsum, ofAdd_sum]
    apply Finset.prod_congr rfl
    intro perm _hperm
    have hlist : ((cycleFactorListOfPerm perm).map
        (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)) =
        (((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} =>
            edgeAngleDelta c z x.1)).map Multiplicative.ofAdd) := by
      rw [List.map_map]
      rfl
    rw [hlist, ofAdd_list_prod]
  rw [hR] at hprod
  exact Multiplicative.ofAdd.injective hprod


/-- Homotopy invariance of the bad-boundary winding number along a continuous family of
chart maps `z t` avoiding the center `c` with all edge ratios in the slit plane. -/
theorem badBoundaryWinding_eq_of_homotopy {n : ℕ} {B : Finset (GridCell n)}
    {c : ℂ} {z₀ z₁ : GridVertex n → ℂ} (z : ℝ → GridVertex n → ℂ)
    (hz₀ : z 0 = z₀) (hz₁ : z 1 = z₁)
    (hcont : ∀ v, Continuous (fun t : ℝ => z t v))
    (hnz : ∀ (t : ℝ) (v : GridVertex n), z t v - c ≠ 0)
    (hslit : ∀ (t : ℝ) (e : GridEdge n), e ∈ badBoundaryEdges n B →
      (z t e.end - c) / (z t e.start - c) ∈ Complex.slitPlane) :
    badBoundaryWinding B c z₁ = badBoundaryWinding B c z₀ := by
  classical
  let S : ℝ → ℝ := fun t => ∑ e ∈ badBoundaryEdges n B,
    angleDelta c (z t e.start) (z t e.end)
  have hedge_cont : ∀ e ∈ badBoundaryEdges n B,
      Continuous (fun t : ℝ => angleDelta c (z t e.start) (z t e.end)) := by
    intro e he
    have hnum : Continuous (fun t : ℝ => z t e.end - c) :=
      (hcont e.end).sub continuous_const
    have hden : Continuous (fun t : ℝ => z t e.start - c) :=
      (hcont e.start).sub continuous_const
    have hratio : Continuous (fun t : ℝ =>
        (z t e.end - c) / (z t e.start - c)) := by
      refine hnum.div hden ?_
      intro t
      exact hnz t e.start
    have hlogOn : ContinuousOn (fun t : ℝ =>
        Complex.log ((z t e.end - c) / (z t e.start - c))) Set.univ :=
      hratio.continuousOn.clog (fun t _ => hslit t e he)
    have hlog : Continuous (fun t : ℝ =>
        Complex.log ((z t e.end - c) / (z t e.start - c))) := by
      simpa using hlogOn
    have him : Continuous (fun t : ℝ =>
        (Complex.log ((z t e.end - c) / (z t e.start - c))).im) :=
      Complex.continuous_im.comp hlog
    simpa [angleDelta] using him
  have hScont : Continuous S := by
    refine continuous_finsetSum (badBoundaryEdges n B) ?_
    intro e he
    exact hedge_cont e he
  have hSmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, S t = (k : ℝ) * (2 * π) := by
    intro t _ht
    have hnzt : ∀ v, z t v - c ≠ 0 := fun v => hnz t v
    have hspec := sum_badBoundaryEdges_edgeAngleDelta_eq (B := B) (c := c) (z := z t) hnzt
    refine ⟨badBoundaryWinding B c (z t), ?_⟩
    simpa [S, edgeAngleDelta] using hspec
  have hconst : S 1 = S 0 :=
    eq_of_continuousOn_mem_two_pi_int (E := ℝ) (s := Set.Icc (0 : ℝ) 1)
      isPreconnected_Icc hScont.continuousOn hSmem
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hnz1 : ∀ v, z₁ v - c ≠ 0 := by
    intro v
    rw [← hz₁]
    exact hnz 1 v
  have hnz0 : ∀ v, z₀ v - c ≠ 0 := by
    intro v
    rw [← hz₀]
    exact hnz 0 v
  have hspec1 := sum_badBoundaryEdges_edgeAngleDelta_eq (B := B) (c := c) (z := z₁) hnz1
  have hspec0 := sum_badBoundaryEdges_edgeAngleDelta_eq (B := B) (c := c) (z := z₀) hnz0
  have hsum : (∑ e ∈ badBoundaryEdges n B, edgeAngleDelta c z₁ e) =
      ∑ e ∈ badBoundaryEdges n B, edgeAngleDelta c z₀ e := by
    simpa [S, edgeAngleDelta, hz₁, hz₀] using hconst
  have hreal : (badBoundaryWinding B c z₁ : ℝ) * (2 * π) =
      (badBoundaryWinding B c z₀ : ℝ) * (2 * π) := by
    rw [← hspec1, ← hspec0]
    exact hsum
  have htwopi : (2 * π : ℝ) ≠ 0 := by positivity
  have hreal' : (badBoundaryWinding B c z₁ : ℝ) =
      (badBoundaryWinding B c z₀ : ℝ) := mul_right_cancel₀ htwopi hreal
  exact_mod_cast hreal'

/-- Reversing an edge negates its angle increment, provided the ratio avoids the branch
cut. -/
lemma angleDelta_swap_of_arg_ne_pi {c w₁ w₂ : ℂ}
    (harg : ((w₂ - c) / (w₁ - c)).arg ≠ Real.pi) :
    angleDelta c w₂ w₁ = -angleDelta c w₁ w₂ := by
  unfold angleDelta
  by_cases h₁ : w₁ - c = 0
  · have hratio : (w₂ - c) / (w₁ - c) = 0 := by simp [h₁]
    have hratio' : (w₁ - c) / (w₂ - c) = 0 := by simp [h₁]
    rw [hratio, hratio']
    simp
  · by_cases h₂ : w₂ - c = 0
    · have hratio : (w₂ - c) / (w₁ - c) = 0 := by simp [h₂]
      have hratio' : (w₁ - c) / (w₂ - c) = 0 := by simp [h₂]
      rw [hratio, hratio']
      simp
    · have hinv : (w₁ - c) / (w₂ - c) = ((w₂ - c) / (w₁ - c))⁻¹ := by
        field_simp [h₁, h₂]
      rw [hinv, Complex.log_inv _ harg]
      simp

end RiemannSurface

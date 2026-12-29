module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Basic
public import FLTForHuman.AlgebraicCurve.Defs.Place
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open AlgebraicCurve
open scoped Manifold Topology

namespace AlgebraicCurve

namespace Place

section PathConnected

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [ConnectedSpace (Place ℂ F)]

/-- The places of a connected complex curve form a path-connected space. -/
theorem pathConnectedSpace : PathConnectedSpace (Place ℂ F) := by
  have : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- Any two places are joined by a path. -/
theorem nonempty_path (P Q : Place ℂ F) : Nonempty (Path P Q) :=
  have : PathConnectedSpace (Place ℂ F) := pathConnectedSpace
  PathConnectedSpace.joined P Q

end PathConnected

section PuncturedPlane

/-- In the plane, a ball with its centre removed is path connected: the radial rescaling
`y ↦ c + (r / (1 + ‖y‖))·y` is a continuous surjection `ℂ \ {0} → ball c r \ {c}`. -/
private theorem isPathConnected_ball_diff_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ {c}) := by
  let f : ℂ → ℂ := fun y => c + ((r / (1 + ‖y‖) : ℝ) : ℂ) * y
  have hf : Continuous f := by
    have h1 : Continuous fun y : ℂ => (r / (1 + ‖y‖) : ℝ) :=
      continuous_const.div (continuous_const.add continuous_norm) fun y => by positivity
    exact continuous_const.add ((Complex.continuous_ofReal.comp h1).mul continuous_id)
  have hsrc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 0
  have himg : f '' {0}ᶜ = Metric.ball c r \ {c} := by
    apply Subset.antisymm
    · rintro - ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := hy
      have hcoef : 0 < r / (1 + ‖y‖) := by positivity
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hcoef]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      · intro h
        rw [mem_singleton_iff] at h
        have : ((r / (1 + ‖y‖) : ℝ) : ℂ) * y = 0 := by
          have := congrArg (· - c) h
          simpa [f] using this
        rcases mul_eq_zero.1 this with h1 | h1
        · exact hcoef.ne' (by exact_mod_cast h1)
        · exact hy0 h1
    · rintro w ⟨hw, hwc⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw
      set d : ℂ := w - c with hd
      have hd0 : d ≠ 0 := fun h => hwc (by rw [mem_singleton_iff]; exact sub_eq_zero.1 h)
      have hrd : 0 < r - ‖d‖ := sub_pos.2 hw
      refine ⟨(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d, ?_, ?_⟩
      · show (((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d ∈ ({0}ᶜ : Set ℂ)
        rw [mem_compl_iff, mem_singleton_iff]
        exact mul_ne_zero (by exact_mod_cast (inv_pos.2 hrd).ne') hd0
      · have hnorm : ‖(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d‖ = ‖d‖ / (r - ‖d‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrd)]
          ring
        have hcoef : r / (1 + ‖(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d‖) = r - ‖d‖ := by
          rw [hnorm]
          field_simp
          ring
        show c + ((r / (1 + ‖(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d‖) : ℝ) : ℂ) *
            ((((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d) = w
        rw [hcoef, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrd.ne', Complex.ofReal_one,
          one_mul, hd, add_sub_cancel]
  rw [← himg]
  exact hsrc.image hf

end PuncturedPlane

/-- **Preconnectedness of a punctured connected space**: if every point of a closed set `S` has
an open neighbourhood whose punctured part is preconnected and avoids `S`, then `Sᶜ` is
preconnected. A separation of `Sᶜ` puts each punctured neighbourhood on one side, and adding the
points of `S` to their side gives a separation of the whole space. -/
private theorem isPreconnected_compl_of_forall_nhd {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {S : Set X} (hS : IsClosed S)
    (hN : ∀ s ∈ S, ∃ N : Set X, IsOpen N ∧ s ∈ N ∧ N \ {s} ⊆ Sᶜ ∧ IsPreconnected (N \ {s})) :
    IsPreconnected Sᶜ := by
  classical
  choose! N hNo hNs hNsub hNpc using hN
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsuv hdisj
  have hdich : ∀ s ∈ S, N s \ {s} ⊆ u ∨ N s \ {s} ⊆ v := by
    intro s hs
    refine (isPreconnected_iff_subset_of_disjoint.1 (hNpc s hs)) u v hu hv
      ((hNsub s hs).trans hsuv) ?_
    rw [← subset_empty_iff, ← hdisj]
    exact inter_subset_inter_left _ (hNsub s hs)
  have hNS : ∀ s ∈ S, ∀ x ∈ N s, x ∈ S → x = s := by
    intro s hs x hx hxS
    by_contra hne
    exact hNsub s hs ⟨hx, hne⟩ hxS
  set A : Set X := {s | s ∈ S ∧ N s \ {s} ⊆ u} with hA_def
  set B : Set X := {s | s ∈ S ∧ ¬ (N s \ {s} ⊆ u)} with hB_def
  set U : Set X := (u ∩ Sᶜ) ∪ ⋃ s ∈ A, N s with hU_def
  set V : Set X := (v ∩ Sᶜ) ∪ ⋃ s ∈ B, N s with hV_def
  have hBv : ∀ s ∈ B, N s \ {s} ⊆ v := fun s hs => (hdich s hs.1).resolve_left hs.2
  have hUo : IsOpen U :=
    (hu.inter hS.isOpen_compl).union (isOpen_biUnion fun s hs => hNo s hs.1)
  have hVo : IsOpen V :=
    (hv.inter hS.isOpen_compl).union (isOpen_biUnion fun s hs => hNo s hs.1)
  have hcover : univ ⊆ U ∪ V := by
    intro x _
    by_cases hxS : x ∈ S
    · by_cases hxu : N x \ {x} ⊆ u
      · exact Or.inl (Or.inr (mem_biUnion (show x ∈ A from ⟨hxS, hxu⟩) (hNs x hxS)))
      · exact Or.inr (Or.inr (mem_biUnion (show x ∈ B from ⟨hxS, hxu⟩) (hNs x hxS)))
    · rcases hsuv hxS with h | h
      · exact Or.inl (Or.inl ⟨h, hxS⟩)
      · exact Or.inr (Or.inl ⟨h, hxS⟩)
  have hdisj' : univ ∩ (U ∩ V) = ∅ := by
    rw [univ_inter, ← subset_empty_iff]
    rintro x ⟨hxU, hxV⟩
    have hoff : ∀ {x}, x ∈ Sᶜ → x ∈ u → x ∈ v → False := fun hxS hxu hxv => by
      have : _ ∈ Sᶜ ∩ (u ∩ v) := ⟨hxS, hxu, hxv⟩
      rw [hdisj] at this
      exact this
    have hxu : x ∈ Sᶜ → x ∈ u := by
      intro hxS
      rcases hxU with ⟨h, -⟩ | h
      · exact h
      · rw [mem_iUnion₂] at h
        obtain ⟨s, hsA, hxs⟩ := h
        exact hsA.2 ⟨hxs, fun heq => hxS (by rw [mem_singleton_iff] at heq; rw [heq]; exact hsA.1)⟩
    have hxv : x ∈ Sᶜ → x ∈ v := by
      intro hxS
      rcases hxV with ⟨h, -⟩ | h
      · exact h
      · rw [mem_iUnion₂] at h
        obtain ⟨s, hsB, hxs⟩ := h
        exact hBv s hsB ⟨hxs, fun heq => hxS (by rw [mem_singleton_iff] at heq; rw [heq]; exact hsB.1)⟩
    by_cases hxS : x ∈ S
    · have hxA : x ∈ A := by
        rcases hxU with ⟨-, h⟩ | h
        · exact absurd hxS h
        · rw [mem_iUnion₂] at h
          obtain ⟨s, hsA, hxs⟩ := h
          rw [hNS s hsA.1 x hxs hxS]
          exact hsA
      have hxB : x ∈ B := by
        rcases hxV with ⟨-, h⟩ | h
        · exact absurd hxS h
        · rw [mem_iUnion₂] at h
          obtain ⟨s, hsB, hxs⟩ := h
          rw [hNS s hsB.1 x hxs hxS]
          exact hsB
      exact hxB.2 hxA.2
    · exact hoff hxS (hxu hxS) (hxv hxS)
  rcases (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ) U V hUo hVo hcover hdisj'
    with h | h
  · left
    intro x hxS
    rcases h (mem_univ x) with ⟨hxu, -⟩ | hx
    · exact hxu
    · rw [mem_iUnion₂] at hx
      obtain ⟨s, hsA, hxs⟩ := hx
      exact hsA.2 ⟨hxs, fun heq => hxS (by rw [mem_singleton_iff] at heq; rw [heq]; exact hsA.1)⟩
  · right
    intro x hxS
    rcases h (mem_univ x) with ⟨hxv, -⟩ | hx
    · exact hxv
    · rw [mem_iUnion₂] at hx
      obtain ⟨s, hsB, hxs⟩ := hx
      exact hBv s hsB ⟨hxs, fun heq => hxS (by rw [mem_singleton_iff] at heq; rw [heq]; exact hsB.1)⟩

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart at a place, as a partial equivalence to `ℂ`. -/
private abbrev phi (v : Place ℂ F) : PartialEquiv (Place ℂ F) ℂ :=
  extChartAt 𝓘(ℂ, ℂ) v

/-- The image of a place in its own chart. -/
private abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

/-- The target of the chart at a place is a neighbourhood of the image of the place. -/
private theorem target_mem_nhds (v : Place ℂ F) : (phi v).target ∈ 𝓝 (ctr v) := by
  have h := extChartAt_target_mem_nhdsWithin (I := 𝓘(ℂ, ℂ)) v
  rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at h
  exact h

/-- The chart disc of radius `r` around `v`. -/
private def disc (v : Place ℂ F) (r : ℝ) : Set (Place ℂ F) :=
  (phi v).source ∩ (phi v) ⁻¹' Metric.ball (ctr v) r

private theorem isOpen_disc (v : Place ℂ F) (r : ℝ) : IsOpen (disc v r) :=
  isOpen_extChartAt_preimage' v Metric.isOpen_ball

private theorem mem_disc (v : Place ℂ F) {r : ℝ} (hr : 0 < r) : v ∈ disc v r :=
  ⟨mem_extChartAt_source v, Metric.mem_ball_self hr⟩

private theorem symm_mem_disc (v : Place ℂ F) {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (ctr v) r)
    (hzt : z ∈ (phi v).target) : (phi v).symm z ∈ disc v r := by
  refine ⟨(phi v).map_target hzt, ?_⟩
  show phi v ((phi v).symm z) ∈ Metric.ball (ctr v) r
  rw [(phi v).right_inv hzt]
  exact hz

private theorem disc_diff_eq_image (v : Place ℂ F) {r : ℝ}
    (hB : Metric.ball (ctr v) r ⊆ (phi v).target) :
    disc v r \ {v} = (phi v).symm '' (Metric.ball (ctr v) r \ {ctr v}) := by
  ext x
  constructor
  · rintro ⟨⟨hxs, hxb⟩, hxv⟩
    refine ⟨phi v x, ⟨hxb, fun heq => hxv ?_⟩, (phi v).left_inv hxs⟩
    rw [mem_singleton_iff] at heq ⊢
    exact (phi v).injOn hxs (mem_extChartAt_source v) heq
  · rintro ⟨z, ⟨hzb, hzc⟩, rfl⟩
    refine ⟨symm_mem_disc v hzb (hB hzb), fun heq => hzc ?_⟩
    rw [mem_singleton_iff] at heq ⊢
    rw [← (phi v).right_inv (hB hzb), heq]

private theorem isPathConnected_disc_diff (v : Place ℂ F) {r : ℝ} (hr : 0 < r)
    (hB : Metric.ball (ctr v) r ⊆ (phi v).target) : IsPathConnected (disc v r \ {v}) := by
  rw [disc_diff_eq_image v hB]
  exact (isPathConnected_ball_diff_center (ctr v) hr).image'
    ((continuousOn_extChartAt_symm v).mono (sdiff_subset.trans hB))

/-- Around each place, an eventual property of the punctured neighbourhood holds on a punctured
chart disc. -/
private theorem exists_ball_of_eventually (v : Place ℂ F) {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 (ctr v), P z) :
    ∃ r > 0, Metric.ball (ctr v) r ⊆ (phi v).target ∧ ∀ z ∈ Metric.ball (ctr v) r, P z := by
  have htarget : (phi v).target ∈ 𝓝 (ctr v) := target_mem_nhds v
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and htarget)
  exact ⟨r, hr, fun z hz => (hball z hz).2, fun z hz => (hball z hz).1⟩

private theorem exists_ball_of_eventually_ne (v : Place ℂ F) {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[≠] (ctr v), P z) :
    ∃ r > 0, Metric.ball (ctr v) r ⊆ (phi v).target ∧
      ∀ z ∈ Metric.ball (ctr v) r, z ≠ ctr v → P z := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r, hr, hB, hball⟩ := exists_ball_of_eventually v h
  exact ⟨r, hr, hB, fun z hz hne => hball z hz hne⟩

end Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ⊤ (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]

omit [IsManifold 𝓘(ℂ, ℂ) ⊤ (Place ℂ F)] [T2Space (Place ℂ F)] in
/-- The places of a curve form an infinite space: a chart disc carries the places
`z ↦ (chart v).symm (ctr v + z)` for `z` in an interval, injectively. -/
private theorem infinite_place : Infinite (Place ℂ F) := by
  classical
  obtain ⟨v⟩ : Nonempty (Place ℂ F) := inferInstance
  obtain ⟨r, hr, hB⟩ : ∃ r > 0, Metric.ball (ctr v) r ⊆ (phi v).target := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target v) (ctr v)
      ((phi v).map_source (mem_extChartAt_source v))
    exact ⟨r, hr, hsub⟩
  have himg : ((fun t : ℝ => (phi v).symm (ctr v + (t : ℂ))) '' Set.Ioo (0 : ℝ) r).Infinite := by
    refine Set.Ioo_infinite hr |>.image ?_
    intro t₁ h₁ t₂ h₂ heq
    have hb₁ : ctr v + (t₁ : ℂ) ∈ Metric.ball (ctr v) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h₁.1]
      exact h₁.2
    have hb₂ : ctr v + (t₂ : ℂ) ∈ Metric.ball (ctr v) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h₂.1]
      exact h₂.2
    have hβ : (phi v).symm (ctr v + (t₁ : ℂ)) = (phi v).symm (ctr v + (t₂ : ℂ)) := heq
    have h₁' := (phi v).right_inv (hB hb₁)
    have h₂' := (phi v).right_inv (hB hb₂)
    exact Complex.ofReal_injective (add_left_cancel (by rw [← h₁', ← h₂']; exact congrArg (phi v) hβ))
  exact Set.infinite_univ_iff.mp (himg.mono (Set.subset_univ _))

omit [IsManifold 𝓘(ℂ, ℂ) ⊤ (Place ℂ F)] in
/-- **Punctured path connectedness**: removing a finite set of places leaves a path-connected set.
The proof is the local model `ℂ` (a chart disc minus its centre is path connected, since `ℂ`
has real dimension two) together with the open-and-closed argument: the points reachable from one
point outside `S` form a nonempty subset that is both open and closed in `{P | P ∉ S}`, and
`{P | P ∉ S}` is connected. -/
theorem isPathConnected_compl_finset (S : Finset (Place ℂ F)) :
    IsPathConnected ({x : Place ℂ F | x ∉ S} : Set (Place ℂ F)) := by
  have : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  have hfin : (↑S : Set (Place ℂ F)).Finite := S.finite_toSet
  have hne : ((↑S : Set (Place ℂ F))ᶜ).Nonempty := by
    have hinf : (Set.univ : Set (Place ℂ F)).Infinite := by
      rw [Set.infinite_univ_iff]
      exact infinite_place
    have hne' : (↑S : Set (Place ℂ F)) ≠ Set.univ := fun h => hinf (h ▸ hfin)
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne'
    exact ⟨x, hx⟩
  refine (hfin.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨hne, ?_⟩
  refine isPreconnected_compl_of_forall_nhd hfin.isClosed fun s hs => ?_
  have hS : ∀ᶠ u in 𝓝[≠] s, u ∉ (↑S : Set (Place ℂ F)) := by
    have hfin' : ((↑S : Set (Place ℂ F)) \ {s}).Finite := hfin.subset sdiff_subset
    have hopen : IsOpen ((↑S : Set (Place ℂ F)) \ {s})ᶜ := hfin'.isClosed.isOpen_compl
    have hmem : s ∈ ((↑S : Set (Place ℂ F)) \ {s})ᶜ := fun h => h.2 rfl
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hopen.mem_nhds hmem] with u hu hne
    intro huS
    exact hu ⟨huS, hne⟩
  have hpf : ∀ᶠ z in 𝓝[≠] (ctr s), (phi s).symm z ∉ (↑S : Set (Place ℂ F)) := by
    rw [eventually_nhdsWithin_iff] at hS ⊢
    have h1 : ∀ᶠ z in 𝓝 (ctr s), (phi s).symm z ≠ s → (phi s).symm z ∉ (↑S : Set (Place ℂ F)) := by
      have hc : ContinuousAt (phi s).symm (ctr s) := continuousAt_extChartAt_symm s
      have h' : ∀ᶠ u in 𝓝 ((phi s).symm (ctr s)), u ≠ s →
          u ∉ (↑S : Set (Place ℂ F)) := by
        rw [extChartAt_to_inv]; exact hS
      exact hc.eventually h'
    have h2 : ∀ᶠ z in 𝓝 (ctr s), z ∈ (phi s).target := target_mem_nhds s
    filter_upwards [h1, h2] with z hz hzt hne
    refine hz fun heq => hne ?_
    have hzy : phi s ((phi s).symm z) = z := (phi s).right_inv hzt
    rw [mem_singleton_iff, ← hzy, heq]
  obtain ⟨r, hr, hB, hball⟩ := exists_ball_of_eventually_ne s hpf
  refine ⟨disc s r, isOpen_disc s r, mem_disc s hr, ?_,
    (isPathConnected_disc_diff s hr hB).isConnected.isPreconnected⟩
  rw [disc_diff_eq_image s hB]
  rintro - ⟨z, ⟨hzb, hzc⟩, rfl⟩
  exact hball z hzb hzc

omit [IsManifold 𝓘(ℂ, ℂ) ⊤ (Place ℂ F)] in
/-- Any two places outside a finite set are joined by a path avoiding it. -/
theorem joinedIn_compl_finset (S : Finset (Place ℂ F)) {P Q : Place ℂ F}
    (hP : P ∉ S) (hQ : Q ∉ S) :
    JoinedIn ({x : Place ℂ F | x ∉ S} : Set (Place ℂ F)) P Q := by
  obtain ⟨x, _hx, h⟩ := isPathConnected_compl_finset S
  exact (h hP).symm.trans (h hQ)

omit [IsManifold 𝓘(ℂ, ℂ) ⊤ (Place ℂ F)] in
/-- Any two places outside a finite set are joined by a path avoiding it, in unfolded form. -/
theorem exists_path_avoiding (S : Finset (Place ℂ F)) {P Q : Place ℂ F}
    (hP : P ∉ S) (hQ : Q ∉ S) :
    ∃ γ : Path P Q, ∀ t : unitInterval, γ t ∉ S :=
  joinedIn_compl_finset S hP hQ

end Place

end AlgebraicCurve

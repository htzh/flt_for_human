/-
The maximum principle on a compact connected complex manifold, and the resulting bound on the
dimension of the space of functions with bounded poles: a meromorphic function whose order is
non-negative at every chart centre is eventually constant, and a family of functions whose orders
are bounded below by a divisor `D` is linearly dependent as soon as its cardinality exceeds
`deg D + 1`.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's.

The constancy row is the maximum principle: a meromorphic function of non-negative order has no
poles, so its local analytic representatives glue into a global holomorphic function on a compact
connected manifold, which is constant. The bound row is the induction on the degree of `D` that
pays for one pole at a time: for each generator take its leading coefficient at a point where `D`
is positive (a removable singularity of the weighted function), and either all the coefficients
vanish — whence the induction hypothesis applies to the original family — or one does not, and
subtracting a multiple of that generator from every other lowers `D` by one.

spec-pin: Theorems/Thm_Manifold_exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg.lean
spec-pin: P2M/Sol/S_Manifold_exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg.lean
spec-pin: Theorems/Thm_Manifold_exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card.lean
spec-pin: P2M/Sol/S_Manifold_exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card.lean
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.Complex

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff Topology

namespace Manifold

section ChartReading

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The chart at a point. -/
abbrev φ (x : M) : PartialEquiv M ℂ := extChartAt 𝓘(ℂ, ℂ) x

/-- The image of a point under its own chart. -/
abbrev ctr (x : M) : ℂ := extChartAt 𝓘(ℂ, ℂ) x x

/-- The chart reading of a function at a point. -/
abbrev rd (g : M → ℂ) (x : M) : ℂ → ℂ := fun z => g ((φ x).symm z)

end ChartReading

namespace MeromorphicConstancyProof

/-- Where the order of a meromorphic function at a point is non-negative, the function agrees off
the point with a function analytic at it. -/
private theorem exists_analyticAt_eventuallyEq {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c)
    (h0 : 0 ≤ meromorphicOrderAt f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ f =ᶠ[𝓝[≠] c] G := by
  by_cases htop : meromorphicOrderAt f c = ⊤
  · refine ⟨0, analyticAt_const, ?_⟩
    exact meromorphicOrderAt_eq_top_iff.1 htop
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    have hn0 : 0 ≤ n := by
      rw [← hn] at h0
      exact_mod_cast h0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    obtain ⟨G, hG, -, hev⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    refine ⟨fun z => (z - c) ^ (k : ℤ) • G z, ?_, hev⟩
    have h1 : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (k : ℤ)) c := by
      simp_rw [zpow_natCast]
      exact (analyticAt_id.sub analyticAt_const).pow k
    exact h1.smul hG

/-- A property holding off a point holds eventually near every point off it: the punctured
neighbourhood of a point off the centre is a neighbourhood there. -/
private theorem eventually_eventually_of_punctured {c : ℂ} {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[≠] c, P z) : ∀ᶠ z in 𝓝[≠] c, ∀ᶠ z' in 𝓝 z, P z' := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with z hz hne
  have hne' : ∀ᶠ z' in 𝓝 z, z' ≠ c := isOpen_compl_singleton.mem_nhds hne
  filter_upwards [hz, hne'] with z' h1 h2
  exact h1 h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The chart reading at one point is the chart reading at another, composed with the change of
coordinates, on the common source. -/
private theorem rd_eq_comp (g : M → ℂ) {x y : M} {w : ℂ} (hw : (φ y).symm w ∈ (φ x).source) :
    rd g y w = rd g x (φ x ((φ y).symm w)) := by
  simp only [rd]
  rw [(φ x).left_inv hw]

/-- The inverse chart at one point lands in the source of the chart at another on a neighbourhood,
provided it does so at the point. -/
private theorem eventually_symm_mem_source {x y : M} {w : ℂ} (hw : w ∈ (φ y).target)
    (hx : (φ y).symm w ∈ (φ x).source) : ∀ᶠ w' in 𝓝 w, (φ y).symm w' ∈ (φ x).source :=
  (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds (extChartAt_source_mem_nhds' hx)

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The change of coordinates between two charts is analytic, on the common source. -/
private theorem analyticAt_transition (x y : M) {w : ℂ} (hw : w ∈ (φ y).target)
    (hx : (φ y).symm w ∈ (φ x).source) : AnalyticAt ℂ (φ x ∘ (φ y).symm) w := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) x y
  have hsrc : ((φ y).symm ≫ φ x).source ∈ 𝓝 w := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hw) ?_
    exact (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds (extChartAt_source_mem_nhds' hx)
  exact (hcd.contDiffAt hsrc).analyticAt

/-- The germ of the analytic representative at the centre of the chart at `x`, transported along the
inverse chart at `x`, is the germ of `G x`: the representative varies continuously in the point. -/
private theorem key (g : M → ℂ) (G : M → ℂ → ℂ) (hGan : ∀ x, AnalyticAt ℂ (G x) (ctr x))
    (hGeq : ∀ x, rd g x =ᶠ[𝓝[≠] (ctr x)] G x) (x : M) :
    (fun z => G ((φ x).symm z) (ctr ((φ x).symm z))) =ᶠ[𝓝 (ctr x)] G x := by
  have hoff : ∀ᶠ z in 𝓝[≠] (ctr x), G ((φ x).symm z) (ctr ((φ x).symm z)) = G x z := by
    have h1 := eventually_eventually_of_punctured (hGeq x)
    have h2 : ∀ᶠ z in 𝓝[≠] (ctr x), AnalyticAt ℂ (G x) z :=
      mem_nhdsWithin_of_mem_nhds (hGan x).eventually_analyticAt
    have h3 : ∀ᶠ z in 𝓝[≠] (ctr x), z ∈ (φ x).target :=
      mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds x)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hzt
    set y : M := (φ x).symm z with hy
    have hysrc : y ∈ (φ x).source := (φ x).map_target hzt
    have hτ0 : (φ x ∘ (φ y).symm) (ctr y) = z := by
      show φ x ((φ y).symm (ctr y)) = z
      rw [extChartAt_to_inv, hy, (φ x).right_inv hzt]
    have hτc : ContinuousAt (φ x ∘ (φ y).symm) (ctr y) :=
      (analyticAt_transition x y (mem_extChartAt_target y)
        (by rw [extChartAt_to_inv]; exact hysrc)).continuousAt
    have hchg : rd g y =ᶠ[𝓝 (ctr y)] (G x ∘ (φ x ∘ (φ y).symm)) := by
      have hs : ∀ᶠ w in 𝓝 (ctr y), (φ y).symm w ∈ (φ x).source :=
        eventually_symm_mem_source (mem_extChartAt_target y)
          (by rw [extChartAt_to_inv]; exact hysrc)
      have hG : ∀ᶠ w in 𝓝 (ctr y), rd g x ((φ x ∘ (φ y).symm) w) = G x ((φ x ∘ (φ y).symm) w) := by
        have : ∀ᶠ w' in 𝓝 ((φ x ∘ (φ y).symm) (ctr y)), rd g x w' = G x w' := by
          rw [hτ0]; exact hz1
        exact hτc.eventually this
      filter_upwards [hs, hG] with w hw hGw
      rw [rd_eq_comp g hw]
      exact hGw
    have hlim1 : Tendsto (rd g y) (𝓝[≠] (ctr y)) (𝓝 (G y (ctr y))) :=
      ((hGan y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hGeq y).symm
    have hlim2 : Tendsto (rd g y) (𝓝[≠] (ctr y)) (𝓝 (G x z)) := by
      have hc : ContinuousAt (G x ∘ (φ x ∘ (φ y).symm)) (ctr y) := by
        refine ContinuousAt.comp ?_ hτc
        rw [hτ0]; exact hz2.continuousAt
      have := hc.tendsto
      rw [Function.comp_apply, hτ0] at this
      exact (this.mono_left nhdsWithin_le_nhds).congr'
        (hchg.filter_mono nhdsWithin_le_nhds).symm
    exact tendsto_nhds_unique hlim1 hlim2
  rw [Filter.EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
  refine ⟨hoff, ?_⟩
  rw [eventually_pure, extChartAt_to_inv]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
/-- A function whose chart reading is analytic at the centre is complex differentiable there. -/
private theorem mdifferentiableAt_of_analyticAt (gt : M → ℂ) (x : M)
    (han : AnalyticAt ℂ (fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) (extChartAt 𝓘(ℂ, ℂ) x x)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) gt x := by
  rw [mdifferentiableAt_iff]
  constructor
  · have hc : ContinuousAt ((fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) ∘ extChartAt 𝓘(ℂ, ℂ) x)
        x := han.continuousAt.comp (continuousAt_extChartAt x)
    refine hc.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ, ℂ) x).left_inv hy]
  · have : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x gt =
        fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z) := by
      ext z
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq]
    rw [this]
    exact han.differentiableAt.differentiableWithinAt

/-- A meromorphic function with non-negative order everywhere is eventually constant on a compact
connected manifold. -/
private theorem constancy [CompactSpace M] [ConnectedSpace M] (g : M → ℂ)
    (hg : ∀ x, MeromorphicAt (rd g x) (ctr x)) (hg0 : ∀ x, 0 ≤ meromorphicOrderAt (rd g x) (ctr x)) :
    ∃ C : ℂ, ∀ x, rd g x =ᶠ[𝓝[≠] (ctr x)] fun _ => C := by
  choose G hGan hGeq using fun x => exists_analyticAt_eventuallyEq (hg x) (hg0 x)
  have hkey : ∀ x, (fun z => G ((φ x).symm z) (ctr ((φ x).symm z))) =ᶠ[𝓝 (ctr x)] G x :=
    key g G hGan hGeq
  have han : ∀ x, AnalyticAt ℂ (fun z => (fun y => G y (ctr y)) ((φ x).symm z)) (ctr x) := fun x =>
    (hGan x).congr (hkey x).symm
  have hmd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => G y (ctr y)) := fun x =>
    mdifferentiableAt_of_analyticAt _ x (han x)
  obtain ⟨C, hC⟩ := hmd.exists_eq_const_of_compactSpace
  refine ⟨C, fun x => ?_⟩
  have h1 : G x =ᶠ[𝓝 (ctr x)] fun _ => C := by
    filter_upwards [hkey x] with z hz
    rw [← hz]
    exact congrFun hC ((φ x).symm z)
  exact (hGeq x).trans (h1.filter_mono nhdsWithin_le_nhds)

end MeromorphicConstancyProof

open MeromorphicConstancyProof in
/-- **A meromorphic function of non-negative order on a compact connected complex manifold is
eventually constant**: at every chart centre it agrees, off the centre, with the same constant. -/
theorem exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [CompactSpace M] [ConnectedSpace M]
    (g : M → ℂ)
    (hg : ∀ x : M, MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x))
    (hg0 : ∀ x : M, 0 ≤ meromorphicOrderAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x)) :
    ∃ C : ℂ, ∀ x : M, (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) x x)] fun _ => C :=
  constancy g hg hg0

namespace MeromorphicDimensionBoundProof

section Germs

variable {f f₁ f₂ G G₁ G₂ : ℂ → ℂ} {c : ℂ}

/-- The analytic representative of a function of non-negative order, off the point. -/
private theorem exists_analyticAt_eventuallyEq (hf : MeromorphicAt f c) (h0 : 0 ≤ meromorphicOrderAt f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ f =ᶠ[𝓝[≠] c] G := by
  by_cases htop : meromorphicOrderAt f c = ⊤
  · refine ⟨0, analyticAt_const, ?_⟩
    exact meromorphicOrderAt_eq_top_iff.1 htop
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    have hn0 : 0 ≤ n := by
      rw [← hn] at h0
      exact_mod_cast h0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    obtain ⟨G, hG, -, hev⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    refine ⟨fun z => (z - c) ^ (k : ℤ) • G z, ?_, hev⟩
    have h1 : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (k : ℤ)) c := by
      simp_rw [zpow_natCast]
      exact (analyticAt_id.sub analyticAt_const).pow k
    exact h1.smul hG

/-- Two analytic functions agreeing off a point agree at it. -/
private theorem apply_eq_of_eventuallyEq (h₁ : AnalyticAt ℂ G₁ c) (h₂ : AnalyticAt ℂ G₂ c)
    (h : G₁ =ᶠ[𝓝[≠] c] G₂) : G₁ c = G₂ c :=
  tendsto_nhds_unique_of_eventuallyEq (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h

/-- The function `f` cleared of its pole of order at most `k` at `c`. -/
private abbrev wt (k : ℕ) (c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => (z - c) ^ k * f z

/-- A power of the coordinate is meromorphic. -/
private theorem meromorphicAt_pow_sub (k : ℕ) (c : ℂ) : MeromorphicAt (fun z : ℂ => (z - c) ^ k) c :=
  ((analyticAt_id.sub analyticAt_const).pow k).meromorphicAt

/-- Its order is the exponent. -/
private theorem meromorphicOrderAt_pow_sub (k : ℕ) (c : ℂ) :
    meromorphicOrderAt (fun z : ℂ => (z - c) ^ k) c = (k : ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_pow_sub k c)).2 ⟨1, analyticAt_const,
    one_ne_zero, Eventually.of_forall fun z => ?_⟩
  simp [zpow_natCast]

/-- Clearing a pole preserves meromorphy. -/
private theorem meromorphicAt_wt (k : ℕ) (hf : MeromorphicAt f c) : MeromorphicAt (wt k c f) c :=
  (meromorphicAt_pow_sub k c).mul hf

/-- Clearing a pole raises the order by the exponent. -/
private theorem meromorphicOrderAt_wt (k : ℕ) (hf : MeromorphicAt f c) :
    meromorphicOrderAt (wt k c f) c = (k : ℤ) + meromorphicOrderAt f c := by
  rw [show wt k c f = (fun z : ℂ => (z - c) ^ k) * f from rfl,
    meromorphicOrderAt_mul (meromorphicAt_pow_sub k c) hf, meromorphicOrderAt_pow_sub]

/-- The order bound in terms of the cleared function: having a pole of order at most `k` is
non-negativity of the cleared function's order. -/
private theorem le_order_iff (k : ℕ) (hf : MeromorphicAt f c) :
    ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c ↔ 0 ≤ meromorphicOrderAt (wt k c f) c := by
  rw [meromorphicOrderAt_wt k hf]
  generalize meromorphicOrderAt f c = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    norm_cast
    omega

/-- The cleared function has an analytic representative at the point. -/
private theorem exists_rep (k : ℕ) (hf : MeromorphicAt f c)
    (hk : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ wt k c f =ᶠ[𝓝[≠] c] G :=
  exists_analyticAt_eventuallyEq (meromorphicAt_wt k hf) ((le_order_iff k hf).1 hk)

section
open Classical

/-- The leading coefficient of `f` of order `k` at `c`: the value at `c` of the analytic
representative of the cleared function. -/
private def lead (k : ℕ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  if h : ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ wt k c f =ᶠ[𝓝[≠] c] G then h.choose c else 0

end

/-- The leading coefficient computed from any analytic representative. -/
private theorem lead_eq {k : ℕ} (hG : AnalyticAt ℂ G c) (heq : wt k c f =ᶠ[𝓝[≠] c] G) :
    lead k f c = G c := by
  have h : ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ wt k c f =ᶠ[𝓝[≠] c] G := ⟨G, hG, heq⟩
  unfold lead
  rw [dite_eq_left h]
  exact apply_eq_of_eventuallyEq h.choose_spec.1 hG (h.choose_spec.2.symm.trans heq)

/-- The leading coefficient is additive, where both functions satisfy the order bound. -/
private theorem lead_add {k : ℕ} (h₁ : MeromorphicAt f₁ c)
    (hk₁ : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f₁ c)
    (h₂ : MeromorphicAt f₂ c) (hk₂ : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f₂ c) :
    lead k (f₁ + f₂) c = lead k f₁ c + lead k f₂ c := by
  obtain ⟨G₁, hG₁, he₁⟩ := exists_rep k h₁ hk₁
  obtain ⟨G₂, hG₂, he₂⟩ := exists_rep k h₂ hk₂
  have he : wt k c (f₁ + f₂) =ᶠ[𝓝[≠] c] (G₁ + G₂) := by
    filter_upwards [he₁, he₂] with z h1 h2
    simp only [wt, Pi.add_apply] at h1 h2 ⊢
    rw [mul_add, h1, h2]
  rw [lead_eq (hG₁.add hG₂) he, lead_eq hG₁ he₁, lead_eq hG₂ he₂, Pi.add_apply]

/-- The leading coefficient is homogeneous. -/
private theorem lead_smul {k : ℕ} (a : ℂ) (h₁ : MeromorphicAt f c)
    (hk₁ : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c) :
    lead k (a • f) c = a * lead k f c := by
  obtain ⟨G, hG, he⟩ := exists_rep k h₁ hk₁
  have he' : wt k c (a • f) =ᶠ[𝓝[≠] c] (a • G) := by
    filter_upwards [he] with z h1
    simp only [wt, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]; ring
  rw [lead_eq (hG.const_smul (c := a)) he', lead_eq hG he, Pi.smul_apply, smul_eq_mul]

/-- A vanishing leading coefficient of order `k + 1` lowers the order bound to `k`: the cleared
function vanishes at the point, and dividing it by the coordinate again leaves it analytic. -/
private theorem le_order_of_lead_eq_zero {k : ℕ} (hf : MeromorphicAt f c)
    (hk : ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (h0 : lead (k + 1) f c = 0) : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c := by
  obtain ⟨G, hG, he⟩ := exists_rep (k + 1) hf hk
  have hGc : G c = 0 := by rw [← lead_eq hG he, h0]
  have hG₁ : AnalyticAt ℂ (dslope G c) c := by
    obtain ⟨p, hp⟩ := hG
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hfac : ∀ z, G z = (z - c) * dslope G c z := fun z => by
    have := sub_smul_dslope G c z
    rw [smul_eq_mul, hGc, sub_zero] at this
    exact this.symm
  have he' : wt k c f =ᶠ[𝓝[≠] c] dslope G c := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at he ⊢
    filter_upwards [he] with z hz hne
    have hz' := hz hne
    simp only [wt] at hz' ⊢
    rw [hfac z, pow_succ] at hz'
    have hzc : z - c ≠ 0 := sub_ne_zero.2 hne
    have : (z - c) * ((z - c) ^ k * f z) = (z - c) * dslope G c z := by
      rw [← hz']; ring
    exact mul_left_cancel₀ hzc this
  rw [le_order_iff k hf, meromorphicOrderAt_congr he']
  exact hG₁.meromorphicOrderAt_nonneg

end Germs

section Bounded

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The poles of `ψ` are bounded below by the divisor `D`, in every chart. -/
def Bdd (D : M →₀ ℕ) (ψ : M → ℂ) : Prop :=
  ∀ x : M, MeromorphicAt (rd ψ x) (ctr x) ∧
    ((-(D x : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (rd ψ x) (ctr x)

variable {D : M →₀ ℕ}

/-- The zero function satisfies every pole bound. -/
private theorem Bdd.zero : Bdd D (0 : M → ℂ) := fun x => by
  refine ⟨MeromorphicAt.const 0 (ctr x), ?_⟩
  have : rd (0 : M → ℂ) x = fun _ => (0 : ℂ) := rfl
  rw [this, meromorphicOrderAt_const]
  simp

/-- A sum of functions with bounded poles has bounded poles: the order of a sum is at least the
smaller order. -/
private theorem Bdd.add {ψ₁ ψ₂ : M → ℂ} (h₁ : Bdd D ψ₁) (h₂ : Bdd D ψ₂) : Bdd D (ψ₁ + ψ₂) := fun x => by
  have e : rd (ψ₁ + ψ₂) x = rd ψ₁ x + rd ψ₂ x := rfl
  refine ⟨by rw [e]; exact (h₁ x).1.add (h₂ x).1, ?_⟩
  rw [e]
  exact (le_min (h₁ x).2 (h₂ x).2).trans (meromorphicOrderAt_add (h₁ x).1 (h₂ x).1)

/-- A scalar multiple of a function with bounded poles has bounded poles. -/
private theorem Bdd.smul {ψ : M → ℂ} (a : ℂ) (h : Bdd D ψ) : Bdd D (a • ψ) := fun x => by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact Bdd.zero x
  have e : rd (a • ψ) x = (fun _ => a) * rd ψ x := by
    funext z; simp [rd, smul_eq_mul]
  have hc : MeromorphicAt (fun _ : ℂ => a) (ctr x) := MeromorphicAt.const a _
  refine ⟨by rw [e]; exact hc.mul (h x).1, ?_⟩
  rw [e, meromorphicOrderAt_mul hc (h x).1, meromorphicOrderAt_const, ite_eq_right ha, zero_add]
  exact (h x).2

/-- A difference of functions with bounded poles has bounded poles. -/
private theorem Bdd.sub {ψ₁ ψ₂ : M → ℂ} (h₁ : Bdd D ψ₁) (h₂ : Bdd D ψ₂) : Bdd D (ψ₁ - ψ₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ ψ₂]
  exact h₁.add (h₂.smul (-1))

/-- A finite linear combination of functions with bounded poles has bounded poles. -/
private theorem Bdd.sum {ι : Type*} (s : Finset ι) {ψ : ι → M → ℂ} (c : ι → ℂ) (h : ∀ i, Bdd D (ψ i)) :
    Bdd D (∑ i ∈ s, c i • ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Bdd.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact ((h i).smul (c i)).add ih

/-- Where the leading coefficient at a point of positive multiplicity vanishes, the pole bound
lowers by one. -/
private theorem Bdd.of_lead_eq_zero {ψ : M → ℂ} (h : Bdd D ψ) {x₀ : M} (hx₀ : 1 ≤ D x₀)
    (h0 : lead (D x₀) (rd ψ x₀) (ctr x₀) = 0) : Bdd (D - Finsupp.single x₀ 1) ψ := by
  classical
  intro x
  refine ⟨(h x).1, ?_⟩
  rw [Finsupp.tsub_apply]
  by_cases hx : x₀ = x
  · subst hx
    rw [Finsupp.single_eq_same]
    obtain ⟨k, hk⟩ : ∃ k, D x₀ = k + 1 := ⟨D x₀ - 1, by omega⟩
    rw [hk] at h0 ⊢
    rw [Nat.add_sub_cancel]
    exact le_order_of_lead_eq_zero (h x₀).1 (by rw [← hk]; exact (h x₀).2) h0
  · rw [Finsupp.single_apply, ite_eq_right hx, Nat.sub_zero]
    exact (h x).2

end Bounded

section Bound

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
variable [CompactSpace M] [ConnectedSpace M]

/-- The degree of a divisor, in the `ℕ`-valued spelling of the bound. -/
abbrev degN (D : M →₀ ℕ) : ℕ := D.sum fun _ n => n

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [CompactSpace M]
  [ConnectedSpace M] in
/-- A divisor of degree zero is zero: the degree is a sum of non-negative terms over the support. -/
theorem degN_eq_zero_iff (D : M →₀ ℕ) : degN D = 0 ↔ D = 0 := by
  constructor
  · intro h
    rw [degN, Finsupp.sum, Finset.sum_eq_zero_iff] at h
    ext x
    by_cases hx : x ∈ D.support
    · exact h x hx
    · exact Finsupp.notMem_support_iff.1 hx
  · rintro rfl; rfl

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Removing one point of positive multiplicity lowers the degree by one. -/
theorem degN_sub_single {D : M →₀ ℕ} {x₀ : M} (hx₀ : 1 ≤ D x₀) :
    degN (D - Finsupp.single x₀ 1) + 1 = degN D := by
  classical
  have hle : Finsupp.single x₀ 1 ≤ D := by
    intro x
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hx₀
    · exact Nat.zero_le _
  have hD : D = (D - Finsupp.single x₀ 1) + Finsupp.single x₀ 1 := (tsub_add_cancel_of_le hle).symm
  conv_rhs => rw [hD]
  rw [degN, degN, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

/-- The bound at degree zero: more non-zero functions than one are linearly dependent, with the
dependence exact off every chart centre. -/
theorem base {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ) (hψ : ∀ i, Bdd 0 (ψ i))
    (hcard : 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x, rd (∑ i, c i • ψ i) x =ᶠ[𝓝[≠] (ctr x)] 0 := by
  classical
  have hconst : ∀ i, ∃ C : ℂ, ∀ x, rd (ψ i) x =ᶠ[𝓝[≠] (ctr x)] fun _ => C := fun i =>
    Manifold.exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg (ψ i)
      (fun x => (hψ i x).1) (fun x => by have h__af := (hψ i x).2; simp at h__af; exact h__af)
  choose C hC using hconst
  obtain ⟨i₁, i₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  by_cases h1 : C i₁ = 0
  · refine ⟨Pi.single i₁ (1 : ℂ), fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h i₁),
      fun x => ?_⟩
    have : rd (∑ i, (Pi.single i₁ (1 : ℂ) : ι → ℂ) i • ψ i) x = rd (ψ i₁) x := by
      funext z
      simp only [rd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [this]
    filter_upwards [hC i₁ x] with z hz
    rw [hz, h1, Pi.zero_apply]
  · refine ⟨Pi.single i₁ (C i₂) - Pi.single i₂ (C i₁), fun h => h1 ?_, fun x => ?_⟩
    · have := congrFun h i₂
      simp only [Pi.sub_apply, Pi.single_apply, ite_eq_right hne.symm, zero_sub,
        Pi.zero_apply, neg_eq_zero] at this
      exact this
    · have : rd (∑ i, (Pi.single i₁ (C i₂) - Pi.single i₂ (C i₁) : ι → ℂ) i • ψ i) x =
          C i₂ • rd (ψ i₁) x - C i₁ • rd (ψ i₂) x := by
        funext z
        simp only [rd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [this]
      filter_upwards [hC i₁ x, hC i₂ x] with z h₁ h₂
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₁, h₂, Pi.zero_apply]
      ring

/-- The bound by induction on the degree of the pole divisor. -/
theorem bound (n : ℕ) : ∀ (D : M →₀ ℕ), degN D = n → ∀ {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ),
    (∀ i, Bdd D (ψ i)) → n + 1 < Fintype.card ι →
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x, rd (∑ i, c i • ψ i) x =ᶠ[𝓝[≠] (ctr x)] 0 := by
  classical
  induction n with
  | zero =>
    intro D hD ι _ ψ hψ hcard
    rw [degN_eq_zero_iff] at hD
    subst hD
    exact base ψ hψ hcard
  | succ n ih =>
    intro D hD ι _ ψ hψ hcard
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, 1 ≤ D x₀ := by
      by_contra hcon
      push Not at hcon
      have : D = 0 := by ext x; have := hcon x; simpa using Nat.lt_one_iff.1 this
      rw [this] at hD; simp [degN] at hD
    have hdeg' : degN (D - Finsupp.single x₀ 1) = n := by
      have := degN_sub_single hx₀
      rw [hD] at this
      omega
    let lam : ι → ℂ := fun i => lead (D x₀) (rd (ψ i) x₀) (ctr x₀)
    by_cases hall : ∀ i, lam i = 0
    · exact ih _ hdeg' ψ (fun i => (hψ i).of_lead_eq_zero hx₀ (hall i)) (by omega)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      let ι' := {i : ι // i ≠ i₀}
      let ψ' : ι' → M → ℂ := fun i => ψ i - (lam i / lam i₀) • ψ i₀
      have hψ' : ∀ i : ι', Bdd (D - Finsupp.single x₀ 1) (ψ' i) := by
        intro i
        have hB : Bdd D (ψ' i) := (hψ i).sub ((hψ i₀).smul _)
        refine hB.of_lead_eq_zero hx₀ ?_
        set a : ℂ := -(lam i / lam i₀) with ha
        have hm : MeromorphicAt (a • rd (ψ i₀) x₀) (ctr x₀) := (((hψ i₀).smul a) x₀).1
        have ho : ((-(D x₀ : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (a • rd (ψ i₀) x₀) (ctr x₀) :=
          (((hψ i₀).smul a) x₀).2
        have e : rd (ψ' i) x₀ = rd (ψ i) x₀ + a • rd (ψ i₀) x₀ := by
          funext z; simp [ψ', rd, smul_eq_mul, ha]; ring
        rw [e, lead_add (hψ i x₀).1 (hψ i x₀).2 hm ho, lead_smul a (hψ i₀ x₀).1 (hψ i₀ x₀).2]
        show lam i + -(lam i / lam i₀) * lam i₀ = 0
        field_simp
        ring
      have hcard' : n + 1 < Fintype.card ι' := by
        have : Fintype.card ι' = Fintype.card ι - 1 := by
          simp [ι', Fintype.card_subtype_compl]
        omega
      obtain ⟨c', hc'0, hc'⟩ := ih _ hdeg' ψ' hψ' hcard'
      let c : ι → ℂ := fun i =>
        if h : i = i₀ then -(∑ j : ι', c' j * (lam j / lam i₀)) else c' ⟨i, h⟩
      have hsum : ∑ i, c i • ψ i = ∑ j : ι', c' j • ψ' j := by
        have hL : ∑ i, c i • ψ i = c i₀ • ψ i₀ + ∑ j : ι', c' j • ψ (j : ι) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => c i • ψ i) (Finset.mem_univ i₀)]
          congr 1
          rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀)
            (fun i => by simp)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c, dite_eq_right j.2]
        have hR : ∑ j : ι', c' j • ψ' j =
            ∑ j : ι', c' j • ψ (j : ι) + (-(∑ j : ι', c' j * (lam j / lam i₀))) • ψ i₀ := by
          simp only [ψ', smul_sub, Finset.sum_sub_distrib, smul_smul, neg_smul, Finset.sum_smul]
          abel
        rw [hL, hR, add_comm]
        simp only [c, dite_eq_left rfl]
      refine ⟨c, ?_, fun x => by rw [hsum]; exact hc' x⟩
      intro hc0
      apply hc'0
      funext j
      have := congrFun hc0 (j : ι)
      simp only [c, dite_eq_right j.2, Pi.zero_apply] at this
      exact this

end Bound

end MeromorphicDimensionBoundProof

open MeromorphicDimensionBoundProof in
/-- **The dimension bound**: a family of functions whose poles are bounded below by a divisor `D`
is linearly dependent as soon as it has more than `deg D + 1` members, with a non-zero coefficient
vector, and the dependence is exact off every chart centre. -/
theorem exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [CompactSpace M] [ConnectedSpace M]
    (D : M →₀ ℕ) {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ)
    (hψ : ∀ i x, MeromorphicAt (fun z : ℂ => ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x))
    (hord : ∀ i x, ((-(D x : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) (extChartAt 𝓘(ℂ, ℂ) x x))
    (hcard : (D.sum fun _ n => n) + 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x : M, (fun z : ℂ => ∑ i, c i * ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) x x)] 0 := by
  obtain ⟨c, hc0, hc⟩ := bound (degN D) D rfl ψ (fun i x => ⟨hψ i x, hord i x⟩) hcard
  refine ⟨c, hc0, fun x => ?_⟩
  have : (fun z : ℂ => ∑ i, c i * ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) = rd (∑ i, c i • ψ i) x := by
    funext z
    simp [rd, Finset.sum_apply, smul_eq_mul]
  rw [this]
  exact hc x

end Manifold

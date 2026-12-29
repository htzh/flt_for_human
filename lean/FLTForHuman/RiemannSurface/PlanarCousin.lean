/-
# Planar additive Cousin splitting for a finite open cover of a ball

This module converts the analytic `∂̄`-solvability engine (`PlanarDbarOpenDisk`) into the
function-level statement needed for single-disk acyclicity of `O_X`: a holomorphic `1`-cocycle
on a finite open cover of a planar ball is a coboundary of holomorphic `0`-cochains.

The proof is Forster's standard partition-of-unity argument.  A smooth partition of unity
subordinate to a slight enlargement of the cover is used to split the cocycle smoothly; the
glued `∂̄`-datum is solved on the ball by `PlanarDbarOpenDisk.dbar_solvable_open_disk`; the
holomorphic correction gives the desired holomorphic `0`-cochains.
-/
module

public import FLTForHuman.RiemannSurface.PlanarDbarOpenDisk
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter Metric

namespace RiemannSurface.PlanarCousin

open PlanarDbarDisk
open PlanarDbarDiskCohomology
open PlanarDbarOpenDisk

/-! ## The `∂̄` product rule and finite-sum rule -/

lemma dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = f z * dbar g z + g z * dbar f z := by
  rw [dbar, dbar, dbar]
  rw [fderiv_fun_mul hf hg]
  simp only [ ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma dbar_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ t, DifferentiableAt ℝ (f i) z) :
    dbar (fun x => ∑ i ∈ t, f i x) z = ∑ i ∈ t, dbar (f i) z := by
  classical
  revert hf
  refine Finset.induction_on t ?base ?step
  · intro hf
    simp [dbar]
  · intro a s ha ih hf
    have hfa : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) z :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsumdiff : DifferentiableAt ℝ (fun x => ∑ i ∈ s, f i x) z :=
      DifferentiableAt.fun_sum hfs
    have hsplit : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsplit]
    rw [PlanarDbarOpenDisk.dbar_add hfa hsumdiff]
    rw [ih hfs, Finset.sum_insert ha]

/-! ## Partition of unity supported in a slight enlargement -/

/-- Given a finite open cover of `ball c R⁺` (with `R < R⁺`), there exist smooth
complex-valued functions `φ i` such that `tsupport (φ i) ⊆ Ω⁺ i`, the `φ i` sum to `1` on
`closedBall c R`, and each `φ i` vanishes on the closed ball outside `Ω⁺ i`. -/
lemma exists_partition_of_unity
    (c : ℂ) {R Rplus : ℝ} (hRR : R < Rplus)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ωplus : ι → Set ℂ) (hΩplus_open : ∀ i, IsOpen (Ωplus i))
    (hcover_plus : Metric.ball c Rplus ⊆ ⋃ i, Ωplus i) :
    ∃ φ : ι → ℂ → ℂ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ Ωplus i) ∧
      (∀ x ∈ closedBall c R, ∑ i, φ i x = 1) ∧
      (∀ i x, x ∉ Ωplus i → φ i x = 0) := by
  classical
  -- The index set: `Option ι`, where `none` covers the complement of the closed ball.
  let U : Option ι → Set ℂ := fun o =>
    match o with
    | none => (Metric.closedBall c R)ᶜ
    | some i => Ωplus i
  have hUopen : ∀ o, IsOpen (U o) := by
    intro o
    cases o with
    | none => exact Metric.isClosed_closedBall.isOpen_compl
    | some i => exact hΩplus_open i
  have hcover : Metric.closedBall c R ⊆ ⋃ o, U o := by
    intro x hx
    have hx' : x ∈ Metric.ball c Rplus := by
      rw [Metric.mem_ball]
      have hxR : dist x c ≤ R := Metric.mem_closedBall.mp hx
      linarith
    have hxU := hcover_plus hx'
    rw [Set.mem_iUnion] at hxU
    obtain ⟨i, hi⟩ := hxU
    exact Set.mem_iUnion.mpr ⟨some i, hi⟩
  have hs : IsClosed (Metric.closedBall c R) := Metric.isClosed_closedBall
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, ℂ)) hs U hUopen hcover
  let φ : ι → ℂ → ℂ := fun i x => ((ρ (some i) x : ℝ) : ℂ)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro i
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => (ρ (some i) x : ℝ)) :=
      contMDiff_iff_contDiff.mp (ρ (some i)).contMDiff
    exact Complex.ofRealCLM.contDiff.comp hcd
  · intro i
    -- support of the complex-valued function is contained in that of the real one
    have hsub : tsupport (φ i) ⊆ tsupport (fun x => (ρ (some i) x : ℝ)) := by
      apply closure_mono
      intro x hx
      simp only [Function.mem_support, φ] at hx ⊢
      intro h0
      apply hx
      rw [h0]
      simp
    exact hsub.trans (hρ (some i))
  · intro x hx
    -- `ρ none x = 0` because its topological support is disjoint from the closed ball
    have hnone_supp : x ∉ tsupport (ρ none) := by
      intro hmem
      have hsub := hρ none hmem
      exact hsub (by simpa [Metric.mem_closedBall] using hx)
    have hnone : ρ none x = 0 := by
      by_contra hne
      exact hnone_supp (subset_tsupport _ hne)
    have hsum' : (∑ i : ι, (ρ (some i) x : ℝ)) = 1 := by
      have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [Fintype.sum_option] at h
      simpa [hnone] using h
    calc ∑ i : ι, φ i x = ((∑ i : ι, (ρ (some i) x : ℝ)) : ℂ) := by
          simp [φ, Complex.ofReal_sum]
      _ = 1 := by exact_mod_cast hsum' 
  · intro i x hx
    have hnot : x ∉ tsupport (ρ (some i)) := by
      intro hmem
      exact hx (hρ (some i) hmem)
    have hreal : ρ (some i) x = 0 := by
      by_contra hne
      exact hnot (subset_tsupport _ hne)
    simp [φ, hreal]


/-! ## Local holomorphy from `∂̄ = 0` -/

lemma differentiableAt_of_dbar_eq_zero_local {f : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hdb : dbar f x = 0) : DifferentiableAt ℂ f x := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hf, ?_⟩
  have h2 : (fderiv ℝ f x) 1 + Complex.I * (fderiv ℝ f x) Complex.I = 0 := by
    have := hdb
    rw [dbar] at this
    field_simp at this
    linear_combination this
  have hD1 : (fderiv ℝ f x) 1 = -(Complex.I * (fderiv ℝ f x) Complex.I) := by
    linear_combination h2
  rw [hD1, smul_eq_mul, mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

/-! ## The planar additive Cousin splitting -/

/-- **Planar additive Cousin splitting on a ball.**  Let `Ωplus` be a finite open cover of a
slightly larger ball `ball c Rplus` (`R < Rplus`) and let `Ω i = Ωplus i ∩ ball c R`.  Every
holomorphic `1`-cocycle on the `Ωplus i` splits holomorphically on the smaller cover `Ω i`: there
are holomorphic `u i` on `Ω i` with `z i j = u j - u i` on `Ω i ∩ Ω j`. -/
theorem planar_cousin_split
    (c : ℂ) {R Rplus : ℝ} (hR : 0 < R) (hRR : R < Rplus)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω Ωplus : ι → Set ℂ)
    (hΩ_open : ∀ i, IsOpen (Ω i))
    (hΩplus_open : ∀ i, IsOpen (Ωplus i))
    (hΩ_eq : ∀ i, Ω i = Ωplus i ∩ Metric.ball c R)
    (hcover_plus : Metric.ball c Rplus ⊆ ⋃ i, Ωplus i)
    (z : ∀ i j, ℂ → ℂ)
    (hz_holo : ∀ i j, DifferentiableOn ℂ (z i j) (Ωplus i ∩ Ωplus j))
    (hz_cocycle : ∀ i j k, ∀ x ∈ Ωplus i ∩ Ωplus j ∩ Ωplus k,
      z j k x - z i k x + z i j x = 0) :
    ∃ u : ∀ i, ℂ → ℂ, (∀ i, DifferentiableOn ℂ (u i) (Ω i)) ∧
      ∀ i j, ∀ x ∈ Ω i ∩ Ω j, z i j x = u j x - u i x := by
  classical
  obtain ⟨φ, hφ_smooth, hφ_supp, hφ_sum, hφ_zero⟩ :=
    exists_partition_of_unity c hRR Ωplus hΩplus_open hcover_plus
  -- Extended cocycle, zero off the domain of definition.
  let Z : ∀ i j, ℂ → ℂ := fun i j x =>
    if x ∈ Ωplus i ∩ Ωplus j then z i j x else 0
  have hZ_eq : ∀ i j, ∀ x ∈ Ωplus i ∩ Ωplus j, Z i j x = z i j x := by
    intro i j x hx
    simp only [Z, if_pos hx]
  have hZ_holo : ∀ i j, DifferentiableOn ℂ (Z i j) (Ωplus i ∩ Ωplus j) := by
    intro i j
    refine (hz_holo i j).congr ?_
    intro x hx
    exact hZ_eq i j x hx
  have hΩ_subset_plus : ∀ i, Ω i ⊆ Ωplus i := by
    intro i x hx
    rw [hΩ_eq i] at hx
    exact hx.1
  have hΩ_subset_ball : ∀ i, Ω i ⊆ Metric.ball c R := by
    intro i x hx
    rw [hΩ_eq i] at hx
    exact hx.2
  -- The smooth primitives `h i`.
  let h : ∀ i, ℂ → ℂ := fun i x => ∑ k, φ k x * Z i k x
  let term : ∀ i k, ℂ → ℂ := fun i k x => φ k x * Z i k x
  have hterm_smooth : ∀ i k, ContDiffOn ℝ (⊤ : ℕ∞) (term i k) (Ω i) := by
    intro i k
    intro x hx
    by_cases hxk : x ∈ Ωplus k
    · have hxplus : x ∈ Ωplus i := hΩ_subset_plus i hx
      have hxopen : x ∈ Ωplus i ∩ Ωplus k := ⟨hxplus, hxk⟩
      have hopen : IsOpen (Ω i ∩ Ωplus k) := (hΩ_open i).inter (hΩplus_open k)
      have hxW : x ∈ Ω i ∩ Ωplus k := ⟨hx, hxk⟩
      have hWsub : Ω i ∩ Ωplus k ⊆ Ωplus i ∩ Ωplus k := by
        intro y hy; exact ⟨hΩ_subset_plus i hy.1, hy.2⟩
      have hZsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Z i k) (Ω i ∩ Ωplus k) := by
        have hholo : DifferentiableOn ℂ (Z i k) (Ω i ∩ Ωplus k) :=
          (hZ_holo i k).mono hWsub
        exact holo_contDiffOnR hopen hholo
      have hφterm : ContDiffOn ℝ (⊤ : ℕ∞) (φ k) (Ω i ∩ Ωplus k) :=
        (hφ_smooth k).contDiffOn
      have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (term i k) (Ω i ∩ Ωplus k) :=
        hφterm.mul hZsmooth
      exact (hprod.contDiffAt (hopen.mem_nhds hxW)).contDiffWithinAt
    · -- outside `Ωplus k`, `φ k` vanishes near `x`
      have hxU : x ∈ (tsupport (φ k))ᶜ := by
        intro hmem
        exact hxk (hφ_supp k hmem)
      have hUopen : IsOpen (tsupport (φ k))ᶜ := (isOpen_compl_iff.mpr (isClosed_tsupport _))
      have hWopen : IsOpen (Ω i ∩ (tsupport (φ k))ᶜ) := (hΩ_open i).inter hUopen
      have hxW : x ∈ Ω i ∩ (tsupport (φ k))ᶜ := ⟨hx, hxU⟩
      have hzero : ∀ y ∈ Ω i ∩ (tsupport (φ k))ᶜ, term i k y = 0 := by
        intro y hy
        have hφ0 : φ k y = 0 := by
          by_contra hne
          exact hy.2 (subset_tsupport _ hne)
        simp only [term, hφ0, zero_mul]
      have hconst : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℂ => (0 : ℂ))
          (Ω i ∩ (tsupport (φ k))ᶜ) := contDiffOn_const
      have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (term i k)
          (Ω i ∩ (tsupport (φ k))ᶜ) :=
        hconst.congr (fun y hy => hzero y hy)
      exact (hprod.contDiffAt (hWopen.mem_nhds hxW)).contDiffWithinAt
  have h_smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (h i) (Ω i) := by
    intro i
    have hsum := ContDiffOn.sum (s := (Finset.univ : Finset ι))
      (f := fun k x => term i k x) (t := Ω i) (fun k _ => hterm_smooth i k)
    simpa [h, term] using hsum
  -- `dbar` of `h i` on `Ω i` evaluates to the local formula.
  have hterm_dbar : ∀ i k, ∀ x ∈ Ω i,
      DifferentiableAt ℝ (term i k) x ∧
      dbar (term i k) x = Z i k x * dbar (φ k) x := by
    intro i k x hx
    have hxplus : x ∈ Ωplus i := hΩ_subset_plus i hx
    by_cases hxk : x ∈ Ωplus k
    · have hxopen : x ∈ Ωplus i ∩ Ωplus k := ⟨hxplus, hxk⟩
      have hopen : IsOpen (Ωplus i ∩ Ωplus k) :=
        (hΩplus_open i).inter (hΩplus_open k)
      have hφdiff : DifferentiableAt ℝ (φ k) x :=
        (hφ_smooth k).differentiable (by norm_num) x
      have hZdiff : DifferentiableAt ℝ (Z i k) x := by
        have hZsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Z i k) (Ωplus i ∩ Ωplus k) :=
          holo_contDiffOnR hopen (hZ_holo i k)
        exact (hZsmooth.contDiffAt (hopen.mem_nhds hxopen)).differentiableAt
          (by norm_num)
      have hterm_diff : DifferentiableAt ℝ (term i k) x := hφdiff.mul hZdiff
      refine ⟨hterm_diff, ?_⟩
      unfold term
      rw [dbar_mul hφdiff hZdiff]
      have hZdbar : dbar (Z i k) x = 0 :=
        PlanarDbarDisk.dbar_eq_zero_of_differentiableAt
          ((hZ_holo i k x hxopen).differentiableAt (hopen.mem_nhds hxopen))
      rw [hZdbar, mul_zero, zero_add]
    · have hxU : x ∈ (tsupport (φ k))ᶜ := by
        intro hmem; exact hxk (hφ_supp k hmem)
      have hUopen : IsOpen (tsupport (φ k))ᶜ := (isOpen_compl_iff.mpr (isClosed_tsupport _))
      have hWopen : IsOpen (Ω i ∩ (tsupport (φ k))ᶜ) := (hΩ_open i).inter hUopen
      have hxW : x ∈ Ω i ∩ (tsupport (φ k))ᶜ := ⟨hx, hxU⟩
      have hzero : ∀ y ∈ Ω i ∩ (tsupport (φ k))ᶜ, term i k y = 0 := by
        intro y hy
        have hφ0 : φ k y = 0 := by
          by_contra hne
          exact hy.2 (subset_tsupport _ hne)
        simp only [term, hφ0, zero_mul]
      have hterm_diff : DifferentiableAt ℝ (term i k) x := by
        have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (term i k) (Ω i ∩ (tsupport (φ k))ᶜ) :=
          contDiffOn_const.congr (fun y hy => hzero y hy)
        exact (hcd.contDiffAt (hWopen.mem_nhds hxW)).differentiableAt (by norm_num)
      have hev : term i k =ᶠ[𝓝 x] (fun _ : ℂ => (0 : ℂ)) := by
        filter_upwards [hWopen.mem_nhds hxW] with y hy
        exact hzero y hy
      have hdbar0 : dbar (term i k) x = 0 := by
        rw [show dbar (term i k) x = dbar (fun _ : ℂ => (0 : ℂ)) x from by
          unfold dbar
          rw [hev.fderiv_eq]]
        simp [dbar]
      have hφ0 : φ k x = 0 := by
        by_contra hne; exact hxU (subset_tsupport _ hne)
      have hZ0 : Z i k x = 0 := by
        simp only [Z]
        have hnot : x ∉ Ωplus i ∩ Ωplus k := fun h => hxk h.2
        rw [if_neg hnot]
      refine ⟨hterm_diff, ?_⟩
      rw [hdbar0, hZ0, zero_mul]
  have h_local : ∀ i, ∀ x ∈ Ω i,
      dbar (h i) x = ∑ k, Z i k x * dbar (φ k) x := by
    intro i x hx
    have htd := fun k (hk : k ∈ (Finset.univ : Finset ι)) => (hterm_dbar i k x hx).1
    have hdiff_sum := dbar_finset_sum (Finset.univ) (fun k y => term i k y)
      (z := x) htd
    have hh_eq : h i = fun y => ∑ k ∈ (Finset.univ : Finset ι), term i k y := by
      funext y; simp [h, term]
    rw [hh_eq, hdiff_sum]
    exact Finset.sum_congr rfl (fun k hk => (hterm_dbar i k x hx).2)
  -- derivative of the partition-of-unity sum is zero on the ball
  have h_dbar_sum_phi : ∀ x ∈ Metric.ball c R,
      (∑ k, dbar (φ k) x) = 0 := by
    intro x hxball
    have hsum_fun : (fun y => ∑ k, φ k y) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
      exact hφ_sum y (Metric.ball_subset_closedBall hy)
    have hdiff : ∀ k ∈ (Finset.univ : Finset ι),
        DifferentiableAt ℝ (φ k) x := fun k _ =>
      (hφ_smooth k).differentiable (by norm_num) x
    have h1 := dbar_finset_sum (Finset.univ) (fun k y => φ k y) (z := x) hdiff
    have h2 : dbar (fun y => ∑ k ∈ (Finset.univ : Finset ι), φ k y) x =
        dbar (fun _ : ℂ => (1 : ℂ)) x := by
      unfold dbar
      rw [hsum_fun.fderiv_eq]
    have hsum0 : (∑ k, dbar (φ k) x) = 0 := by
      have h := h1.symm.trans h2
      simpa [dbar] using h
    exact hsum0
  -- Independence of the local formula across overlaps.
  have h_local_eq : ∀ i j, ∀ x ∈ Ω i ∩ Ω j,
      (∑ k, Z j k x * dbar (φ k) x) = (∑ k, Z i k x * dbar (φ k) x) := by
    intro i j x hx
    have hxi : x ∈ Ω i := hx.1
    have hxj : x ∈ Ω j := hx.2
    have hxball : x ∈ Metric.ball c R := hΩ_subset_ball i hxi
    have hxplusi : x ∈ Ωplus i := hΩ_subset_plus i hxi
    have hxplusj : x ∈ Ωplus j := hΩ_subset_plus j hxj
    have hper : ∀ k, Z j k x * dbar (φ k) x - Z i k x * dbar (φ k) x =
        - z i j x * dbar (φ k) x := by
      intro k
      by_cases hxk : x ∈ Ωplus k
      · have hZjk : Z j k x = z j k x := hZ_eq j k x ⟨hxplusj, hxk⟩
        have hZik : Z i k x = z i k x := hZ_eq i k x ⟨hxplusi, hxk⟩
        have hcocy := hz_cocycle i j k x ⟨⟨hxplusi, hxplusj⟩, hxk⟩
        rw [hZjk, hZik]
        have hrel : z j k x - z i k x = - z i j x :=
          eq_neg_of_add_eq_zero_left hcocy
        rw [← sub_mul, hrel]
      · have hnotj : x ∉ Ωplus j ∩ Ωplus k := fun h => hxk h.2
        have hnoti : x ∉ Ωplus i ∩ Ωplus k := fun h => hxk h.2
        have hZjk : Z j k x = 0 := by simp only [Z]; rw [if_neg hnotj]
        have hZik : Z i k x = 0 := by simp only [Z]; rw [if_neg hnoti]
        have hxU : x ∈ (tsupport (φ k))ᶜ := by
          intro hmem; exact hxk (hφ_supp k hmem)
        have hφ0near : φ k =ᶠ[𝓝 x] (fun _ : ℂ => (0 : ℂ)) := by
          filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hxU] with y hy
          by_contra hne
          exact hy (subset_tsupport _ hne)
        have hdφ0 : dbar (φ k) x = 0 := by
          unfold dbar
          rw [hφ0near.fderiv_eq]
          simp [dbar]
        rw [hZjk, hZik, hdφ0]
        simp
    have hsum_per : (∑ k, Z j k x * dbar (φ k) x) -
        (∑ k, Z i k x * dbar (φ k) x) = - z i j x * (∑ k, dbar (φ k) x) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k hk => hper k)
    rw [h_dbar_sum_phi x hxball] at hsum_per
    have hzero : (∑ k, Z j k x * dbar (φ k) x) -
        (∑ k, Z i k x * dbar (φ k) x) = 0 := by simpa using hsum_per
    exact sub_eq_zero.mp hzero
  -- The glued `∂̄`-datum on `ball c R`.
  let fLocal : ∀ i, ℂ → ℂ := fun i x => ∑ k, Z i k x * dbar (φ k) x
  have hfLocal_smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fLocal i) (Ω i) := by
    intro i
    intro x hx
    -- each term `Z i k * dbar (φ k)` is smooth near `x` on `Ω i`
    have hterm_smooth_here : ∀ k, ContDiffWithinAt ℝ (⊤ : ℕ∞)
        (fun y => Z i k y * dbar (φ k) y) (Ω i) x := by
      intro k
      by_cases hxk : x ∈ Ωplus k
      · have hxplus : x ∈ Ωplus i := hΩ_subset_plus i hx
        have hopen : IsOpen (Ω i ∩ Ωplus k) := (hΩ_open i).inter (hΩplus_open k)
        have hxW : x ∈ Ω i ∩ Ωplus k := ⟨hx, hxk⟩
        have hWsub : Ω i ∩ Ωplus k ⊆ Ωplus i ∩ Ωplus k :=
          fun y hy => ⟨hΩ_subset_plus i hy.1, hy.2⟩
        have hZsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Z i k) (Ω i ∩ Ωplus k) :=
          holo_contDiffOnR hopen ((hZ_holo i k).mono hWsub)
        have hdφsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (dbar (φ k)) (Ω i ∩ Ωplus k) := by
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (φ k) := hφ_smooth k
          -- `dbar (φ k)` is smooth globally since `φ k` is smooth
          have hdbar_smooth : ContDiff ℝ ∞ (dbar (φ k)) := by
            have hfderiv : ContDiff ℝ ∞ (fun z => fderiv ℝ (φ k) z) := by
              have h := hcd.fderiv_right (m := ∞) (by simp)
              simpa using h
            have h1 : ContDiff ℝ ∞
                (fun z => (fderiv ℝ (φ k) z) (1 : ℂ)) :=
              hfderiv.clm_apply contDiff_const
            have hI : ContDiff ℝ ∞
                (fun z => (fderiv ℝ (φ k) z) Complex.I) :=
              hfderiv.clm_apply contDiff_const
            have hsum : ContDiff ℝ ∞
                (fun z => (fderiv ℝ (φ k) z) 1 +
                  Complex.I * (fderiv ℝ (φ k) z) Complex.I) :=
              h1.add (contDiff_const.mul hI)
            have hdbar_eq : dbar (φ k) = fun z =>
                (2 : ℂ)⁻¹ * ((fderiv ℝ (φ k) z) 1 +
                  Complex.I * (fderiv ℝ (φ k) z) Complex.I) := rfl
            rw [hdbar_eq]
            exact contDiff_const.mul hsum
          exact hdbar_smooth.contDiffOn
        have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z i k y * dbar (φ k) y)
            (Ω i ∩ Ωplus k) := hZsmooth.mul hdφsmooth
        exact (hprod.contDiffAt (hopen.mem_nhds hxW)).contDiffWithinAt
      · have hxU : x ∈ (tsupport (φ k))ᶜ := by
          intro hmem; exact hxk (hφ_supp k hmem)
        have hUopen : IsOpen (tsupport (φ k))ᶜ := (isOpen_compl_iff.mpr (isClosed_tsupport _))
        have hWopen : IsOpen (Ω i ∩ (tsupport (φ k))ᶜ) := (hΩ_open i).inter hUopen
        have hxW : x ∈ Ω i ∩ (tsupport (φ k))ᶜ := ⟨hx, hxU⟩
        have hzero : ∀ y ∈ Ω i ∩ (tsupport (φ k))ᶜ,
            Z i k y * dbar (φ k) y = 0 := by
          intro y hy
          have hφ0 : φ k y = 0 := by
            by_contra hne; exact hy.2 (subset_tsupport _ hne)
          have hφ0near : φ k =ᶠ[𝓝 y] (fun _ : ℂ => (0 : ℂ)) := by
            filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hy.2] with z hz
            by_contra hne; exact hz (subset_tsupport _ hne)
          have hdφ0 : dbar (φ k) y = 0 := by
            unfold dbar
            rw [hφ0near.fderiv_eq]
            simp [dbar]
          rw [hdφ0, mul_zero]
        have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => Z i k y * dbar (φ k) y) (Ω i ∩ (tsupport (φ k))ᶜ) :=
          contDiffOn_const.congr (fun y hy => hzero y hy)
        exact (hprod.contDiffAt (hWopen.mem_nhds hxW)).contDiffWithinAt
    have hsum : ContDiffWithinAt ℝ (⊤ : ℕ∞) (fLocal i) (Ω i) x := by
      have h := ContDiffWithinAt.sum (s := (Finset.univ : Finset ι))
        (f := fun k y => Z i k y * dbar (φ k) y) (t := Ω i)
        (h := fun k _ => hterm_smooth_here k)
      simpa [fLocal] using h
    exact hsum
  -- define global datum `f` by choosing a cover member at each point of the ball
  have hcover_ball : Metric.ball c R ⊆ ⋃ i, Ω i := by
    intro x hx
    have hxplus : x ∈ Metric.ball c Rplus := by
      rw [Metric.mem_ball] at hx ⊢
      linarith
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover_plus hxplus)
    exact Set.mem_iUnion.mpr ⟨i, by rw [hΩ_eq i]; exact ⟨hi, hx⟩⟩
  let f : ℂ → ℂ := fun x =>
    if hx : x ∈ Metric.ball c R then
      fLocal (Classical.choose (Set.mem_iUnion.mp (hcover_ball hx))) x
    else 0
  have hf_eq_local : ∀ i, ∀ x ∈ Ω i, f x = fLocal i x := by
    intro i x hx
    have hxball : x ∈ Metric.ball c R := hΩ_subset_ball i hx
    have hxi : x ∈ Ω i := hx
    simp only [f, dif_pos hxball]
    set j := Classical.choose (Set.mem_iUnion.mp (hcover_ball hxball))
    have hxj : x ∈ Ω j := Classical.choose_spec (Set.mem_iUnion.mp (hcover_ball hxball))
    exact h_local_eq i j x ⟨hxi, hxj⟩
  have hf_smooth_ball : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball c R) := by
    refine contDiffOn_of_locally_contDiffOn ?_
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover_ball hx)
    refine ⟨Ω i, hΩ_open i, hi, ?_⟩
    have hsub : Metric.ball c R ∩ Ω i = Ω i := by
      ext y; constructor
      · intro hy; exact hy.2
      · intro hy; exact ⟨hΩ_subset_ball i hy, hy⟩
    rw [hsub]
    exact (hfLocal_smooth i).congr (fun y hy => hf_eq_local i y hy)
  -- solve `∂̄ u = f`
  obtain ⟨u, hu_smooth, hu_dbar⟩ :=
    PlanarDbarOpenDisk.dbar_solvable_open_disk c hR hf_smooth_ball
  -- final holomorphic cochains `u i = u - h i`
  refine ⟨fun i => fun x => u x - h i x, ?_, ?_⟩
  · intro i x hx
    have hxball : x ∈ Metric.ball c R := hΩ_subset_ball i hx
    have hh_smooth_at : ContDiffAt ℝ (⊤ : ℕ∞) (h i) x :=
      (h_smooth i).contDiffAt ((hΩ_open i).mem_nhds hx)
    have hu_smooth_at : ContDiffAt ℝ (⊤ : ℕ∞) u x :=
      hu_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hxball)
    have hη_smooth_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => u y - h i y) x :=
      hu_smooth_at.sub hh_smooth_at
    have hdiff_real : DifferentiableAt ℝ (fun y => u y - h i y) x :=
      hη_smooth_at.differentiableAt (by norm_num)
    have hdbar_zero : dbar (fun y => u y - h i y) x = 0 := by
      have hh_diff : DifferentiableAt ℝ (h i) x :=
        hh_smooth_at.differentiableAt (by norm_num)
      have hu_diff : DifferentiableAt ℝ u x :=
        hu_smooth_at.differentiableAt (by norm_num)
      have hsubd : dbar (fun y => u y - h i y) x =
          dbar u x - dbar (h i) x := by
        have := PlanarDbarOpenDisk.dbar_sub hu_diff hh_diff
        -- `dbar_sub` is for `f - h`, exactly our expression
        exact this
      rw [hsubd, hu_dbar x hxball]
      have hlocal := h_local i x hx
      rw [hlocal]
      -- `f x = fLocal i x`
      have hfl := hf_eq_local i x hx
      simp only [fLocal] at hfl
      rw [hfl]
      simp
    exact (differentiableAt_of_dbar_eq_zero_local hdiff_real hdbar_zero).differentiableWithinAt
  · intro i j x hx
    have hxi : x ∈ Ω i := hx.1
    have hxj : x ∈ Ω j := hx.2
    have hxball : x ∈ Metric.ball c R := hΩ_subset_ball i hxi
    have hxplusi : x ∈ Ωplus i := hΩ_subset_plus i hxi
    have hxplusj : x ∈ Ωplus j := hΩ_subset_plus j hxj
    -- compute `h j x - h i x = - z i j x`
    have hh_diff : h j x - h i x = - z i j x := by
      have hper : ∀ k, φ k x * Z j k x - φ k x * Z i k x =
          - z i j x * φ k x := by
        intro k
        by_cases hxk : x ∈ Ωplus k
        · have hZjk : Z j k x = z j k x := hZ_eq j k x ⟨hxplusj, hxk⟩
          have hZik : Z i k x = z i k x := hZ_eq i k x ⟨hxplusi, hxk⟩
          have hcocy := hz_cocycle i j k x ⟨⟨hxplusi, hxplusj⟩, hxk⟩
          rw [hZjk, hZik]
          have hrel : z j k x - z i k x = - z i j x :=
            eq_neg_of_add_eq_zero_left hcocy
          calc φ k x * z j k x - φ k x * z i k x
              = φ k x * (z j k x - z i k x) := by ring
            _ = φ k x * (- z i j x) := by rw [hrel]
            _ = - z i j x * φ k x := by ring
        · have hnotj : x ∉ Ωplus j ∩ Ωplus k := fun h => hxk h.2
          have hnoti : x ∉ Ωplus i ∩ Ωplus k := fun h => hxk h.2
          have hZjk : Z j k x = 0 := by simp only [Z]; rw [if_neg hnotj]
          have hZik : Z i k x = 0 := by simp only [Z]; rw [if_neg hnoti]
          rw [hZjk, hZik, hφ_zero k x hxk]
          simp
      calc h j x - h i x
          = (∑ k, φ k x * Z j k x) - (∑ k, φ k x * Z i k x) := by
              simp only [h]
          _ = ∑ k, (φ k x * Z j k x - φ k x * Z i k x) := by
              rw [Finset.sum_sub_distrib]
          _ = ∑ k, - z i j x * φ k x :=
              Finset.sum_congr rfl (fun k hk => hper k)
          _ = - z i j x * (∑ k, φ k x) := by
              rw [Finset.mul_sum]
          _ = - z i j x * 1 := by
              rw [hφ_sum x (Metric.ball_subset_closedBall hxball)]
          _ = - z i j x := by ring
    calc z i j x = - (h j x - h i x) := by rw [hh_diff]; ring
      _ = (u x - h j x) - (u x - h i x) := by ring

end RiemannSurface.PlanarCousin

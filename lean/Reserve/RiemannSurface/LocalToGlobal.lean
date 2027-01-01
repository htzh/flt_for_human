/-
# Local-to-global cohomological splitting layer

This module implements the cohomological layer for Part 2 of the non-compact
uniformization plan.  The splitting interface lives in `LocallyConstantCech.lean`;
here we prove the cover-refinement lemma L1, the abstract and holomorphic
root-gluing theorems L2, and two-set gluing along a connected overlap (Building
Block A).  The full exhaustion splitting theorem L3 (Building Block B) is still to
be proved; see `UniformizationPart2.md` §1.6 and §2.0.
-/
module

public import Reserve.RiemannSurface.LocallyConstantCech
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Reserve.RiemannSurface.GreenFunction
public import Reserve.RiemannSurface.KoebeGrowth

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold
open Set

noncomputable section

namespace RiemannSurface

universe u

/-- If a cover `W` refines a cover `V` and every locally constant cocycle on `W` splits,
then every locally constant cocycle on `V` splits. -/
theorem exists_splitting_of_refines
    {Ω : Type*} [TopologicalSpace Ω]
    {ι κ : Type*} {V : ι → Set Ω} {W : κ → Set Ω}
    (hWopen : ∀ k, IsOpen (W k))
    (hWcover : (⋃ k, W k) = Set.univ)
    (r : κ → ι) (hr : ∀ k, W k ⊆ V (r k))
    (hWsplit : ∀ (G : Type u) [Group G] (c : LocallyConstantCocycle W G),
      ∃ a : ∀ k, ↥(W k) → G, (∀ k, IsLocallyConstant (a k)) ∧
        ∀ k l x (hk : x ∈ W k) (hl : x ∈ W l),
          c.c k l x = (a k ⟨x, hk⟩)⁻¹ * a l ⟨x, hl⟩)
    {G : Type u} [Group G] (ω : LocallyConstantCocycle V G) :
    ∃ a : ∀ i, ↥(V i) → G,
      (∀ i, IsLocallyConstant (a i)) ∧
      ∀ i j x (hi : x ∈ V i) (hj : x ∈ V j),
        ω.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ := by
  classical
  -- Pull `ω` back to the refinement `W`.
  let ω' : LocallyConstantCocycle W G :=
  { c := fun k l x => ω.c (r k) (r l) x
    isLocallyConstant := by
      intro k l
      let f : ↥(W k ∩ W l) → ↥(V (r k) ∩ V (r l)) :=
        fun x => ⟨x.1, ⟨hr k x.2.1, hr l x.2.2⟩⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val
      exact (ω.isLocallyConstant (r k) (r l)).comp_continuous hf
    cocycle := by
      intro k l m x hk hl hm
      exact ω.cocycle (r k) (r l) (r m) x (hr k hk) (hr l hl) (hr m hm) }
  obtain ⟨a, ha_lc, ha_split⟩ := hWsplit G ω'
  -- Choose a `W`-member of every point.
  have hmemW : ∀ x : Ω, ∃ k, x ∈ W k := fun x => by
    have hx : x ∈ (⋃ k, W k) := by rw [hWcover]; trivial
    simpa using hx
  let idx : Ω → κ := fun x => Classical.choose (hmemW x)
  have hidx : ∀ x, x ∈ W (idx x) := fun x => Classical.choose_spec (hmemW x)
  -- The descended splitting on `V`.
  let aV : ∀ i, ↥(V i) → G := fun i y =>
    a (idx y.1) ⟨y.1, hidx y.1⟩ * ω.c (r (idx y.1)) i y.1
  -- The candidate formula using one fixed `W`-index is independent of the choice.
  have hformula : ∀ (i : ι) (k : κ) (y : Ω) (hyV : y ∈ V i) (hyW : y ∈ W k),
      aV i ⟨y, hyV⟩ = a k ⟨y, hyW⟩ * ω.c (r k) i y := by
    intro i k y hyV hyW
    let kz := idx y
    have hykz : y ∈ W kz := hidx y
    have hmemVk : y ∈ V (r k) := hr k hyW
    have hmemVkz : y ∈ V (r kz) := hr kz hykz
    have hsplit := ha_split kz k y hykz hyW
    have hrel : a kz ⟨y, hykz⟩ * ω.c (r kz) (r k) y = a k ⟨y, hyW⟩ := by
      have h := congrArg (fun g : G => a kz ⟨y, hykz⟩ * g) hsplit
      calc a kz ⟨y, hykz⟩ * ω.c (r kz) (r k) y
          = a kz ⟨y, hykz⟩ * ((a kz ⟨y, hykz⟩)⁻¹ * a k ⟨y, hyW⟩) := by rw [hsplit]
        _ = a k ⟨y, hyW⟩ := by rw [mul_inv_cancel_left]
    change a kz ⟨y, hykz⟩ * ω.c (r kz) i y = _
    calc a kz ⟨y, hykz⟩ * ω.c (r kz) i y
        = a kz ⟨y, hykz⟩ * (ω.c (r kz) (r k) y * ω.c (r k) i y) := by
          rw [ω.cocycle (r kz) (r k) i y hmemVkz hmemVk hyV]
      _ = (a kz ⟨y, hykz⟩ * ω.c (r kz) (r k) y) * ω.c (r k) i y := by rw [mul_assoc]
      _ = a k ⟨y, hyW⟩ * ω.c (r k) i y := by rw [hrel]
  -- Local constancy of `aV i`.
  have haV_lc : ∀ i, IsLocallyConstant (aV i) := by
    intro i
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    let k0 := idx y.1
    have hyW : y.1 ∈ W k0 := hidx y.1
    let S : Set ↥(V i) := {z | z.1 ∈ W k0}
    have hSopen : IsOpen S := by
      exact (hWopen k0).preimage continuous_subtype_val
    have hyS : y ∈ S := hyW
    -- On `S`, `aV i` agrees with a locally constant formula from `k0`.
    let F : ↥(W k0 ∩ V i) → G := fun z =>
      a k0 ⟨z.1, z.2.1⟩ * ω.c (r k0) i z.1
    have hF_lc : IsLocallyConstant F := by
      have h1 : IsLocallyConstant (fun z : ↥(W k0 ∩ V i) => a k0 ⟨z.1, z.2.1⟩) := by
        exact (ha_lc k0).comp_continuous (by
          apply Continuous.subtype_mk
          exact continuous_subtype_val)
      have h2 : IsLocallyConstant (fun z : ↥(W k0 ∩ V i) => ω.c (r k0) i z.1) := by
        let f : ↥(W k0 ∩ V i) → ↥(V (r k0) ∩ V i) :=
          fun z => ⟨z.1, ⟨hr k0 z.2.1, z.2.2⟩⟩
        have hf : Continuous f := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val
        exact (ω.isLocallyConstant (r k0) i).comp_continuous hf
      exact h1.comp₂ h2 fun a b => a * b
    let fS : ↥S → ↥(W k0 ∩ V i) := fun z => ⟨z.1.1, ⟨z.2, z.1.2⟩⟩
    have hfS : Continuous fS := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    have hF_lcS : IsLocallyConstant (F ∘ fS) := hF_lc.comp_continuous hfS
    let yS : ↥S := ⟨y, hyS⟩
    rw [IsLocallyConstant.iff_exists_open] at hF_lcS
    obtain ⟨U_S, hU_S_open, hyU_S, hU_S_const⟩ := hF_lcS yS
    -- Pull the neighborhood back from `S` to `↥(V i)` via the open inclusion `S ↪ V i`.
    let U : Set ↥(V i) := Subtype.val '' U_S
    have hUopen : IsOpen U := hSopen.isOpenMap_subtype_val U_S hU_S_open
    have hyU : y ∈ U := ⟨yS, hyU_S, rfl⟩
    refine ⟨U, hUopen, hyU, ?_⟩
    intro z hz
    rcases hz with ⟨u, huU, rfl⟩
    have hzform := hformula i k0 u.1.1 u.1.2 u.2
    have hyform := hformula i k0 y.1 y.2 hyS
    calc
      aV i u.1 = F (fS u) := by simpa [F, fS] using hzform
      _ = F (fS yS) := hU_S_const u huU
      _ = aV i y := by simpa [F, fS, yS] using hyform.symm
  -- Verify the descended splitting.
  refine ⟨aV, haV_lc, ?_⟩
  intro i j x hi hj
  let k := idx x
  have hkW : x ∈ W k := hidx x
  have hkVi : x ∈ V (r k) := hr k hkW
  have h1 := hformula i k x hi hkW
  have h2 := hformula j k x hj hkW
  have hci : ω.c i j x = (ω.c (r k) i x)⁻¹ * ω.c (r k) j x := by
    have hcyc2 := ω.cocycle (r k) i j x hkVi hi hj
    calc ω.c i j x = (ω.c (r k) i x)⁻¹ * (ω.c (r k) i x * ω.c i j x) := by
          rw [inv_mul_cancel_left]
      _ = (ω.c (r k) i x)⁻¹ * ω.c (r k) j x := by rw [hcyc2]
  have hcancel : (a k ⟨x, hkW⟩ * ω.c (r k) i x)⁻¹ * (a k ⟨x, hkW⟩ * ω.c (r k) j x)
      = (ω.c (r k) i x)⁻¹ * ω.c (r k) j x := by
    rw [mul_inv_rev]
    calc (ω.c (r k) i x)⁻¹ * (a k ⟨x, hkW⟩)⁻¹ * (a k ⟨x, hkW⟩ * ω.c (r k) j x)
        = (ω.c (r k) i x)⁻¹ * ((a k ⟨x, hkW⟩)⁻¹ * (a k ⟨x, hkW⟩ * ω.c (r k) j x)) := by
          rw [mul_assoc]
      _ = (ω.c (r k) i x)⁻¹ * ω.c (r k) j x := by rw [inv_mul_cancel_left]
  rw [h1, h2, hci]
  exact hcancel.symm

universe uΩ uι uG uY

/-- Abstract test of the root-gluing step: local continuous `n`-th roots on an open cover
glue to a global root when the overlap ratios form a splitting `μ_n`-cocycle. -/
theorem exists_global_root_of_splitting
    {Ω : Type uΩ} [TopologicalSpace Ω] {ι : Type uι} {U : ι → Set Ω}
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (hsplit : HasLocallyConstantSplitting.{uΩ, uι, 0} Ω)
    {n : ℕ} (hn : 0 < n)
    {g : Ω → ℂ} (hg : ∀ x, g x ≠ 0)
    {h : ∀ i, ↥(U i) → ℂ}
    (hh_cont : ∀ i, Continuous (h i))
    (hh_pow : ∀ i (x : Ω) (hx : x ∈ U i), (h i ⟨x, hx⟩) ^ n = g x) :
    ∃ H : Ω → ℂ, (∀ x, H x ^ n = g x) ∧
      ∃ a : ∀ i, ↥(U i) → rootsOfUnity n ℂ,
        (∀ i, IsLocallyConstant (a i)) ∧
        ∀ i (x : Ω) (hx : x ∈ U i),
          H x = h i ⟨x, hx⟩ *
            ((((a i ⟨x, hx⟩ : rootsOfUnity n ℂ) : ℂˣ) : ℂ)⁻¹) := by
  classical
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  -- Local roots are non-zero
  have hh_ne : ∀ i (x : Ω) (hx : x ∈ U i), h i ⟨x, hx⟩ ≠ 0 := by
    intro i x hx hzero
    apply hg x
    rw [← hh_pow i x hx, hzero]
    exact zero_pow (Nat.ne_of_gt hn)
  -- The overlap ratios, as units and as `n`-th roots of unity.
  let ratioRoot : ∀ i j, ↥(U i ∩ U j) → rootsOfUnity n ℂ := fun i j y =>
    ⟨Units.mk0 (h j ⟨y.1, y.2.2⟩ / h i ⟨y.1, y.2.1⟩)
        (div_ne_zero (hh_ne j y.1 y.2.2) (hh_ne i y.1 y.2.1)), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      change ((h j ⟨y.1, y.2.2⟩ / h i ⟨y.1, y.2.1⟩ : ℂ) ^ n) = 1
      rw [div_pow, hh_pow j y.1 y.2.2, hh_pow i y.1 y.2.1]
      exact div_self (hg y.1)⟩
  -- Continuity of the ratio into the finite discrete group of roots of unity.
  have ratioRoot_cont : ∀ i j, Continuous (ratioRoot i j) := by
    intro i j
    have hcont_i : Continuous (fun y : ↥(U i ∩ U j) => h i ⟨y.1, y.2.1⟩) := by
      exact (hh_cont i).comp (by
        apply Continuous.subtype_mk
        exact continuous_subtype_val)
    have hcont_j : Continuous (fun y : ↥(U i ∩ U j) => h j ⟨y.1, y.2.2⟩) := by
      exact (hh_cont j).comp (by
        apply Continuous.subtype_mk
        exact continuous_subtype_val)
    have hℂ : Continuous (fun y : ↥(U i ∩ U j) =>
        h j ⟨y.1, y.2.2⟩ / h i ⟨y.1, y.2.1⟩) :=
      hcont_j.div hcont_i (fun y => hh_ne i y.1 y.2.1)
    have hℂinv : Continuous (fun y : ↥(U i ∩ U j) =>
        h i ⟨y.1, y.2.1⟩ / h j ⟨y.1, y.2.2⟩) :=
      hcont_i.div hcont_j (fun y => hh_ne j y.1 y.2.2)
    have hunit : Continuous (fun y : ↥(U i ∩ U j) =>
        Units.mk0 (h j ⟨y.1, y.2.2⟩ / h i ⟨y.1, y.2.1⟩)
          (div_ne_zero (hh_ne j y.1 y.2.2) (hh_ne i y.1 y.2.1))) := by
      rw [Units.continuous_iff]
      constructor
      · simpa [Function.comp_def, Units.val_mk0] using hℂ
      · -- the inverse's underlying value is the reciprocal ratio
        simpa [Function.comp_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_div] using hℂinv
    apply Continuous.subtype_mk
    exact hunit
  -- The overlap ratios form a locally constant Čech cocycle.
  let cfun : ι → ι → Ω → rootsOfUnity n ℂ := fun i j x =>
    if hx : x ∈ U i ∩ U j then ratioRoot i j ⟨x, hx⟩ else 1
  have cfun_apply : ∀ (i j : ι) (x : Ω) (hx : x ∈ U i ∩ U j),
      cfun i j x = ratioRoot i j ⟨x, hx⟩ := by
    intro i j x hx
    simp only [cfun]
    exact dite_eq_left hx
  let c : LocallyConstantCocycle U (rootsOfUnity n ℂ) :=
  { c := cfun
    isLocallyConstant := by
      intro i j
      haveI : DiscreteTopology (rootsOfUnity n ℂ) := Finite.instDiscreteTopology
      rw [IsLocallyConstant.iff_continuous]
      have hfun : (fun y : ↥(U i ∩ U j) => cfun i j y.1) = ratioRoot i j := by
        funext y
        exact cfun_apply i j y.1 y.2
      rw [hfun]
      exact ratioRoot_cont i j
    cocycle := by
      intro i j k x hi hj hk
      have hcij : (((cfun i j x : rootsOfUnity n ℂ) : ℂˣ) : ℂ) =
          h j ⟨x, hj⟩ / h i ⟨x, hi⟩ := by
        rw [cfun_apply i j x ⟨hi, hj⟩]
        rfl
      have hcjk : (((cfun j k x : rootsOfUnity n ℂ) : ℂˣ) : ℂ) =
          h k ⟨x, hk⟩ / h j ⟨x, hj⟩ := by
        rw [cfun_apply j k x ⟨hj, hk⟩]
        rfl
      have hcik : (((cfun i k x : rootsOfUnity n ℂ) : ℂˣ) : ℂ) =
          h k ⟨x, hk⟩ / h i ⟨x, hi⟩ := by
        rw [cfun_apply i k x ⟨hi, hk⟩]
        rfl
      apply rootsOfUnity.coe_injective
      change (((cfun i j x : rootsOfUnity n ℂ) : ℂˣ) : ℂ) *
          (((cfun j k x : rootsOfUnity n ℂ) : ℂˣ) : ℂ) =
        (((cfun i k x : rootsOfUnity n ℂ) : ℂˣ) : ℂ)
      rw [hcij, hcjk, hcik]
      field_simp [hh_ne i x hi, hh_ne j x hj] }
  -- Split the cocycle on `Ω`.
  obtain ⟨a, ha_lc, ha_split⟩ := hsplit U hUopen hUcover ↥(rootsOfUnity n ℂ) c
  -- Choose a cover member at each point and glue the local roots.
  have hmemU : ∀ x : Ω, ∃ i, x ∈ U i := fun x => by
    have hx : x ∈ (⋃ i, U i) := by rw [hUcover]; trivial
    simpa using hx
  let idxU : Ω → ι := fun x => Classical.choose (hmemU x)
  have hidxU : ∀ x, x ∈ U (idxU x) := fun x => Classical.choose_spec (hmemU x)
  let aC : ∀ i, ↥(U i) → ℂ := fun i y =>
    (((a i y : rootsOfUnity n ℂ) : ℂˣ) : ℂ)
  let H : Ω → ℂ := fun x =>
    h (idxU x) ⟨x, hidxU x⟩ * (aC (idxU x) ⟨x, hidxU x⟩)⁻¹
  -- The glued value is independent of the chosen cover member.
  have hH_formula : ∀ (i : ι) (x : Ω) (hi : x ∈ U i),
      H x = h i ⟨x, hi⟩ * (aC i ⟨x, hi⟩)⁻¹ := by
    intro i x hi
    let k := idxU x
    have hk : x ∈ U k := hidxU x
    have hsplitki : cfun k i x =
        (a k ⟨x, hk⟩)⁻¹ * a i ⟨x, hi⟩ := by
      simpa [c] using ha_split k i x hk hi
    have hci : (((cfun k i x : rootsOfUnity n ℂ) : ℂˣ) : ℂ) =
        h i ⟨x, hi⟩ / h k ⟨x, hk⟩ := by
      rw [cfun_apply k i x ⟨hk, hi⟩]
      rfl
    have hrel : h i ⟨x, hi⟩ / h k ⟨x, hk⟩ =
        (aC k ⟨x, hk⟩)⁻¹ * aC i ⟨x, hi⟩ := by
      rw [← hci, hsplitki]
      simp [aC]
    have hk_ne : aC k ⟨x, hk⟩ ≠ 0 := Units.ne_zero (a k ⟨x, hk⟩ : ℂˣ)
    have hmul : aC k ⟨x, hk⟩ * (h i ⟨x, hi⟩ / h k ⟨x, hk⟩) = aC i ⟨x, hi⟩ := by
      calc aC k ⟨x, hk⟩ * (h i ⟨x, hi⟩ / h k ⟨x, hk⟩)
          = aC k ⟨x, hk⟩ * ((aC k ⟨x, hk⟩)⁻¹ * aC i ⟨x, hi⟩) := by
            rw [hrel]
        _ = aC i ⟨x, hi⟩ := mul_inv_cancel_left₀ hk_ne (aC i ⟨x, hi⟩)
    have hhi_ne : h i ⟨x, hi⟩ ≠ 0 := hh_ne i x hi
    have hhk_ne : h k ⟨x, hk⟩ ≠ 0 := hh_ne k x hk
    have hai_ne : aC i ⟨x, hi⟩ ≠ 0 := Units.ne_zero (a i ⟨x, hi⟩ : ℂˣ)
    -- rearrange `a_k * (h_i / h_k) = a_i`
    have hmain : h i ⟨x, hi⟩ * (aC i ⟨x, hi⟩)⁻¹ =
        h k ⟨x, hk⟩ * (aC k ⟨x, hk⟩)⁻¹ := by
      have hmul' : aC k ⟨x, hk⟩ * h i ⟨x, hi⟩ = aC i ⟨x, hi⟩ * h k ⟨x, hk⟩ := by
        have h := congrArg (fun z : ℂ => z * h k ⟨x, hk⟩) hmul
        field_simp [hhk_ne] at h
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      field_simp [hhi_ne, hhk_ne, hai_ne, hk_ne]
      linear_combination hmul'
    change h k ⟨x, hk⟩ * (aC k ⟨x, hk⟩)⁻¹ = h i ⟨x, hi⟩ * (aC i ⟨x, hi⟩)⁻¹
    exact hmain.symm
  have haC_pow : ∀ (i : ι) (x : Ω) (hi : x ∈ U i),
      (aC i ⟨x, hi⟩) ^ n = 1 := by
    intro i x hi
    have hmem : (((a i ⟨x, hi⟩ : rootsOfUnity n ℂ) : ℂˣ) ^ n) = 1 :=
      (a i ⟨x, hi⟩).2
    have hval := congrArg (fun u : ℂˣ => (u : ℂ)) hmem
    simpa [aC] using hval
  have hH_pow : ∀ x, H x ^ n = g x := by
    intro x
    let i := idxU x
    have hi : x ∈ U i := hidxU x
    rw [hH_formula i x hi, mul_pow, hh_pow i x hi, inv_pow, haC_pow i x hi,
      inv_one, mul_one]
  refine ⟨H, hH_pow, a, ha_lc, ?_⟩
  intro i x hi
  exact hH_formula i x hi

private lemma mul_inv_eq_mul_inv_of_inv_mul_eq {G : Type*} [Group G] {a b c d : G}
    (h : a⁻¹ * b = c⁻¹ * d) : a * c⁻¹ = b * d⁻¹ := by
  calc a * c⁻¹ = (a * (c⁻¹ * d)) * d⁻¹ := by group
    _ = (a * (a⁻¹ * b)) * d⁻¹ := by rw [← h]
    _ = b * d⁻¹ := by group
lemma isLocallyConstant_of_isOpen_cover
    {X Y : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    {f : X → Y}
    (hfU : IsLocallyConstant (fun x : ↥U => f x.1))
    (hfV : IsLocallyConstant (fun x : ↥V => f x.1)) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rw [Set.mem_union] at hx
  rcases hx with hxU | hxV
  · obtain ⟨W, hWopen, hxW, hWconst⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp hfU ⟨x, hxU⟩
    refine ⟨Subtype.val '' W, hU.isOpenMap_subtype_val W hWopen,
      ⟨⟨x, hxU⟩, hxW, rfl⟩, ?_⟩
    rintro y ⟨u, huW, rfl⟩
    simpa using hWconst u huW
  · obtain ⟨W, hWopen, hxW, hWconst⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp hfV ⟨x, hxV⟩
    refine ⟨Subtype.val '' W, hV.isOpenMap_subtype_val W hWopen,
      ⟨⟨x, hxV⟩, hxW, rfl⟩, ?_⟩
    rintro y ⟨u, huW, rfl⟩
    simpa using hWconst u huW

theorem hasLocallyConstantSplitting_union
    {X : Type uΩ} [TopologicalSpace X] {U V : Set X}
    (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    (hinter_conn : IsConnected (U ∩ V))
    (hU : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥U)
    (hV : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥V) :
    HasLocallyConstantSplitting.{uΩ, uι, uG} X := by
  classical
  intro ι W hWopen hWcover G hG c
  -- The restricted covers of `U` and `V`.
  let WU : ι → Set ↥U := fun i => {x : ↥U | x.1 ∈ W i}
  let WV : ι → Set ↥V := fun i => {x : ↥V | x.1 ∈ W i}
  have hWUopen : ∀ i, IsOpen (WU i) := fun i =>
    (hWopen i).preimage continuous_subtype_val
  have hWVopen : ∀ i, IsOpen (WV i) := fun i =>
    (hWopen i).preimage continuous_subtype_val
  have hWUcover : (⋃ i, WU i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x.1 ∈ (⋃ i, W i) := by rw [hWcover]; trivial
    simpa [WU] using hx
  have hWVcover : (⋃ i, WV i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x.1 ∈ (⋃ i, W i) := by rw [hWcover]; trivial
    simpa [WV] using hx
  -- Restricted cocycles.
  let cU : LocallyConstantCocycle WU G :=
  { c := fun i j x => c.c i j x.1
    isLocallyConstant := by
      intro i j
      let f : ↥(WU i ∩ WU j) → ↥(W i ∩ W j) :=
        fun x => ⟨x.1.1, ⟨x.2.1, x.2.2⟩⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      exact (c.isLocallyConstant i j).comp_continuous hf
    cocycle := by
      intro i j k x hi hj hk
      exact c.cocycle i j k x.1 hi hj hk }
  let cV : LocallyConstantCocycle WV G :=
  { c := fun i j x => c.c i j x.1
    isLocallyConstant := by
      intro i j
      let f : ↥(WV i ∩ WV j) → ↥(W i ∩ W j) :=
        fun x => ⟨x.1.1, ⟨x.2.1, x.2.2⟩⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      exact (c.isLocallyConstant i j).comp_continuous hf
    cocycle := by
      intro i j k x hi hj hk
      exact c.cocycle i j k x.1 hi hj hk }
  obtain ⟨aU, haU_lc, haU_split⟩ := hU WU hWUopen hWUcover G cU
  obtain ⟨aV, haV_lc, haV_split⟩ := hV WV hWVopen hWVcover G cV
  -- Choose a cover member at every point of `X`.
  have hmemW : ∀ x : X, ∃ i, x ∈ W i := fun x => by
    have hx : x ∈ (⋃ i, W i) := by rw [hWcover]; trivial
    simpa using hx
  let idx : X → ι := fun x => Classical.choose (hmemW x)
  have hidx : ∀ x, x ∈ W (idx x) := fun x => Classical.choose_spec (hmemW x)
  -- The discrepancy on the overlap.
  let gdisc : ↥(U ∩ V) → G := fun x =>
    aU (idx x.1) ⟨⟨x.1, x.2.1⟩, hidx x.1⟩ *
      (aV (idx x.1) ⟨⟨x.1, x.2.2⟩, hidx x.1⟩)⁻¹
  -- The discrepancy is independent of the chosen cover member.
  have gdisc_formula : ∀ (i : ι) (x : X) (hxU : x ∈ U) (hxV : x ∈ V) (hxW : x ∈ W i),
      gdisc ⟨x, ⟨hxU, hxV⟩⟩ =
        aU i ⟨⟨x, hxU⟩, hxW⟩ * (aV i ⟨⟨x, hxV⟩, hxW⟩)⁻¹ := by
    intro i x hxU hxV hxW
    let k := idx x
    have hkW : x ∈ W k := hidx x
    have hUeq : c.c k i x = (aU k ⟨⟨x, hxU⟩, hkW⟩)⁻¹ * aU i ⟨⟨x, hxU⟩, hxW⟩ :=
      haU_split k i ⟨x, hxU⟩ hkW hxW
    have hVeq : c.c k i x = (aV k ⟨⟨x, hxV⟩, hkW⟩)⁻¹ * aV i ⟨⟨x, hxV⟩, hxW⟩ :=
      haV_split k i ⟨x, hxV⟩ hkW hxW
    have hEq : (aU k ⟨⟨x, hxU⟩, hkW⟩)⁻¹ * aU i ⟨⟨x, hxU⟩, hxW⟩ =
        (aV k ⟨⟨x, hxV⟩, hkW⟩)⁻¹ * aV i ⟨⟨x, hxV⟩, hxW⟩ := by
      rw [← hUeq, hVeq]
    have hmain : aU k ⟨⟨x, hxU⟩, hkW⟩ * (aV k ⟨⟨x, hxV⟩, hkW⟩)⁻¹ =
        aU i ⟨⟨x, hxU⟩, hxW⟩ * (aV i ⟨⟨x, hxV⟩, hxW⟩)⁻¹ :=
      mul_inv_eq_mul_inv_of_inv_mul_eq hEq
    exact hmain
  -- Local constancy of the discrepancy.
  let CUV : ι → Set ↥(U ∩ V) := fun i => {x : ↥(U ∩ V) | x.1 ∈ W i}
  have hCUVopen : ∀ i, IsOpen (CUV i) := fun i =>
    (hWopen i).preimage continuous_subtype_val
  have gdisc_lc : IsLocallyConstant gdisc := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    let k := idx x.1
    have hxW : x.1 ∈ W k := hidx x.1
    let S : Set ↥(U ∩ V) := CUV k
    have hSopen : IsOpen S := hCUVopen k
    have hxS : x ∈ S := hxW
    -- On `S`, `gdisc` is the formula using `k`.
    let F : ↥S → G := fun y =>
      aU k ⟨⟨y.1.1, y.1.2.1⟩, y.2⟩ *
        (aV k ⟨⟨y.1.1, y.1.2.2⟩, y.2⟩)⁻¹
    have hF_lc : IsLocallyConstant F := by
      let pU : ↥S → ↥(WU k) := fun y => ⟨⟨y.1.1, y.1.2.1⟩, y.2⟩
      let pV : ↥S → ↥(WV k) := fun y => ⟨⟨y.1.1, y.1.2.2⟩, y.2⟩
      have hpU : Continuous pU := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      have hpV : Continuous pV := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      have h1 : IsLocallyConstant (fun y : ↥S => aU k (pU y)) :=
        (haU_lc k).comp_continuous hpU
      have h2 : IsLocallyConstant (fun y : ↥S => aV k (pV y)) :=
        (haV_lc k).comp_continuous hpV
      exact h1.comp₂ h2 fun a b => a * b⁻¹
    let xS : ↥S := ⟨x, hxS⟩
    obtain ⟨US, hUSopen, hxUS, hUSconst⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp hF_lc xS
    let Uout : Set ↥(U ∩ V) := Subtype.val '' US
    have hUoutopen : IsOpen Uout := hSopen.isOpenMap_subtype_val US hUSopen
    have hxUout : x ∈ Uout := ⟨xS, hxUS, rfl⟩
    refine ⟨Uout, hUoutopen, hxUout, ?_⟩
    intro z hz
    rcases hz with ⟨u, huUS, rfl⟩
    have hzg : gdisc u.1 = F u := by
      -- `gdisc_formula` with `k` and `u.1`
      simpa [F, u.2] using gdisc_formula k u.1.1 u.1.2.1 u.1.2.2 u.2
    have hxg : gdisc x = F xS := by
      simpa [F, xS, hxS] using gdisc_formula k x.1 x.2.1 x.2.2 hxW
    calc
      gdisc u.1 = F u := hzg
      _ = F xS := hUSconst u huUS
      _ = gdisc x := hxg.symm
  -- `gdisc` is constant on the connected overlap.
  have hgdisc_const : ∀ x : ↥(U ∩ V), gdisc x = gdisc ⟨hinter_conn.nonempty.choose,
      hinter_conn.nonempty.choose_spec⟩ := by
    intro x
    haveI : PreconnectedSpace ↥(U ∩ V) :=
      isPreconnected_iff_preconnectedSpace.mp hinter_conn.isPreconnected
    exact gdisc_lc.apply_eq_of_preconnectedSpace x
      ⟨hinter_conn.nonempty.choose, hinter_conn.nonempty.choose_spec⟩
  let g0 : G := gdisc ⟨hinter_conn.nonempty.choose, hinter_conn.nonempty.choose_spec⟩
  have hg0 : ∀ x : ↥(U ∩ V), gdisc x = g0 := hgdisc_const
  -- Adjust the `V`-splitting by `g0`.
  let aV' : ∀ i, ↥(WV i) → G := fun i y => g0 * aV i y
  have haV'_lc : ∀ i, IsLocallyConstant (aV' i) := by
    intro i
    exact (IsLocallyConstant.const (X := ↥(WV i)) g0).mul (haV_lc i)
  have haV'_split : ∀ i j x (hi : x ∈ WV i) (hj : x ∈ WV j),
      cV.c i j x = (aV' i ⟨x, hi⟩)⁻¹ * aV' j ⟨x, hj⟩ := by
    intro i j x hi hj
    rw [haV_split i j x hi hj]
    change (aV i ⟨x, hi⟩)⁻¹ * aV j ⟨x, hj⟩ =
      (g0 * aV i ⟨x, hi⟩)⁻¹ * (g0 * aV j ⟨x, hj⟩)
    group
  -- The two splittings agree on the overlap.
  have hglue : ∀ (i : ι) (x : X) (hxU : x ∈ U) (hxV : x ∈ V) (hxW : x ∈ W i),
      aV' i ⟨⟨x, hxV⟩, hxW⟩ = aU i ⟨⟨x, hxU⟩, hxW⟩ := by
    intro i x hxU hxV hxW
    have hdisc : gdisc ⟨x, ⟨hxU, hxV⟩⟩ = g0 := hg0 ⟨x, ⟨hxU, hxV⟩⟩
    have hform := gdisc_formula i x hxU hxV hxW
    have hg0eq : g0 = aU i ⟨⟨x, hxU⟩, hxW⟩ * (aV i ⟨⟨x, hxV⟩, hxW⟩)⁻¹ := by
      rw [← hdisc, hform]
    change g0 * aV i ⟨⟨x, hxV⟩, hxW⟩ = aU i ⟨⟨x, hxU⟩, hxW⟩
    calc
      g0 * aV i ⟨⟨x, hxV⟩, hxW⟩ =
          (aU i ⟨⟨x, hxU⟩, hxW⟩ * (aV i ⟨⟨x, hxV⟩, hxW⟩)⁻¹) *
            aV i ⟨⟨x, hxV⟩, hxW⟩ := by rw [hg0eq]
      _ = aU i ⟨⟨x, hxU⟩, hxW⟩ := by group
  -- Glue the two splittings on each `W i`.
  let aX : ∀ i, ↥(W i) → G := fun i y =>
    if hyU : y.1 ∈ U then
      aU i ⟨⟨y.1, hyU⟩, y.2⟩
    else
      let hyV : y.1 ∈ V := by
        have hy : y.1 ∈ U ∪ V := by rw [hcover]; trivial
        have hy' : y.1 ∈ U ∨ y.1 ∈ V := by simpa [Set.mem_union] using hy
        exact hy'.resolve_left hyU
      aV' i ⟨⟨y.1, hyV⟩, y.2⟩
  have hX_eq_U : ∀ (i : ι) (y : ↥(W i)) (hyU : y.1 ∈ U),
      aX i y = aU i ⟨⟨y.1, hyU⟩, y.2⟩ := by
    intro i y hyU
    simp [aX, hyU]
  have hX_eq_V : ∀ (i : ι) (y : ↥(W i)) (hyV : y.1 ∈ V),
      aX i y = aV' i ⟨⟨y.1, hyV⟩, y.2⟩ := by
    intro i y hyV
    by_cases hyU : y.1 ∈ U
    · rw [hX_eq_U i y hyU]
      exact (hglue i y.1 hyU hyV y.2).symm
    · simp [aX, hyU]
  have haX_lc : ∀ i, IsLocallyConstant (aX i) := by
    intro i
    let SU : Set ↥(W i) := {y | y.1 ∈ U}
    let SV : Set ↥(W i) := {y | y.1 ∈ V}
    have hSUopen : IsOpen SU := hUopen.preimage continuous_subtype_val
    have hSVopen : IsOpen SV := hVopen.preimage continuous_subtype_val
    have hSUcover : SU ∪ SV = Set.univ := by
      ext y
      simp only [SU, SV, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hy : y.1 ∈ U ∪ V := by rw [hcover]; trivial
      have hy' : y.1 ∈ U ∨ y.1 ∈ V := by simpa [Set.mem_union] using hy
      exact hy'
    apply isLocallyConstant_of_isOpen_cover hSUopen hSVopen hSUcover
    · let pU : ↥SU → ↥(WU i) := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      have hpU : Continuous pU := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      have hcomp : IsLocallyConstant (fun y : ↥SU => aU i (pU y)) :=
        (haU_lc i).comp_continuous hpU
      have hfun : (fun y : ↥SU => aX i y.1) = (fun y : ↥SU => aU i (pU y)) := by
        funext y
        exact hX_eq_U i y.1 y.2
      rw [hfun]
      exact hcomp
    · let pV : ↥SV → ↥(WV i) := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      have hpV : Continuous pV := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      have hcomp : IsLocallyConstant (fun y : ↥SV => aV' i (pV y)) :=
        (haV'_lc i).comp_continuous hpV
      have hfun : (fun y : ↥SV => aX i y.1) = (fun y : ↥SV => aV' i (pV y)) := by
        funext y
        exact hX_eq_V i y.1 y.2
      rw [hfun]
      exact hcomp
  -- Check the splitting equation globally.
  refine ⟨aX, haX_lc, ?_⟩
  intro i j x hi hj
  by_cases hxU : x ∈ U
  · rw [hX_eq_U i ⟨x, hi⟩ hxU, hX_eq_U j ⟨x, hj⟩ hxU]
    exact haU_split i j ⟨x, hxU⟩ hi hj
  · have hxV : x ∈ V := by
      have hx : x ∈ U ∪ V := by rw [hcover]; trivial
      have hx' : x ∈ U ∨ x ∈ V := by simpa [Set.mem_union] using hx
      exact hx'.resolve_left hxU
    rw [hX_eq_V i ⟨x, hi⟩ hxV, hX_eq_V j ⟨x, hj⟩ hxV]
    exact haV'_split i j ⟨x, hxV⟩ hi hj



theorem exists_global_mdifferentiable_root_of_splitting
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) (⊤ : WithTop ℕ∞) X]
    {n : ℕ} (hn : 0 < n)
    {g : X → ℂ} (hg_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hg_ne : ∀ x, g x ≠ 0)
    (hsplit : HasLocallyConstantSplitting.{u, u, 0} X) :
    ∃ H : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧ ∀ x, H x ^ n = g x := by
  classical
  have hrad : ∀ x : X, ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) ρ ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      perronChartDisk x ρ ⊆ Set.univ := fun x =>
    exists_perronRadius_disk_subset x Set.univ isOpen_univ (Set.mem_univ x)
  let rad : X → ℝ := fun x => Classical.choose (hrad x)
  have hrad_pos : ∀ x, 0 < rad x := fun x => (Classical.choose_spec (hrad x)).1
  have hrad_closed : ∀ x,
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) (rad x) ⊆
        (extChartAt 𝓘(ℂ) x).target :=
    fun x => (Classical.choose_spec (hrad x)).2.1
  let U : X → Set X := fun x => perronChartDisk x (rad x)
  have hUopen : ∀ x, IsOpen (U x) := fun x => isOpen_perronChartDisk x (rad x)
  have hUcover : (⋃ x, U x) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨p, center_mem_perronChartDisk (hrad_pos p)⟩
  -- Local roots on every canonical chart disk.
  have hlocalData : ∀ c : X,
      ∃ (f : ℂ → ℂ),
        ContinuousOn f (Metric.ball (extChartAt 𝓘(ℂ) c c) (rad c)) ∧
        DifferentiableOn ℂ f (Metric.ball (extChartAt 𝓘(ℂ) c c) (rad c)) ∧
        (∀ w, f w ^ n = g ((extChartAt 𝓘(ℂ) c).symm w)) := by
    intro c
    set e := extChartAt 𝓘(ℂ) c with he
    set r := rad c with hrdef
    have hr : 0 < r := hrad_pos c
    have hclosed : Metric.closedBall (e c) r ⊆ e.target := by
      simpa [e, r] using hrad_closed c
    have hball_target : Metric.ball (e c) r ⊆ e.target :=
      (Metric.ball_subset_closedBall).trans hclosed
    have hsc : IsSimplyConnected (Metric.ball (e c) r) := by
      haveI : ContractibleSpace (Metric.ball (e c) r) :=
        Metric.contractibleSpace_ball (x := e c) (r := r) hr
      change SimplyConnectedSpace (Metric.ball (e c) r)
      infer_instance
    have hG_cont : ContinuousOn (fun w : ℂ => g (e.symm w)) (Metric.ball (e c) r) :=
      hg_holo.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm c).mono hball_target)
    have hG_nz : 0 ∉ (fun w : ℂ => g (e.symm w)) '' Metric.ball (e c) r := by
      rintro ⟨w, hw, hzero⟩
      exact hg_ne (e.symm w) hzero
    obtain ⟨f, hf_cont, hf_pow⟩ :=
      Complex.exists_continuousOn_pow_eq hsc Metric.isOpen_ball hG_cont hG_nz
        (Nat.ne_of_gt hn)
    have hG_diff : DifferentiableOn ℂ (fun w : ℂ => g (e.symm w))
        (Metric.ball (e c) r) :=
      differentiableOn_chart_of_mdifferentiableOn (x := c) (R := r) hclosed
        (hg_holo.mdifferentiableOn)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball (e c) r) :=
      PlanarSchwarz.differentiableOn_of_pow_eq Metric.isOpen_ball (Nat.succ_le_of_lt hn) hf_cont hG_diff
        (fun w _ => hf_pow w)
        (by
          intro w hw hzero
          exact hG_nz ⟨w, hw, hzero⟩)
    exact ⟨f, hf_cont, hf_diff, fun w => hf_pow w⟩
  let f : X → ℂ → ℂ := fun c => Classical.choose (hlocalData c)
  have hf_cont : ∀ c, ContinuousOn (f c) (Metric.ball (extChartAt 𝓘(ℂ) c c) (rad c)) :=
    fun c => (Classical.choose_spec (hlocalData c)).1
  have hf_diff : ∀ c, DifferentiableOn ℂ (f c)
      (Metric.ball (extChartAt 𝓘(ℂ) c c) (rad c)) :=
    fun c => (Classical.choose_spec (hlocalData c)).2.1
  have hf_pow : ∀ c (w : ℂ),
      f c w ^ n = g ((extChartAt 𝓘(ℂ) c).symm w) :=
    fun c => (Classical.choose_spec (hlocalData c)).2.2
  -- The local roots on the cover `U`.
  let hloc : ∀ c : X, ↥(U c) → ℂ := fun c y => f c (extChartAt 𝓘(ℂ) c y.1)
  have hh_cont : ∀ c, Continuous (hloc c) := by
    intro c
    have hcontOn : ContinuousOn (fun x : X => f c (extChartAt 𝓘(ℂ) c x)) (U c) := by
      have he : ContinuousOn (extChartAt 𝓘(ℂ) c) (U c) :=
        (continuousOn_extChartAt c).mono (perronChartDisk_subset_source c (rad c))
      have hmaps : Set.MapsTo (extChartAt 𝓘(ℂ) c) (U c)
          (Metric.ball (extChartAt 𝓘(ℂ) c c) (rad c)) :=
        fun x hx => hx.2
      exact (hf_cont c).comp he hmaps
    exact hcontOn.domRestrict
  have hh_pow : ∀ (c : X) (x : X) (hx : x ∈ U c),
      (hloc c ⟨x, hx⟩) ^ n = g x := by
    intro c x hx
    have hxsrc : x ∈ (extChartAt 𝓘(ℂ) c).source := hx.1
    calc
      (hloc c ⟨x, hx⟩) ^ n = f c (extChartAt 𝓘(ℂ) c x) ^ n := rfl
      _ = g ((extChartAt 𝓘(ℂ) c).symm (extChartAt 𝓘(ℂ) c x)) := hf_pow c _
      _ = g x := by rw [(extChartAt 𝓘(ℂ) c).left_inv hxsrc]
  -- Split the overlap cocycle and glue the root.
  obtain ⟨H, hH_pow, a, ha_lc, hH_loc⟩ :=
    exists_global_root_of_splitting (g := g) (h := hloc)
      hUopen hUcover hsplit hn hg_ne hh_cont hh_pow
  -- Each local root is holomorphic on its chart disk.
  have hlocal_md : ∀ c : X, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun p : X => f c (extChartAt 𝓘(ℂ) c p)) (U c) := by
    intro c
    exact green_mdifferentiableOn_comp_chart (x := c) (R := rad c) (Ψ := f c) (hf_diff c)
  -- Holomorphy of the glued root.
  have hH_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
    intro x
    let c := x
    have hxU : x ∈ U c := center_mem_perronChartDisk (hrad_pos c)
    let y0 : ↥(U c) := ⟨x, hxU⟩
    obtain ⟨W, hWopen, hyW, hWconst⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp (ha_lc c) y0
    let V : Set X := Subtype.val '' W
    have hVopen : IsOpen V := (hUopen c).isOpenMap_subtype_val W hWopen
    have hxV : x ∈ V := ⟨y0, hyW, rfl⟩
    let ζ : ℂ := (((a c y0 : rootsOfUnity n ℂ) : ℂˣ) : ℂ)
    have hH_on_V : ∀ p ∈ V, H p = f c (extChartAt 𝓘(ℂ) c p) * ζ⁻¹ := by
      intro p hp
      rcases hp with ⟨u, huW, rfl⟩
      have huU : u.1 ∈ U c := u.2
      have hlocH := hH_loc c u.1 huU
      have haeq : a c ⟨u.1, huU⟩ = a c y0 := hWconst u huW
      rw [hlocH, haeq]
    have hfun_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun p : X => f c (extChartAt 𝓘(ℂ) c p) * ζ⁻¹) x := by
      have hmdOn := hlocal_md c
      have hxU_nhds : U c ∈ 𝓝 x := (hUopen c).mem_nhds hxU
      have hmdAt : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun p : X => f c (extChartAt 𝓘(ℂ) c p)) x :=
        hmdOn.mdifferentiableAt hxU_nhds
      exact hmdAt.mul mdifferentiableAt_const
    have hev : H =ᶠ[𝓝 x]
        (fun p : X => f c (extChartAt 𝓘(ℂ) c p) * ζ⁻¹) := by
      filter_upwards [hVopen.mem_nhds hxV] with p hp
      exact hH_on_V p hp
    exact hfun_md.congr_of_eventuallyEq hev
  exact ⟨H, hH_md, hH_pow⟩



def perronChartDisk_homeomorph_ball
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {c : X} {r : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) c c) r ⊆ (extChartAt 𝓘(ℂ) c).target) :
    ↥(perronChartDisk c r) ≃ₜ
      ↥(Metric.ball (extChartAt 𝓘(ℂ) c c) r) := by
  let e := chartAt ℂ c
  have hsource : perronChartDisk c r ⊆ e.source := by
    simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using perronChartDisk_subset_source c r
  have himage : e '' perronChartDisk c r = Metric.ball (extChartAt 𝓘(ℂ) c c) r := by
    simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using
      image_extChartAt_chartDisk_eq (x := c) (R := r) hclosed
  exact e.homeomorphOfImageSubsetSource hsource himage

lemma hasLocallyConstantSplitting_perronChartDisk
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {c : X} {r : ℝ}
    (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) c c) r ⊆ (extChartAt 𝓘(ℂ) c).target) :
    HasLocallyConstantSplitting.{u, uι, uG} ↥(perronChartDisk c r) := by
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hhomeo := perronChartDisk_homeomorph_ball (X := X) (c := c) (r := r) hclosed
  haveI : ContractibleSpace ↥(Metric.ball (extChartAt 𝓘(ℂ) c c) r) :=
    Metric.contractibleSpace_ball (x := extChartAt 𝓘(ℂ) c c) (r := r) hr
  haveI : ContractibleSpace ↥(perronChartDisk c r) := hhomeo.contractibleSpace
  haveI : LocallyPathConnectedSpace ↥(perronChartDisk c r) :=
    (isOpen_perronChartDisk c r).locallyPathConnectedSpace
  intro ι U hUopen hUcover G hG c
  exact LocallyConstantCocycle.exists_splitting hUopen hUcover c


theorem hasLocallyConstantSplitting_of_homeomorph
    {X : Type uΩ} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y)
    (h : HasLocallyConstantSplitting.{uΩ, uι, uG} X) :
    HasLocallyConstantSplitting.{uY, uι, uG} Y := by
  intro ι V hVopen hVcover G hG c
  let V' : ι → Set X := fun i => e ⁻¹' V i
  have hV'open : ∀ i, IsOpen (V' i) := fun i =>
    (hVopen i).preimage e.continuous
  have hV'cover : (⋃ i, V' i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : e x ∈ (⋃ i, V i) := by rw [hVcover]; trivial
    simpa [V'] using hx
  let c' : LocallyConstantCocycle V' G :=
  { c := fun i j x => c.c i j (e x)
    isLocallyConstant := by
      intro i j
      let f : ↥(V' i ∩ V' j) → ↥(V i ∩ V j) :=
        fun x => ⟨e x.1, ⟨x.2.1, x.2.2⟩⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        exact e.continuous.comp continuous_subtype_val
      exact (c.isLocallyConstant i j).comp_continuous hf
    cocycle := by
      intro i j k x hi hj hk
      exact c.cocycle i j k (e x) hi hj hk }
  obtain ⟨a', ha'_lc, ha'_split⟩ := h V' hV'open hV'cover G c'
  let a : ∀ i, ↥(V i) → G := fun i y =>
    a' i ⟨e.symm y.1, by
      change e (e.symm y.1) ∈ V i
      simp⟩
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hmap : Continuous (fun y : ↥(V i) =>
        (⟨e.symm y.1, by
          change e (e.symm y.1) ∈ V i
          simp⟩ : ↥(V' i))) := by
      apply Continuous.subtype_mk
      exact e.symm.continuous.comp continuous_subtype_val
    exact (ha'_lc i).comp_continuous hmap
  · intro i j y hi hj
    have hsplit := ha'_split i j (e.symm y) (by simpa [V'] using hi)
      (by simpa [V'] using hj)
    -- rewrite the pulled-back cocycle value
    simpa [a, c', V', e.apply_symm_apply] using hsplit


theorem hasLocallyConstantSplitting_union_sets
    {Y : Type uΩ} [TopologicalSpace Y] {U V : Set Y}
    (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hinter : IsConnected (U ∩ V))
    (hU : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥U)
    (hV : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥V) :
    HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(U ∪ V) := by
  classical
  let U' : Set ↥(U ∪ V) := {x | x.1 ∈ U}
  let V' : Set ↥(U ∪ V) := {x | x.1 ∈ V}
  have hUopen' : IsOpen U' := hUopen.preimage continuous_subtype_val
  have hVopen' : IsOpen V' := hVopen.preimage continuous_subtype_val
  have hcover' : U' ∪ V' = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : x.1 ∈ U ∪ V := x.2
      simpa only [U', V', Set.mem_ofPred_eq, Set.mem_union] using hx
  -- The intersection of the pulled-back sets is connected.
  have hconn' : IsConnected (U' ∩ V') := by
    haveI : ConnectedSpace ↥(U ∩ V) := isConnected_iff_connectedSpace.mp hinter
    let f : ↥(U ∩ V) → ↥(U ∪ V) := fun y => ⟨y.1, Or.inl y.2.1⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val
    have himg : f '' Set.univ = U' ∩ V' := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact ⟨y.2.1, y.2.2⟩
      · intro hx
        refine ⟨⟨x.1, ⟨hx.1, hx.2⟩⟩, trivial, ?_⟩
        rfl
    rw [← himg]
    exact isConnected_univ.image f hf.continuousOn
  -- Homeomorphisms with the original subtypes.
  let eU : ↥U' ≃ₜ ↥U :=
  { toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact rfl
    right_inv := by
      intro u
      exact rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val }
  let eV : ↥V' ≃ₜ ↥V :=
  { toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun u => ⟨⟨u.1, Or.inr u.2⟩, u.2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact rfl
    right_inv := by
      intro u
      exact rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val }
  have hU' : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥U' :=
    hasLocallyConstantSplitting_of_homeomorph.{uΩ, uι, uG, uΩ} (e := eU.symm) (h := hU)
  have hV' : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥V' :=
    hasLocallyConstantSplitting_of_homeomorph.{uΩ, uι, uG, uΩ} (e := eV.symm) (h := hV)
  exact (hasLocallyConstantSplitting_union.{uΩ, uι, uG}
    (X := ↥(U ∪ V)) (U := U') (V := V') hUopen' hVopen' hcover' hconn' hU' hV' :
      HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(U ∪ V))



def chainPrefix {Y : Type*} (U : ℕ → Set Y) : ℕ → Set Y
  | 0 => U 0
  | n + 1 => chainPrefix U n ∪ U (n + 1)

theorem hasLocallyConstantSplitting_chainPrefix
    {Y : Type uΩ} [TopologicalSpace Y] (U : ℕ → Set Y)
    (hUopen : ∀ n, IsOpen (U n))
    (hU : ∀ n, HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(U n))
    (hchain : ∀ n, IsConnected (U (n + 1) ∩ chainPrefix U n)) :
    ∀ n, HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(chainPrefix U n) := by
  have hPopen : ∀ n, IsOpen (chainPrefix U n) := by
    intro n
    induction n with
    | zero => exact hUopen 0
    | succ n ih => exact ih.union (hUopen (n + 1))
  intro n
  induction n with
  | zero => exact hU 0
  | succ n ih =>
      have hconn : IsConnected (chainPrefix U n ∩ U (n + 1)) := by
        simpa [Set.inter_comm] using hchain n
      have hres : HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(chainPrefix U n ∪ U (n + 1)) :=
        (hasLocallyConstantSplitting_union_sets.{uΩ, uι, uG} (hPopen n) (hUopen (n + 1))
          hconn ih (hU (n + 1)) :
          HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(chainPrefix U n ∪ U (n + 1)))
      change HasLocallyConstantSplitting.{uΩ, uι, uG} ↥(chainPrefix U n ∪ U (n + 1))
      exact hres


/-! ## Hole-filled domains (Building Block B infrastructure) -/

/-- Non-relatively-compact connected components of `(closure U)ᶜ`, removed when
hole-filling. -/
def unboundedComplementaryComponents {Y : Type*} [TopologicalSpace Y] (U : Set Y) :
    Set (Set Y) :=
  { C : Set Y |
    (∃ y ∈ (closure U)ᶜ, C = connectedComponentIn (closure U)ᶜ y) ∧
      ¬ IsCompact (closure C) }

/-- The complement of the closures of the unbounded complementary components of `U`. -/
def holeFilledCore {Y : Type*} [TopologicalSpace Y] (U : Set Y) : Set Y :=
  Set.univ \ ⋃ C ∈ unboundedComplementaryComponents U, closure C

/-- Hole-filled connected open domain containing `U` (and `p₀ ∈ U`). -/
def holeFilledDomain {Y : Type*} [TopologicalSpace Y] (U : Set Y) (p₀ : Y) : Set Y :=
  connectedComponentIn (holeFilledCore U) p₀

/-- Every open set is contained in its hole-filled core. -/
lemma subset_holeFilledCore {Y : Type*} [TopologicalSpace Y] {U : Set Y}
    (hU : IsOpen U) : U ⊆ holeFilledCore U := by
  intro x hx
  simp only [holeFilledCore, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
    exists_prop, not_exists, not_and]
  intro C hC hxcl
  rcases hC with ⟨⟨y, hy, rfl⟩, _⟩
  have hUsub : U ⊆ interior (closure U) := hU.subset_interior_closure
  have hxint : x ∈ interior (closure U) := hUsub hx
  have hsub : connectedComponentIn (closure U)ᶜ y ⊆ (closure U)ᶜ :=
    connectedComponentIn_subset _ _
  have hclsub : closure (connectedComponentIn (closure U)ᶜ y) ⊆
      closure (closure U)ᶜ := closure_mono hsub
  have hxnot : x ∈ (interior (closure U))ᶜ := by
    have hx' := hclsub hxcl
    rwa [closure_compl] at hx'
  exact hxnot hxint

/-- A preconnected open set containing the basepoint is contained in its hole-filled
domain. -/
lemma subset_holeFilledDomain_of_preconnected {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} {p₀ : Y} (hU : IsOpen U) (hconn : IsPreconnected U) (hp₀ : p₀ ∈ U) :
    U ⊆ holeFilledDomain U p₀ :=
  hconn.subset_connectedComponentIn hp₀ (subset_holeFilledCore hU)

/-- If there are finitely many unbounded complementary components, the hole-filled core
is open. -/
lemma isOpen_holeFilledCore {Y : Type*} [TopologicalSpace Y] {U : Set Y}
    (hfin : (unboundedComplementaryComponents U).Finite) :
    IsOpen (holeFilledCore U) := by
  have hclosed : IsClosed (⋃ C ∈ unboundedComplementaryComponents U, closure C) :=
    hfin.isClosed_biUnion (fun C _ => isClosed_closure)
  have heq : holeFilledCore U =
      (⋃ C ∈ unboundedComplementaryComponents U, closure C)ᶜ := by
    unfold holeFilledCore
    rw [Set.compl_eq_univ_sdiff]
  rw [heq]
  exact hclosed.isOpen_compl

/-- With finiteness of the unbounded complementary components, the hole-filled domain is
open (in a locally connected space). -/
lemma isOpen_holeFilledDomain {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {U : Set Y} {p₀ : Y} (hfin : (unboundedComplementaryComponents U).Finite) :
    IsOpen (holeFilledDomain U p₀) := by
  unfold holeFilledDomain
  exact (isOpen_holeFilledCore hfin).connectedComponentIn

/-- The hole-filled domain is connected when the basepoint lies in the open set `U`. -/
lemma isConnected_holeFilledDomain {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} {p₀ : Y} (hU : IsOpen U) (hp₀ : p₀ ∈ U) :
    IsConnected (holeFilledDomain U p₀) := by
  have hp₀core : p₀ ∈ holeFilledCore U := subset_holeFilledCore hU hp₀
  exact isConnected_connectedComponentIn_iff.mpr hp₀core

/-- A connected component of `(closure U)ᶜ` is open in a locally connected space. -/
lemma isOpen_complementComponent {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (U : Set Y) (y : Y) :
    IsOpen (connectedComponentIn (closure U)ᶜ y) :=
  (isClosed_closure.isOpen_compl).connectedComponentIn

/-- Each complementary component of `U` has boundary in `closure U`. -/
lemma frontier_complementComponent_subset_closure {Y : Type*} [TopologicalSpace Y]
    [LocallyConnectedSpace Y] (U : Set Y) {y : Y} (hy : y ∈ (closure U)ᶜ) :
    frontier (connectedComponentIn (closure U)ᶜ y) ⊆ closure U := by
  set C : Set Y := connectedComponentIn (closure U)ᶜ y with hC
  have hCopen : IsOpen C := isOpen_complementComponent U y
  intro x hx
  have hxcl : x ∈ closure C := frontier_subset_closure hx
  have hxnotC : x ∉ C := by
    have hx' := hx
    rw [hCopen.frontier_eq] at hx'
    exact hx'.2
  by_contra hxnot
  have hxF : x ∈ (closure U)ᶜ := hxnot
  have hDopen : IsOpen (connectedComponentIn (closure U)ᶜ x) :=
    isOpen_complementComponent U x
  have hxmemD : x ∈ connectedComponentIn (closure U)ᶜ x :=
    mem_connectedComponentIn hxF
  obtain ⟨w, hwD, hwC⟩ := mem_closure_iff.mp hxcl
    (connectedComponentIn (closure U)ᶜ x) hDopen hxmemD
  have hDC : connectedComponentIn (closure U)ᶜ x = C := by
    have h1 : connectedComponentIn (closure U)ᶜ x =
        connectedComponentIn (closure U)ᶜ w := connectedComponentIn_eq hwD
    have h2 : C = connectedComponentIn (closure U)ᶜ w := connectedComponentIn_eq hwC
    rw [h1, h2]
  have hxC : x ∈ C := by
    rw [← hDC]
    exact hxmemD
  exact hxnotC hxC

/-- **Finiteness of the unbounded complementary components.**  If an open set `U` has a
relatively compact open neighbourhood `V` with `closure U ⊆ V`, then only finitely many
connected components of `(closure U)ᶜ` fail to be relatively compact.  This is the
point-set core of the hole-filled exhaustion construction: every unbounded component
meets the compact frontier of `V`. -/
theorem finite_unboundedComplementaryComponents
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [LocallyConnectedSpace Y] [NoncompactSpace Y]
    {U V : Set Y} (hU : U.Nonempty)
    (hUV : closure U ⊆ V) (hVopen : IsOpen V)
    (hVcompact : IsCompact (closure V)) :
    (unboundedComplementaryComponents U).Finite := by
  classical
  set F : Set Y := (closure U)ᶜ with hF
  have hFopen : IsOpen F := isClosed_closure.isOpen_compl
  -- All connected components of `F`, as a subtype.
  let Comp : Type _ := { C : Set Y // ∃ y ∈ F, C = connectedComponentIn F y }
  let comp : Comp → Set Y := fun a => a.1
  have hcomp_open : ∀ a : Comp, IsOpen (comp a) := by
    rintro ⟨C, y, hyF, rfl⟩
    exact hFopen.connectedComponentIn
  have hcomp_mem : ∀ (a : Comp) (x : Y), x ∈ comp a →
      ∀ b : Comp, x ∈ comp b → comp a = comp b := by
    rintro ⟨C, y, hyF, hCdef⟩ x hxC ⟨D, z, hzF, hDdef⟩ hxD
    change C = D
    subst hCdef
    subst hDdef
    have h1 : connectedComponentIn F y = connectedComponentIn F x :=
      connectedComponentIn_eq hxC
    have h2 : connectedComponentIn F z = connectedComponentIn F x :=
      connectedComponentIn_eq hxD
    exact h1.trans h2.symm
  have hKsubsetF : frontier V ⊆ F := by
    intro x hx
    have hxcl : x ∈ closure V := frontier_subset_closure hx
    have hxnotV : x ∉ V := by
      have hx' := hx
      rw [hVopen.frontier_eq] at hx'
      exact hx'.2
    change x ∈ (closure U)ᶜ
    intro hxU
    exact hxnotV (hUV hxU)
  have hKcompact : IsCompact (frontier V) :=
    hVcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcoverK : frontier V ⊆ ⋃ a : Comp, comp a := by
    intro x hx
    have hxF : x ∈ F := hKsubsetF hx
    let a : Comp := ⟨connectedComponentIn F x, ⟨x, hxF, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨a, mem_connectedComponentIn hxF⟩
  obtain ⟨t, ht⟩ := hKcompact.elim_finite_subcover comp hcomp_open hcoverK
  -- The finite set of components which meet the compact frontier of `V`.
  let M : Set (Set Y) :=
    { C : Set Y | ∃ y ∈ F, C = connectedComponentIn F y ∧ (C ∩ frontier V).Nonempty }
  have hfinM : M.Finite := by
    have hfin_image : (comp '' (t : Set Comp)).Finite := t.finite_toSet.image comp
    refine hfin_image.subset ?_
    rintro C ⟨y, hyF, rfl, hCint⟩
    rcases hCint with ⟨x, hxC, hxK⟩
    have hxmem : x ∈ ⋃ a ∈ t, comp a := ht hxK
    obtain ⟨a, ha_t, hxcomp⟩ := Set.mem_iUnion₂.mp hxmem
    let b : Comp := ⟨connectedComponentIn F y, ⟨y, hyF, rfl⟩⟩
    have hba : comp b = comp a := hcomp_mem b x hxC a hxcomp
    refine ⟨a, ?_, ?_⟩
    · simpa using ha_t
    · exact hba.symm
  -- Every unbounded component meets `frontier V`.
  refine hfinM.subset ?_
  intro C hC
  rcases hC with ⟨⟨y, hyF, hCdef⟩, hnc⟩
  subst hCdef
  set D : Set Y := connectedComponentIn F y with hD
  have hDne : D.Nonempty := ⟨y, mem_connectedComponentIn hyF⟩
  have hDopen : IsOpen D := hFopen.connectedComponentIn
  have hDproper : D ≠ Set.univ := by
    intro hDuniv
    rcases hU with ⟨u, huU⟩
    have huD : u ∈ D := by rw [hDuniv]; trivial
    have huF : u ∈ F := connectedComponentIn_subset F y huD
    exact huF (subset_closure huU)
  have hfrontD_ne : (frontier D).Nonempty :=
    (nonempty_frontier_iff).mpr ⟨hDne, hDproper⟩
  have hfrontD_sub : frontier D ⊆ closure U := by
    simpa [hD] using frontier_complementComponent_subset_closure U hyF
  -- `D` meets `V`.
  have hDintV : (D ∩ V).Nonempty := by
    by_contra hno
    have hDsubVc : D ⊆ Vᶜ := by
      intro x hxD
      by_contra hxV
      exact hno ⟨x, hxD, by simpa using hxV⟩
    have hclDsubVc : closure D ⊆ Vᶜ := closure_minimal hDsubVc hVopen.isClosed_compl
    have hfront_empty : frontier D = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro x hx
      have hxV : x ∈ V := hUV (hfrontD_sub hx)
      exact (hclDsubVc (frontier_subset_closure hx)) hxV
    exact hfrontD_ne.ne_empty hfront_empty
  -- `D` is not contained in `closure V`, since `closure D` is not compact.
  have hDnot_sub_clV : ¬ D ⊆ closure V := by
    intro hsub
    have hclDsub : closure D ⊆ closure V := closure_minimal hsub isClosed_closure
    exact hnc (hVcompact.of_isClosed_subset isClosed_closure hclDsub)
  have hDintYclV : (D ∩ (closure V)ᶜ).Nonempty := by
    rw [Set.not_subset] at hDnot_sub_clV
    rcases hDnot_sub_clV with ⟨x, hxD, hxnot⟩
    exact ⟨x, hxD, hxnot⟩
  -- A connected set meeting `V` and `(closure V)ᶜ` meets `frontier V`.
  have hDintK : (D ∩ frontier V).Nonempty := by
    by_contra hno
    have hDsub : D ⊆ V ∪ (closure V)ᶜ := by
      intro x hxD
      by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · right
        intro hxclV
        apply hno
        refine ⟨x, hxD, ?_⟩
        rw [hVopen.frontier_eq]
        exact ⟨hxclV, hxV⟩
    have hdisj : Disjoint V (closure V)ᶜ := by
      rw [Set.disjoint_iff_inter_eq_empty]
      apply Set.eq_empty_of_subset_empty
      intro x hx
      exact hx.2 (subset_closure hx.1)
    have hconn : IsPreconnected D := isPreconnected_connectedComponentIn
    have hsub_or := hconn.subset_or_subset hVopen isClosed_closure.isOpen_compl
      hdisj hDsub
    rcases hsub_or with hsubV | hsubVc
    · rcases hDintYclV with ⟨x, hxD, hxVc⟩
      exact hxVc (subset_closure (hsubV hxD))
    · rcases hDintV with ⟨x, hxD, hxV⟩
      exact hsubVc hxD (subset_closure hxV)
  exact ⟨y, hyF, hD.symm, by simpa [hD] using hDintK⟩

/-- **Relative compactness of the hole-filled domain.**  Under the same relatively
compact collar hypothesis as `finite_unboundedComplementaryComponents`, the closure of
the hole-filled connected component is compact. -/
theorem isCompact_closure_holeFilledDomain
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [LocallyConnectedSpace Y] [NoncompactSpace Y]
    {U V : Set Y} {p₀ : Y} (hUopen : IsOpen U)
    (hUV : closure U ⊆ V) (hVopen : IsOpen V)
    (hVcompact : IsCompact (closure V)) :
    IsCompact (closure (holeFilledDomain U p₀)) := by
  classical
  set F : Set Y := (closure U)ᶜ with hF
  have hFopen : IsOpen F := isClosed_closure.isOpen_compl
  let Comp : Type _ := { C : Set Y // ∃ y ∈ F, C = connectedComponentIn F y }
  let comp : Comp → Set Y := fun a => a.1
  have hcomp_open : ∀ a : Comp, IsOpen (comp a) := by
    rintro ⟨C, y, hyF, rfl⟩
    exact hFopen.connectedComponentIn
  have hKsubsetF : frontier V ⊆ F := by
    intro x hx
    have hxnotV : x ∉ V := by
      have hx' := hx
      rw [hVopen.frontier_eq] at hx'
      exact hx'.2
    change x ∈ (closure U)ᶜ
    intro hxU
    exact hxnotV (hUV hxU)
  have hKcompact : IsCompact (frontier V) :=
    hVcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcoverK : frontier V ⊆ ⋃ a : Comp, comp a := by
    intro x hx
    have hxF : x ∈ F := hKsubsetF hx
    let a : Comp := ⟨connectedComponentIn F x, ⟨x, hxF, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨a, mem_connectedComponentIn hxF⟩
  obtain ⟨t, ht⟩ := hKcompact.elim_finite_subcover comp hcomp_open hcoverK
  let tS : Finset Comp := t.filter (fun a => IsCompact (closure (comp a)))
  let K : Set Y := closure V ∪ ⋃ a ∈ tS, closure (comp a)
  have hK1 : IsCompact (closure V) := hVcompact
  have hK2 : IsCompact (⋃ a ∈ tS, closure (comp a)) :=
    tS.isCompact_biUnion (fun a ha => (Finset.mem_filter.mp ha).2)
  have hKcompact : IsCompact K := hK1.union hK2
  have hΩsubK : holeFilledDomain U p₀ ⊆ K := by
    intro x hxΩ
    by_cases hxclV : x ∈ closure V
    · exact Or.inl hxclV
    · right
      have hxF : x ∈ F := by
        change x ∈ (closure U)ᶜ
        intro hxU
        exact hxclV (subset_closure (hUV hxU))
      let D : Set Y := connectedComponentIn F x
      have hxD : x ∈ D := mem_connectedComponentIn hxF
      have hDcomp : IsCompact (closure D) := by
        by_contra hnc
        have hDunbounded : D ∈ unboundedComplementaryComponents U := by
          refine ⟨⟨x, hxF, rfl⟩, ?_⟩
          simpa [D] using hnc
        have hxH : x ∈ holeFilledCore U :=
          connectedComponentIn_subset _ _ hxΩ
        have hxnotUnion : x ∉ ⋃ C ∈ unboundedComplementaryComponents U, closure C := by
          have hxH' := hxH
          simp only [holeFilledCore, Set.mem_sdiff, Set.mem_univ, true_and] at hxH'
          exact hxH'
        apply hxnotUnion
        exact Set.mem_biUnion hDunbounded (subset_closure hxD)
      have hDproper : D ≠ Set.univ := by
        intro hDuniv
        have hcomp : IsCompact (Set.univ : Set Y) := by
          simpa [hDuniv] using hDcomp
        exact (noncompact_univ Y) hcomp
      have hDfront_ne : (frontier D).Nonempty :=
        (nonempty_frontier_iff).mpr ⟨⟨x, hxD⟩, hDproper⟩
      have hfrontD_sub : frontier D ⊆ closure U := by
        simpa [D] using frontier_complementComponent_subset_closure U hxF
      -- `D` meets `V`.
      have hDintV : (D ∩ V).Nonempty := by
        by_contra hno
        have hDsubVc : D ⊆ Vᶜ := by
          intro y hyD
          by_contra hyV
          exact hno ⟨y, hyD, by simpa using hyV⟩
        have hclDsubVc : closure D ⊆ Vᶜ :=
          closure_minimal hDsubVc hVopen.isClosed_compl
        have hfront_empty : frontier D = ∅ := by
          apply Set.eq_empty_of_subset_empty
          intro y hy
          have hyV : y ∈ V := hUV (hfrontD_sub hy)
          exact (hclDsubVc (frontier_subset_closure hy)) hyV
        exact hDfront_ne.ne_empty hfront_empty
      -- `D` meets the exterior of `closure V` because `x ∉ closure V`.
      have hDintYclV : (D ∩ (closure V)ᶜ).Nonempty := by
        refine ⟨x, hxD, ?_⟩
        exact hxclV
      have hDintK : (D ∩ frontier V).Nonempty := by
        by_contra hno
        have hDsub : D ⊆ V ∪ (closure V)ᶜ := by
          intro y hyD
          by_cases hyV : y ∈ V
          · exact Or.inl hyV
          · right
            intro hyclV
            apply hno
            refine ⟨y, hyD, ?_⟩
            rw [hVopen.frontier_eq]
            exact ⟨hyclV, hyV⟩
        have hdisj : Disjoint V (closure V)ᶜ := by
          rw [Set.disjoint_iff_inter_eq_empty]
          apply Set.eq_empty_of_subset_empty
          intro y hy
          exact hy.2 (subset_closure hy.1)
        have hconn : IsPreconnected D := isPreconnected_connectedComponentIn
        have hsub_or := hconn.subset_or_subset hVopen isClosed_closure.isOpen_compl
          hdisj hDsub
        rcases hsub_or with hsubV | hsubVc
        · rcases hDintYclV with ⟨y, hyD, hyVc⟩
          exact hyVc (subset_closure (hsubV hyD))
        · rcases hDintV with ⟨y, hyD, hyV⟩
          exact hsubVc hyD (subset_closure hyV)
      obtain ⟨y, hyD, hyK⟩ := hDintK
      have hymem : y ∈ ⋃ a ∈ t, comp a := ht hyK
      obtain ⟨a, ha_t, hya⟩ := Set.mem_iUnion₂.mp hymem
      obtain ⟨z, hzF, hCdef⟩ := a.2
      have hD_eq : D = comp a := by
        have h1 : D = connectedComponentIn F y := connectedComponentIn_eq hyD
        have hya' : y ∈ connectedComponentIn F z := by
          have hya'' : y ∈ a.1 := hya
          rwa [hCdef] at hya''
        have h2 : comp a = connectedComponentIn F y := by
          change a.1 = connectedComponentIn F y
          rw [hCdef]
          exact connectedComponentIn_eq hya'
        rw [h1, h2]
      have hcomp_a : IsCompact (closure (comp a)) := by
        rw [← hD_eq]
        exact hDcomp
      have haS : a ∈ tS := Finset.mem_filter.mpr ⟨ha_t, hcomp_a⟩
      exact Set.mem_iUnion₂.mpr ⟨a, haS, hD_eq ▸ subset_closure hxD⟩
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hclΩsubK : closure (holeFilledDomain U p₀) ⊆ K :=
    closure_minimal hΩsubK hKclosed
  exact hKcompact.of_isClosed_subset isClosed_closure hclΩsubK

/-- Bundled exhaustion of a surface with Čech splitting on every stage `Ω n`. -/
structure ExhaustionSplittingData (Y : Type uY) [TopologicalSpace Y] (p₀ : Y) where
  Ω : ℕ → Set Y
  isOpen : ∀ n, IsOpen (Ω n)
  isConnected : ∀ n, IsConnected (Ω n)
  isCompact_closure : ∀ n, IsCompact (closure (Ω n))
  mem_zero : p₀ ∈ Ω 0
  closure_subset_succ : ∀ n, closure (Ω n) ⊆ Ω (n + 1)
  iUnion_eq : (⋃ n, Ω n) = Set.univ
  splitting : ∀ n, HasLocallyConstantSplitting.{uY, uι, uG} ↥(Ω n)

end RiemannSurface

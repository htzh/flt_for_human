/-
# Local-to-global cohomological splitting layer

This module starts the cohomological layer for Part 2 of the non-compact
uniformization plan.  It defines the splitting interface
`HasLocallyConstantSplitting`, proves the cover-refinement lemma L1, and proves
the abstract root-gluing lemma L2 using `rootsOfUnity`-valued Čech cocycles.
The exhaustion splitting theorem L3 is still to be proved; see
`UniformizationPart2.md` §1.6 and §2.0.
-/

import Reserve.RiemannSurface.LocallyConstantCech
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.Group.Units

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology
open Set

noncomputable section

namespace RiemannSurface

universe u

/-- Cohomological splitting property for an open domain: every locally constant Čech
1-cocycle on every open cover splits. -/
def HasLocallyConstantSplitting (Ω : Type*) [TopologicalSpace Ω] : Prop :=
  ∀ {ι : Type*} (U : ι → Set Ω), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∀ (G : Type*) [Group G] (c : LocallyConstantCocycle U G),
      ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
        ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
          c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩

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

/-- Every locally constant Čech cocycle on a path-connected, locally
path-connected, simply connected space splits. -/
theorem hasLocallyConstantSplitting_of_simplyConnected
    {Ω : Type*} [TopologicalSpace Ω] [PathConnectedSpace Ω]
    [LocallyPathConnectedSpace Ω] [SimplyConnectedSpace Ω] :
    HasLocallyConstantSplitting Ω := by
  intro ι U hUopen hUcover G hG c
  exact LocallyConstantCocycle.exists_splitting hUopen hUcover c

universe uΩ uι uG

/-- Eliminate `HasLocallyConstantSplitting` on a specific open cover and cocycle. -/
theorem exists_splitting_of_hasLocallyConstantSplitting
    {Ω : Type uΩ} [TopologicalSpace Ω] {ι : Type uι} {U : ι → Set Ω}
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (h : HasLocallyConstantSplitting.{uΩ, uι, uG} Ω)
    {G : Type uG} [Group G] (c : LocallyConstantCocycle U G) :
    ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
      ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
        c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ :=
  h U hUopen hUcover G c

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
      ∀ i (x : Ω) (hx : x ∈ U i),
        ∃ ζ : rootsOfUnity n ℂ,
          H x = h i ⟨x, hx⟩ * (((ζ : ℂˣ) : ℂ)⁻¹) := by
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
  obtain ⟨a, _, ha_split⟩ := hsplit U hUopen hUcover ↥(rootsOfUnity n ℂ) c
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
  refine ⟨H, hH_pow, ?_⟩
  intro i x hi
  exact ⟨a i ⟨x, hi⟩, hH_formula i x hi⟩

end RiemannSurface

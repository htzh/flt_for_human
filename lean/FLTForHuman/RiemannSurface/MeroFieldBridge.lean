/-
# The comparison between the surface and the place space of its meromorphic field

This module extends `Reserve.RiemannSurface.MeroField` with the analytic-topological
bridge between a compact connected Riemann surface `X` and the place space
`AlgebraicCurve.Place ℂ (MeroField X)`.

The main new analytic fact is that the analytic order `orderAt P` and the algebraic
place order `(placeAt P).ord` agree up to a *positive integer ramification index*
`ramificationIndex P`; combining this with the analytic dimension formula for the
sections of `O_X(kP)` and the algebraic Riemann--Roch bound `ell(nP) ≤ n+1` forces
every ramification index to be one.  Consequently:

* `orderAtInt_eq_placeAt_ord` gives the exact order dictionary;
* `placeAt_evalAt_eq_evalAtPoint` identifies the place evaluation with analytic
  evaluation for functions regular at the point;
* `toPlace_homeomorph` is the homeomorphism `X ≃ₜ Place ℂ (MeroField X)`;
* `toPlace_analyticAt_chart` and `placeAt_chart_analyticAt_inv` record the chart
  compatibility (the comparison is biholomorphic).

Everything here is axiom-clean: no `sorry`, `admit`, new axiom, `opaque`, `unsafe`,
`implemented_by`, or `native_decide`.
-/
module

public import FLTForHuman.RiemannSurface.MeroField
public import FLTForHuman.AlgebraicCurve.Genus.Index

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter
open RiemannSurface.AnalyticOD
open AlgebraicCurve

namespace RiemannSurface.MeroField

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ## Ramification indices and the exact order dictionary -/

section OrderDictionary

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- A chosen irreducible uniformizer of the valuation ring at `P`.  Its place order is `1`. -/
noncomputable def chosenIrreducible (P : X) : (placeAt P).toValuationSubring :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible (placeAt P).toValuationSubring)

lemma chosenIrreducible_irreducible (P : X) :
    Irreducible (chosenIrreducible P) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible (placeAt P).toValuationSubring)

/-- The chosen uniformizer as an element of the meromorphic function field. -/
noncomputable abbrev uniformizer (P : X) : MeroField X :=
  ((chosenIrreducible P : (placeAt P).toValuationSubring) : MeroField X)

lemma uniformizer_ne_zero (P : X) : uniformizer P ≠ 0 := by
  intro hzero
  have h := (chosenIrreducible_irreducible P).ne_zero
  apply h
  apply Subtype.ext
  simpa [uniformizer] using hzero

lemma placeAt_ord_uniformizer (P : X) : (placeAt P).ord (uniformizer P) = 1 :=
  (placeAt P).ord_coe_irreducible (chosenIrreducible_irreducible P)

/-- Analytic order of the chosen uniformizer.  It is strictly positive. -/
lemma orderAt_uniformizer_pos (P : X) :
    (0 : WithTop ℤ) < orderAt P (uniformizer P) := by
  have hne : uniformizer P ≠ 0 := uniformizer_ne_zero P
  have hnonneg : (0 : WithTop ℤ) ≤ orderAt P (uniformizer P) := by
    rw [← placeAt_mem_iff P (uniformizer P)]
    exact (chosenIrreducible P).2
  have hnotzero : orderAt P (uniformizer P) ≠ 0 := by
    intro h0
    have hinv : orderAt P (uniformizer P)⁻¹ = 0 := by
      simp [orderAt_inv, h0]
    have hplace : (placeAt P).ord (uniformizer P)⁻¹ < 0 := by
      rw [Place.ord_inv, placeAt_ord_uniformizer]
      norm_num
    have hneg : orderAt P (uniformizer P)⁻¹ < 0 :=
      (placeAt_ord_neg_iff P (uniformizer P)⁻¹).mp hplace
    rw [hinv] at hneg
    exact lt_irrefl _ hneg
  exact lt_of_le_of_ne hnonneg (Ne.symm hnotzero)

/-- The integer analytic order of the chosen uniformizer. -/
lemma orderAtInt_uniformizer_pos (P : X) :
    0 < orderAtInt P (uniformizer P) := by
  have hne := orderAt_ne_top_of_ne_zero P (uniformizer_ne_zero P)
  have hcoe : (orderAtInt P (uniformizer P) : WithTop ℤ) =
      orderAt P (uniformizer P) := orderAtInt_coe P _ hne
  have hpos : (0 : WithTop ℤ) < (orderAtInt P (uniformizer P) : WithTop ℤ) := by
    rw [hcoe]
    exact orderAt_uniformizer_pos P
  exact WithTop.coe_lt_coe.mp hpos

/-- The ramification index at `P`: the analytic order of a place-uniformizer. -/
noncomputable def ramificationIndex (P : X) : ℕ :=
  (orderAtInt P (uniformizer P)).toNat

lemma ramificationIndex_pos (P : X) : 0 < ramificationIndex P := by
  have h := orderAtInt_uniformizer_pos P
  have hcast : (ramificationIndex P : ℤ) = orderAtInt P (uniformizer P) := by
    unfold ramificationIndex
    exact Int.toNat_of_nonneg (le_of_lt h)
  have : (0 : ℤ) < (ramificationIndex P : ℤ) := by rw [hcast]; exact h
  exact_mod_cast this

lemma ramificationIndex_eq_orderAtInt_uniformizer (P : X) :
    orderAtInt P (uniformizer P) = (ramificationIndex P : ℤ) := by
  unfold ramificationIndex
  exact (Int.toNat_of_nonneg (le_of_lt (orderAtInt_uniformizer_pos P))).symm

/-- The analytic order of a unit of the place valuation ring is zero. -/
lemma orderAtInt_unit_eq_zero (P : X)
    (u : (placeAt P).toValuationSubringˣ) :
    orderAtInt P ((u : (placeAt P).toValuationSubring) : MeroField X) = 0 := by
  let a : MeroField X := ((u : (placeAt P).toValuationSubring) : MeroField X)
  have ha_mem : a ∈ (placeAt P).toValuationSubring := (u : (placeAt P).toValuationSubring).2
  set uinv : (placeAt P).toValuationSubringˣ := u⁻¹
  let b : MeroField X := ((uinv : (placeAt P).toValuationSubring) : MeroField X)
  have hb_mem : b ∈ (placeAt P).toValuationSubring := (uinv : (placeAt P).toValuationSubring).2
  have hb_eq : b = a⁻¹ := by
    have h1 : a * b = 1 := by
      have hu : (u : (placeAt P).toValuationSubring) *
          (uinv : (placeAt P).toValuationSubring) = 1 := by
        rw [show uinv = u⁻¹ from rfl]
        exact Units.mul_inv u
      have h2 := congrArg (fun x : (placeAt P).toValuationSubring => (x : MeroField X)) hu
      exact h2
    exact eq_inv_of_mul_eq_one_right h1
  have ha_ne : a ≠ 0 := by
    intro h0
    have hu0 : (u : (placeAt P).toValuationSubring) = 0 := by
      apply Subtype.ext
      simpa [a] using h0
    exact u.ne_zero hu0
  have h1 : 0 ≤ orderAtInt P a := by
    apply WithTop.coe_le_coe.mp
    rw [orderAtInt_coe P a (orderAt_ne_top_of_ne_zero P ha_ne)]
    exact (placeAt_mem_iff P a).mp ha_mem
  have h2 : 0 ≤ orderAtInt P a⁻¹ := by
    apply WithTop.coe_le_coe.mp
    rw [orderAtInt_coe P a⁻¹ (orderAt_ne_top_of_ne_zero P (inv_ne_zero ha_ne))]
    have hb_mem' : a⁻¹ ∈ (placeAt P).toValuationSubring := by rw [← hb_eq]; exact hb_mem
    exact (placeAt_mem_iff P a⁻¹).mp hb_mem'
  have h3 : orderAtInt P a⁻¹ = -orderAtInt P a := orderAtInt_inv P ha_ne
  have : 0 ≤ -orderAtInt P a := by rw [← h3]; exact h2
  show orderAtInt P a = 0
  omega

/-- Integer orders of integer powers of a nonzero element. -/
lemma orderAtInt_zpow (P : X) {x : MeroField X} (hx : x ≠ 0) (k : ℤ) :
    orderAtInt P (x ^ k) = k * orderAtInt P x := by
  cases k with
  | ofNat n =>
      simpa [Int.ofNat_eq_natCast, zpow_natCast] using orderAtInt_pow P hx n
  | negSucc n =>
      have hk : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [hk, zpow_neg, zpow_natCast,
        orderAtInt_inv P (pow_ne_zero (n + 1) hx), orderAtInt_pow P hx (n + 1)]
      push_cast
      ring

/-- Integer form of the exact order dictionary:
`orderAtInt P f = ramificationIndex P * (placeAt P).ord f` for nonzero `f`. -/
lemma orderAtInt_eq_ramificationIndex_mul_ord (P : X) {f : MeroField X} (hf : f ≠ 0) :
    orderAtInt P f = (ramificationIndex P : ℤ) * (placeAt P).ord f := by
  classical
  let v := placeAt P
  let π : v.toValuationSubring := chosenIrreducible P
  have hπ : Irreducible π := chosenIrreducible_irreducible P
  have hπcoeq : ((π : v.toValuationSubring) : MeroField X) = uniformizer P := rfl
  have hπ0 : ((π : v.toValuationSubring) : MeroField X) ≠ 0 := by
    simpa [hπcoeq] using uniformizer_ne_zero P
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  let uF : MeroField X := ((u : v.toValuationSubring) : MeroField X)
  have huF_ne : uF ≠ 0 := by
    intro h0
    have hmem : uF ∈ v.toValuationSubring := (u : v.toValuationSubring).2
    have hu_ne : (u : v.toValuationSubring) ≠ 0 := u.ne_zero
    apply hu_ne
    apply Subtype.ext
    simpa [uF] using h0
  have hπpow_ne : (((π : v.toValuationSubring) : MeroField X) ^ (v.ord f)) ≠ 0 :=
    zpow_ne_zero _ hπ0
  let πF : MeroField X := ((π : v.toValuationSubring) : MeroField X)
  let k : ℤ := v.ord f
  have hf_eq : f = uF * (πF ^ k) := by
    simpa [uF, πF, k, hπcoeq] using hu
  have hπint : orderAtInt P πF = (ramificationIndex P : ℤ) := by
    change orderAtInt P (uniformizer P) = (ramificationIndex P : ℤ)
    exact ramificationIndex_eq_orderAtInt_uniformizer P
  calc
    orderAtInt P f = orderAtInt P (uF * (πF ^ k)) := by rw [hf_eq]
    _ = orderAtInt P uF + orderAtInt P (πF ^ k) :=
      orderAtInt_mul P huF_ne (zpow_ne_zero k (by simpa [πF] using hπ0))
    _ = 0 + k * orderAtInt P πF := by
      rw [orderAtInt_unit_eq_zero P u, orderAtInt_zpow P (by simpa [πF] using hπ0) k]
    _ = (ramificationIndex P : ℤ) * (placeAt P).ord f := by
      rw [hπint, zero_add]
      have hk : (placeAt P).ord f = k := rfl
      rw [hk]
      ring

/-- `WithTop` form of the exact order dictionary for nonzero elements. -/
lemma orderAt_eq_ramificationIndex_mul_ord (P : X) {f : MeroField X} (hf : f ≠ 0) :
    orderAt P f = (((ramificationIndex P : ℤ) * (placeAt P).ord f : ℤ) : WithTop ℤ) := by
  have hne := orderAt_ne_top_of_ne_zero P hf
  rw [← orderAtInt_coe P f hne]
  rw [orderAtInt_eq_ramificationIndex_mul_ord P hf]


/-- A meromorphic function of nonnegative analytic order has an analytic extension across
the chart centre (local copy of the helper in `MeroField.lean`). -/
private lemma exists_analytic_extension_bridge (P : X) (f : MeroFun X)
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

lemma evalAtPoint_zero (P : X) : evalAtPoint P (0 : MeroField X) = 0 := by
  have h := evalAtPoint_const (X := X) P 0
  simpa [const_zero] using h

/-- If `f` is regular at `P`, then `f - f(P)` has strictly positive analytic order at `P`;
the zero function is included (`orderAt P 0 = ⊤`). -/
lemma orderAt_sub_const_pos (P : X) {f : MeroField X}
    (hf : (0 : WithTop ℤ) ≤ orderAt P f) :
    (0 : WithTop ℤ) < orderAt P (f - const (evalAtPoint P f)) := by
  classical
  let m : MeroFun X := Quotient.out f
  have hmk : mk X m = f := Quotient.out_eq f
  have h0 : (0 : WithTop ℤ) ≤ analyticOrd m.toFun P := by
    have h := hf
    rw [← hmk, orderAt_mk P m] at h
    exact h
  obtain ⟨G, hGAn, hGev⟩ := exists_analytic_extension_bridge P m h0
  let c : ℂ := evalAtPoint P f
  have hc_eq : c = G (ctr P) := by
    have h1 : c = evalAtRep P m := by
      change evalAtPoint P f = evalAtRep P m
      rw [← hmk]
      rfl
    rw [h1]
    exact evalAtRep_eq_of_eventuallyEq_analytic P m hGAn hGev
  let cst : MeroFun X := MeroFun.const c
  let hM : MeroFun X := MeroFun.addFun m (MeroFun.negFun cst)
  have hmk_sub : mk X hM = f - const c := by
    have hconst : (const (X := X) c) = mk X cst := rfl
    rw [hconst, ← hmk]
    change mk X (MeroFun.addFun m (MeroFun.negFun cst)) = mk X m - mk X cst
    rw [sub_eq_add_neg, mk_add, mk_neg]
  let H : ℂ → ℂ := fun z => G z - c
  have hHAn : AnalyticAt ℂ H (ctr P) := hGAn.sub analyticAt_const
  have hHval : H (ctr P) = 0 := by
    simp [H, hc_eq]
  have hHmer : MeromorphicAt H (ctr P) := hHAn.meromorphicAt
  have hHtend : Tendsto H (𝓝[≠] (ctr P)) (𝓝 0) := by
    have ht := hHAn.continuousAt.tendsto
    rw [hHval] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hHpos : (0 : WithTop ℤ) < meromorphicOrderAt H (ctr P) := by
    have h := (tendsto_zero_iff_meromorphicOrderAt_pos hHmer).mp hHtend
    exact h
  have hev : rd hM.toFun P =ᶠ[𝓝[≠] (ctr P)] H := by
    filter_upwards [hGev] with z hz
    simp only [rd, hM, MeroFun.addFun, MeroFun.negFun, cst, MeroFun.const, Pi.add_apply,
      Pi.neg_apply, hz, H]
    ring
  have hord : orderAt P (mk X hM) = meromorphicOrderAt H (ctr P) := by
    rw [orderAt_mk P hM]
    unfold analyticOrd
    exact meromorphicOrderAt_congr hev
  rw [← hmk_sub, hord]
  exact hHpos

/-- **Value dictionary.**  At a point where `f` is regular, the evaluation of `f` at the
place `placeAt P` agrees with its analytic value. -/
lemma placeAt_evalAt_eq_evalAtPoint (P : X) {f : MeroField X}
    (hf : (0 : WithTop ℤ) ≤ orderAt P f) :
    (placeAt P).evalAt f = evalAtPoint P f := by
  classical
  let c : ℂ := evalAtPoint P f
  let h : MeroField X := f - const c
  have hpos : (0 : WithTop ℤ) < orderAt P h := orderAt_sub_const_pos P hf
  have hnonneg : (0 : WithTop ℤ) ≤ orderAt P h := le_of_lt hpos
  have h_eval_zero : (placeAt P).evalAt h = 0 := by
    by_cases hh0 : h = 0
    · rw [hh0, Place.evalAt_zero]
    · have hne_top : orderAt P h ≠ ⊤ := orderAt_ne_top_of_ne_zero P hh0
      have hint_pos : 0 < orderAtInt P h := by
        have hcoe := orderAtInt_coe P h hne_top
        have hlt : (0 : WithTop ℤ) < (orderAtInt P h : WithTop ℤ) := by
          rw [hcoe]; exact hpos
        exact WithTop.coe_lt_coe.mp hlt
      have hint_neg : orderAtInt P h⁻¹ < 0 := by
        rw [orderAtInt_inv P hh0]
        omega
      have hinv_ne_top : orderAt P h⁻¹ ≠ ⊤ :=
        orderAt_ne_top_of_ne_zero P (inv_ne_zero hh0)
      have hneg : orderAt P h⁻¹ < 0 := by
        rw [← orderAtInt_coe P h⁻¹ hinv_ne_top]
        exact WithTop.coe_lt_coe.mpr hint_neg
      have hplace_neg : (placeAt P).ord h⁻¹ < 0 :=
        (placeAt_ord_neg_iff P h⁻¹).mpr hneg
      have hplace_pos : 0 < (placeAt P).ord h := by
        have hinv := (placeAt P).ord_inv h
        rw [hinv] at hplace_neg
        omega
      exact Place.evalAt_eq_zero_of_ord_pos (placeAt P) hh0 hplace_pos
  have hrat : (placeAt P).IsRational := Place.isRational_of_isCurveOver (placeAt P)
  have hf_mem : f ∈ (placeAt P).toValuationSubring := (placeAt_mem_iff P f).mpr hf
  have hsub := (placeAt P).evalAt_sub_algebraMap hrat hf_mem c
  have h_eq : f - algebraMap ℂ (MeroField X) c = h := by
    rw [algebraMap_apply]
  rw [h_eq, h_eval_zero] at hsub
  have : (placeAt P).evalAt f = c := sub_eq_zero.mp hsub.symm
  exact this

end OrderDictionary


/-! ## A quantitative lower bound for the analytic `H⁰(O_X(kP))` -/

section LinearDimensionBound

open RiemannSurface.Sheaf
open RiemannSurface.SixTerm
open RiemannSurface.CechBound

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- For every point `P` there is a constant `C` such that
`dim O_X(kP) ≥ k - C` for every `k`.  This is the quantitative form of the dimension
formula extracted from the proof of the one-point Riemann existence theorem. -/
private lemma finrank_ODSection_nsmul_pointDivisor_ge (P : X) :
    ∃ C : ℕ, ∀ k : ℕ,
      (k : ℤ) ≤ (Module.finrank ℂ (ODSection (k • pointDivisor P) (⊤ : Opens X)) : ℤ)
        + (C : ℤ) := by
  classical
  let Sset : Finset X := {P}
  obtain ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, hinner⟩ :=
    exists_isolating (X := X) Sset
  let 𝒰 : FiniteCover X := 𝒟.innerFiniteCover
  let P' : Sset := ⟨P, by simp [Sset]⟩
  let i0 : Fin 𝒟.n := idx P'
  have hi0_mem : P ∈ (𝒰.U i0 : Set X) := by
    change P ∈ (𝒟.innerDisk i0 : Set X)
    have hc : 𝒟.center i0 = P := hcenter P'
    rw [← hc]
    exact 𝒟.center_mem_innerDisk i0
  have hother : ∀ i : Fin 𝒰.n, i ≠ i0 → P ∉ (𝒰.U i : Set X) := by
    intro i hi hPmem
    by_cases hir : i ∈ Set.range idx
    · rcases hir with ⟨Q, rfl⟩
      have hQval : (Q : X) = P := by
        have hQmem : (Q : X) ∈ ({P} : Finset X) := Q.2
        exact Finset.mem_singleton.mp hQmem
      have hQP : Q = P' := Subtype.ext hQval
      subst hQP
      exact hi rfl
    · have hPouter : P ∈ (𝒟.U i : Set X) := 𝒟.inner_subset_outer i hPmem
      exact hnonimage i hir P' (by simpa using hPouter)
  have hZero : Subsingleton (CechH1 (skyscraperSheaf (X := X) P) 𝒰) :=
    cechH1_skyscraper_subsingleton_of_unique (X := X) P 𝒰 i0 hi0_mem hother
  have hSes_k : ∀ k : ℕ, RiemannSurface.SixTerm.ShortExactOnCover 𝒰
      (divisorInclHom (k • pointDivisor P) P)
      (principalPartHom (k • pointDivisor P) P) := by
    intro k
    refine shortExactOnCover_of_isolating (k • pointDivisor P) P 𝒟 Sset (by simp [Sset])
      idx hidx hcenter hUdisj hnonimage ?_
    intro Q hQ
    by_contra hneS
    have hne : Q ≠ P := by
      intro hQP
      exact hneS (by simp [Sset, hQP])
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
    apply hQ
    rw [Finsupp.add_apply, Finsupp.smul_apply, pointDivisor_apply_of_ne hne,
      smul_zero]
    simp
  have hfin : ∀ k : ℕ,
      FiniteDimensional ℂ (CechH1 (analyticODSheaf (k • pointDivisor P)) 𝒰) ∧
      FiniteDimensional ℂ (CechH0 (analyticODSheaf (k • pointDivisor P)) 𝒰) := by
    intro k
    induction k with
    | zero =>
      constructor
      · have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
        rw [hzero]
        exact finiteDimensional_cechH1_ODZero (X := X) 𝒟
      · have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
        rw [hzero]
        haveI := finiteDimensional_ODSection_top_zero (X := X)
        exact finiteDimensional_cechH0_of_ODSection_top (X := X) 0 𝒰
    | succ k ih =>
      constructor
      · haveI hH1k := ih.1
        have h := finiteDimensional_cechH1_add_point (X := X)
          (k • pointDivisor P) P 𝒰 (hSes_k k) hZero
        have hsucc : (k + 1) • pointDivisor P =
            k • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ k (pointDivisor P)
        rw [hsucc]
        exact h
      · haveI hH0k := ih.2
        haveI hH0topk : FiniteDimensional ℂ
            (ODSection (k • pointDivisor P) (⊤ : Opens X)) :=
          finiteDimensional_ODSection_top_of_cechH0 (X := X)
            (k • pointDivisor P) 𝒰
        have htop := finiteDimensional_ODSection_top_add_point (X := X)
          (k • pointDivisor P) P
        have hsucc : (k + 1) • pointDivisor P =
            k • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ k (pointDivisor P)
        rw [hsucc]
        haveI := htop
        exact finiteDimensional_cechH0_of_ODSection_top (X := X)
          (k • pointDivisor P + pointDivisor P) 𝒰
  let l : ℕ → ℕ := fun k =>
    Module.finrank ℂ (CechH0 (analyticODSheaf (k • pointDivisor P)) 𝒰)
  let hh : ℕ → ℕ := fun k =>
    Module.finrank ℂ (CechH1 (analyticODSheaf (k • pointDivisor P)) 𝒰)
  have hl0 : l 0 = 1 := by
    dsimp [l]
    have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
    rw [hzero]
    exact finrank_cechH0_ODZero (X := X) (𝒰 := 𝒰)
  have hformula : ∀ n : ℕ,
      (l n : ℤ) = 1 + (n : ℤ) - (hh 0 : ℤ) + (hh n : ℤ) := by
    intro n
    induction n with
    | zero => rw [hl0]; ring
    | succ n ih =>
      haveI hH0source : FiniteDimensional ℂ
          (CechH0 (analyticODSheaf (n • pointDivisor P)) 𝒰) := (hfin n).2
      haveI hH1source : FiniteDimensional ℂ
          (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) := (hfin n).1
      haveI hH0target : FiniteDimensional ℂ
          (CechH0 (skyscraperSheaf (X := X) P) 𝒰) :=
        finiteDimensional_cechH0_skyscraper (X := X) (𝒰 := 𝒰) P
      haveI hH0middle : FiniteDimensional ℂ
          (CechH0 (analyticODSheaf (n • pointDivisor P + pointDivisor P)) 𝒰) := by
        have hsucc : (n + 1) • pointDivisor P =
            n • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ n (pointDivisor P)
        rw [← hsucc]
        exact (hfin (n + 1)).2
      haveI hH1middle : FiniteDimensional ℂ
          (CechH1 (analyticODSheaf (n • pointDivisor P + pointDivisor P)) 𝒰) := by
        have hsucc : (n + 1) • pointDivisor P =
            n • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ n (pointDivisor P)
        rw [← hsucc]
        exact (hfin (n + 1)).1
      have he := RiemannSurface.EulerCharacteristic.eulerStep_of_shortExact
        (𝒱 := 𝒰)
        (ℱ' := analyticODSheaf (n • pointDivisor P))
        (ℱ := analyticODSheaf (n • pointDivisor P + pointDivisor P))
        (ℱ'' := skyscraperSheaf (X := X) P)
        (ι := divisorInclHom (n • pointDivisor P) P)
        (π := principalPartHom (n • pointDivisor P) P)
        (hSes_k n) hZero
      have hnsucc : n • pointDivisor P + pointDivisor P =
          (n + 1) • pointDivisor P :=
        (AddMonoid.nsmul_succ n (pointDivisor P)).symm
      have hsk : (Module.finrank ℂ (CechH0 (skyscraperSheaf (X := X) P) 𝒰) : ℤ) = 1 := by
        rw [finrank_cechH0_skyscraper (X := X) (𝒰 := 𝒰) P]
        simp
      rw [hnsucc] at he
      rw [hsk] at he
      have he' : (l (n + 1) : ℤ) - (l n : ℤ) + (hh n : ℤ) - (hh (n + 1) : ℤ) = 1 := by
        simpa [l, hh] using he
      have ih' : (l n : ℤ) = 1 + (n : ℤ) - (hh 0 : ℤ) + (hh n : ℤ) := ih
      omega
  refine ⟨hh 0, fun k => ?_⟩
  have hfk := hformula k
  have hhk : (0 : ℤ) ≤ (hh k : ℤ) := Nat.cast_nonneg _
  have hl_eq : (l k : ℤ) =
      (Module.finrank ℂ (ODSection (k • pointDivisor P) (⊤ : Opens X)) : ℤ) := by
    dsimp [l]
    have h := (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv
      (ℱ := analyticODSheaf (k • pointDivisor P)) 𝒰).finrank_eq
    exact_mod_cast h
  omega

end LinearDimensionBound


/-! ## The linear map from analytic sections to the function field -/

section SectionClassLinear

open RiemannSurface.Sheaf

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- `sectionClass` is additive. -/
lemma sectionClass_add (D : AnalyticDivisor X) (s t : ODSection D (⊤ : Opens X)) :
    sectionClass D (s + t) = sectionClass D s + sectionClass D t := by
  apply mk_eq_of_germEq
  intro P
  filter_upwards with z
  change (s + t).total ((φ P).symm z) =
    s.total ((φ P).symm z) + t.total ((φ P).symm z)
  rw [ODSection.total_add]

/-- `sectionClass` is complex-linear in the scalar. -/
lemma sectionClass_smul (D : AnalyticDivisor X) (c : ℂ) (s : ODSection D (⊤ : Opens X)) :
    sectionClass D (c • s) = c • sectionClass D s := by
  apply mk_eq_of_germEq
  intro P
  filter_upwards with z
  change (c • s).total ((φ P).symm z) = c * s.total ((φ P).symm z)
  rw [ODSection.total_smul]

lemma sectionClass_zero (D : AnalyticDivisor X) :
    sectionClass D (0 : ODSection D (⊤ : Opens X)) = 0 := by
  apply mk_eq_of_germEq
  intro P
  filter_upwards with z
  change (0 : ODSection D (⊤ : Opens X)).total ((φ P).symm z) = 0
  rw [ODSection.total_zero]
  rfl

lemma sectionClass_eq_zero_iff (D : AnalyticDivisor X) (s : ODSection D (⊤ : Opens X)) :
    sectionClass D s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have hg : MeroFun.GermEq (sectionMeroFun D s) MeroFun.zeroFun :=
      germEq_of_mk_eq h
    apply ODSection.ext
    apply Subtype.ext
    funext x
    let P : X := x
    have hP : P ∈ (punctured D (⊤ : Opens X) : Set X) := x.2
    have hAn : AnalyticAt ℂ (holoRead (punctured D (⊤ : Opens X)) P s.toHolo) (ctr P) :=
      analyticAt_holoRead P s.toHolo hP
    have hev : holoRead (punctured D (⊤ : Opens X)) P s.toHolo
        =ᶠ[𝓝[≠] (ctr P)] (0 : ℂ → ℂ) := by
      filter_upwards [hg P] with z hz
      change s.total ((φ P).symm z) = (0 : ℂ)
      simpa [rd, sectionMeroFun, MeroFun.zeroFun, MeroFun.const] using hz
    have hvalzero : holoRead (punctured D (⊤ : Opens X)) P s.toHolo (ctr P) = 0 := by
      have hconst : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) (ctr P) := analyticAt_const
      have h := analyticAt_value_eq_of_eventuallyEq_nhdsNE hAn hconst hev
      simpa using h
    have hval : holoRead (punctured D (⊤ : Opens X)) P s.toHolo (ctr P) =
        s.toHolo.1 x := by
      unfold holoRead
      rw [show (extChartAt 𝓘(ℂ) P).symm (ctr P) = P by
        unfold ctr
        rw [extChartAt_to_inv]]
      rw [extendByZero_apply_of_mem hP]
    show s.toHolo.1 x = 0
    rw [← hval, hvalzero]
  · intro h
    rw [h]
    exact sectionClass_zero D

end SectionClassLinear


section RamificationTrivial

open RiemannSurface.Sheaf

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- Global sections of `O_X(kP)` are finite-dimensional. -/
lemma finiteDimensional_ODSection_top_nsmul_pointDivisor (P : X) (k : ℕ) :
    FiniteDimensional ℂ (ODSection (k • pointDivisor P) (⊤ : Opens X)) := by
  induction k with
  | zero =>
      have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
      rw [hzero]
      exact finiteDimensional_ODSection_top_zero
  | succ k ih =>
      haveI := ih
      have hsucc : (k + 1) • pointDivisor P =
          k • pointDivisor P + pointDivisor P :=
        AddMonoid.nsmul_succ k (pointDivisor P)
      rw [hsucc]
      exact finiteDimensional_ODSection_top_add_point (X := X)
        (k • pointDivisor P) P

/-- A global `O_X(D)` section whose meromorphic function is algebraically in
`L(D_alg)`.  For `D = (m*n)P` with `m = ramificationIndex P`, the analytic bound at `P`
is `-m*n`, which is the algebraic bound `ord_{placeAt P} ≥ -n`; away from `P` both bounds
are `0`. -/
lemma sectionClass_mem_riemannRochSpace (P : X) (n : ℕ)
    (s : ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X)) :
    sectionClass ((ramificationIndex P * n) • pointDivisor P) s ∈
      riemannRochSpace (n • Finsupp.single (placeAt P) (1 : ℤ)) := by
  classical
  let D : AnalyticDivisor X := (ramificationIndex P * n) • pointDivisor P
  let Da : Divisor ℂ (MeroField X) := n • Finsupp.single (placeAt P) (1 : ℤ)
  let f : MeroField X := sectionClass D s
  rw [mem_riemannRochSpace_iff]
  intro w
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  right
  obtain ⟨Q, hQ⟩ := toPlace_surjective (X := X) w
  have hQ' : placeAt Q = w := hQ
  subst w
  have htot_ne : s.total ≠ 0 := by
    intro htot
    apply hf0
    have hs0 : s = 0 := by
      apply ODSection.ext
      apply Subtype.ext
      funext x
      have hx : (x : X) ∈ (punctured D (⊤ : Opens X) : Set X) := x.2
      have h := congrFun htot (x : X)
      rw [ODSection.total_apply_of_mem s hx] at h
      change s.toHolo.1 x = (0 : ODSection D (⊤ : Opens X)).toHolo.1 x
      simpa using h
    change sectionClass D s = 0
    rw [hs0]
    exact sectionClass_zero D
  have hbound := (s.bound).resolve_left htot_ne
  have hord_eq : ∀ R : X,
      orderAt R f = analyticOrd (sectionTotalOf D (⊤ : Opens X) s.toHolo) R := by
    intro R
    change orderAt R (mk X (sectionMeroFun D s)) =
      analyticOrd (sectionTotalOf D (⊤ : Opens X) s.toHolo) R
    rw [orderAt_mk]
    rfl
  have hord_bound : ∀ R : X, -(D R : ℤ) ≤ orderAtInt R f := by
    intro R
    have hb := hbound R trivial
    change ((-(D R) : ℤ) : WithTop ℤ) ≤
      analyticOrd (sectionTotalOf D (⊤ : Opens X) s.toHolo) R at hb
    have hb' : ((-(D R) : ℤ) : WithTop ℤ) ≤ (orderAtInt R f : WithTop ℤ) := by
      have hcoe := orderAtInt_coe R f (orderAt_ne_top_of_ne_zero R hf0)
      rw [hcoe, hord_eq R]
      exact hb
    exact WithTop.coe_le_coe.mp hb'
  by_cases hQP : Q = P
  · subst Q
    change -Da (placeAt P) ≤ (placeAt P).ord f
    have hDval : D P = ((ramificationIndex P * n : ℕ) : ℤ) := by
      simp [D, Finsupp.smul_apply, pointDivisor_self]
    have hboundP := hord_bound P
    rw [hDval] at hboundP
    have hrel := orderAtInt_eq_ramificationIndex_mul_ord P hf0
    have hmn_cast : ((ramificationIndex P * n : ℕ) : ℤ) =
        (ramificationIndex P : ℤ) * (n : ℤ) := by push_cast; ring
    have hmul : (ramificationIndex P : ℤ) * (-(n : ℤ)) ≤
        (ramificationIndex P : ℤ) * (placeAt P).ord f := by
      rw [← hrel]
      have h' : -((ramificationIndex P : ℤ) * (n : ℤ)) ≤ orderAtInt P f := by
        simpa [hmn_cast] using hboundP
      have h'' : (ramificationIndex P : ℤ) * (-(n : ℤ)) = -((ramificationIndex P : ℤ) * (n : ℤ)) := by ring
      rwa [h'']
    have hmpos : (0 : ℤ) < (ramificationIndex P : ℤ) := by
      exact_mod_cast ramificationIndex_pos P
    have htarget : -(n : ℤ) ≤ (placeAt P).ord f :=
      le_of_mul_le_mul_left hmul hmpos
    have hDa : Da (placeAt P) = (n : ℤ) := by
      simp [Da, Finsupp.smul_apply, Finsupp.single_eq_same]
    rw [hDa]
    exact htarget
  · change -Da (placeAt Q) ≤ (placeAt Q).ord f
    have hwne : placeAt Q ≠ placeAt P := by
      intro h
      exact hQP (toPlace_injective (X := X) h)
    have hDval : D Q = 0 := by
      simp [D, Finsupp.smul_apply, pointDivisor_apply_of_ne hQP]
    have hboundQ := hord_bound Q
    rw [hDval] at hboundQ
    have hnonneg : (0 : ℤ) ≤ orderAtInt Q f := by simpa using hboundQ
    have hrel := orderAtInt_eq_ramificationIndex_mul_ord Q hf0
    have hprod : (0 : ℤ) ≤ (ramificationIndex Q : ℤ) * (placeAt Q).ord f := by
      rw [← hrel]
      exact hnonneg
    have hmpos : (0 : ℤ) < (ramificationIndex Q : ℤ) := by
      exact_mod_cast ramificationIndex_pos Q
    have hzero : (ramificationIndex Q : ℤ) * (0 : ℤ) ≤
        (ramificationIndex Q : ℤ) * (placeAt Q).ord f := by
      simpa using hprod
    have htarget : (0 : ℤ) ≤ (placeAt Q).ord f :=
      le_of_mul_le_mul_left hzero hmpos
    have hDa : Da (placeAt Q) = 0 := by
      simp [Da, Finsupp.smul_apply, hwne]
    rw [hDa]
    exact htarget

/-- The complex-linear map from analytic sections of `O_X(m n P)` (with
`m = ramificationIndex P`) into the algebraic Riemann--Roch space `L(n · placeAt P)`. -/
noncomputable def sectionClassLinearMap (P : X) (n : ℕ) :
    ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X) →ₗ[ℂ]
      riemannRochSpace (n • Finsupp.single (placeAt P) (1 : ℤ)) where
  toFun s := ⟨sectionClass ((ramificationIndex P * n) • pointDivisor P) s,
    sectionClass_mem_riemannRochSpace P n s⟩
  map_add' s t := by
    apply Subtype.ext
    exact sectionClass_add _ s t
  map_smul' c s := by
    apply Subtype.ext
    exact sectionClass_smul _ c s

lemma sectionClassLinearMap_injective (P : X) (n : ℕ) :
    Function.Injective (sectionClassLinearMap P n) := by
  intro s t hst
  have hzero_phi : sectionClassLinearMap P n (s - t) = 0 := by
    rw [map_sub, hst, sub_self]
  have hsub : sectionClass ((ramificationIndex P * n) • pointDivisor P) (s - t) = 0 :=
    congrArg Subtype.val hzero_phi
  have hs : s - t = 0 := (sectionClass_eq_zero_iff _ (s - t)).mp hsub
  exact sub_eq_zero.mp hs

/-- **Upper bound on analytic sections from algebraic Riemann--Roch.** -/
lemma finrank_ODSection_ramification_mul_le (P : X) (n : ℕ) :
    Module.finrank ℂ
        (ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X)) ≤ n + 1 := by
  classical
  let Da : Divisor ℂ (MeroField X) := n • Finsupp.single (placeAt P) (1 : ℤ)
  haveI hfinDom : FiniteDimensional ℂ
      (ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X)) :=
    finiteDimensional_ODSection_top_nsmul_pointDivisor P (ramificationIndex P * n)
  haveI hfinCod : FiniteDimensional ℂ (riemannRochSpace Da) := inferInstance
  have hinj := sectionClassLinearMap_injective P n
  have hle_fin : Module.finrank ℂ
        (ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X)) ≤
      Module.finrank ℂ (riemannRochSpace Da) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hC : ConstantsAreBase ℂ (MeroField X) := by
    obtain ⟨x, hx, hfd⟩ :=
      IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)
    haveI := hfd
    exact AlgebraicCurve.DivisibilityDescent.constantsAreBase_of_isAlgClosed
      (K := ℂ) (F := MeroField X) x hx
  have heff : ∀ w, (0 : ℤ) ≤ Da w := by
    intro w
    simp only [Da, Finsupp.smul_apply]
    exact smul_nonneg (Nat.cast_nonneg n) (by
      by_cases hw : w = placeAt P
      · subst hw; simp
      · simp [Finsupp.single_eq_of_ne hw])
  have hdeg : Divisor.degree Da = (n : ℤ) := by
    simp [Da, Divisor.degree, Finsupp.smul_apply]
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed]
    simp
  have hell_ub := ell_le_degree_add_one_of_effective (K := ℂ) (F := MeroField X) hC heff
  rw [hdeg] at hell_ub
  have hfin_eq : Module.finrank ℂ (riemannRochSpace Da) = ell Da := rfl
  calc
    Module.finrank ℂ (ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X))
        ≤ Module.finrank ℂ (riemannRochSpace Da) := hle_fin
    _ = ell Da := hfin_eq
    _ ≤ n + 1 := by exact_mod_cast hell_ub

/-- **Every ramification index is one.**  The analytic dimension lower bound grows with
slope `m = ramificationIndex P`, while the algebraic Riemann--Roch upper bound grows with
slope `1`; hence `m = 1`. -/
theorem ramificationIndex_eq_one (P : X) : ramificationIndex P = 1 := by
  classical
  obtain ⟨C, hC⟩ := finrank_ODSection_nsmul_pointDivisor_ge (X := X) P
  by_contra hne
  have hmpos : 0 < ramificationIndex P := ramificationIndex_pos P
  have hmge : 2 ≤ ramificationIndex P := by omega
  obtain ⟨x, hx, hfd⟩ :=
    IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)
  -- choose `n` large enough that the two bounds contradict each other
  let n : ℕ := C + 2
  have hn : (n : ℤ) = (C : ℤ) + 2 := by simp [n]
  have hlow := hC ((ramificationIndex P) * n)
  have hup := finrank_ODSection_ramification_mul_le (X := X) P n
  have hupZ : (Module.finrank ℂ
        (ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X)) : ℤ) ≤
      (n : ℤ) + 1 := by
    have := hup
    exact_mod_cast this
  -- `(ramificationIndex P * n)` as an integer is at least `2 * (C + 1)`
  have hmn : ((ramificationIndex P * n : ℕ) : ℤ) ≥ 2 * (C + 2 : ℤ) := by
    have hcast : ((ramificationIndex P * n : ℕ) : ℤ) =
        (ramificationIndex P : ℤ) * (n : ℤ) := by push_cast; ring
    rw [hcast, hn]
    have hmZ : (2 : ℤ) ≤ (ramificationIndex P : ℤ) := by exact_mod_cast hmge
    have hCnonneg : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg C
    nlinarith
  have hlow' : ((ramificationIndex P * n : ℕ) : ℤ) ≤
      (Module.finrank ℂ
        (ODSection ((ramificationIndex P * n) • pointDivisor P) (⊤ : Opens X)) : ℤ)
        + (C : ℤ) := hlow
  have hup' := hupZ
  -- `n = C + 2`, so `2 * (C+2) ≤ l + C` and `l ≤ n+1 = C+3` are incompatible
  linarith

end RamificationTrivial


/-! ## Continuity of analytic evaluation where functions are regular -/

section EvalContinuity

open RiemannSurface.Sheaf

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- Analyticity of the transition between two canonical charts of `X`. -/
private lemma analyticAt_transition_bridge (P Q : X) {w : ℂ}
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

/-- **Continuity of the analytic value.**  If `f` is regular at `R`, then
`Q ↦ evalAtPoint Q f` is continuous at `R`. -/
lemma continuousAt_evalAtPoint_of_orderAt_nonneg (R : X) {f : MeroField X}
    (hf : (0 : WithTop ℤ) ≤ orderAt R f) :
    ContinuousAt (fun Q => evalAtPoint Q f) R := by
  classical
  let m : MeroFun X := Quotient.out f
  have hmk : mk X m = f := Quotient.out_eq f
  have h0 : (0 : WithTop ℤ) ≤ analyticOrd m.toFun R := by
    have h := hf
    rw [← hmk, orderAt_mk R m] at h
    exact h
  obtain ⟨G, hGAn, hGev⟩ := exists_analytic_extension_bridge R m h0
  have hGev_nhds : ∀ᶠ z in 𝓝 (ctr R), z ≠ ctr R → rd m.toFun R z = G z := by
    have htmp : ∀ᶠ z in 𝓝[≠] (ctr R), rd m.toFun R z = G z := hGev
    rwa [eventually_nhdsWithin_iff] at htmp
  have hev : ∀ᶠ z in 𝓝 (ctr R),
      z ∈ (φ R).target ∧ AnalyticAt ℂ G z ∧
        (z ≠ ctr R → rd m.toFun R z = G z) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) R,
      hGAn.eventually_analyticAt, hGev_nhds] with z hzt hzG hzeq
    exact ⟨hzt, hzG, hzeq⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let W : Set X := (φ R).source ∩ (φ R) ⁻¹' Metric.ball (ctr R) r
  have hWopen : IsOpen W :=
    isOpen_extChartAt_preimage' (I := 𝓘(ℂ)) R Metric.isOpen_ball
  have hRW : R ∈ W := ⟨mem_extChartAt_source R, Metric.mem_ball_self hr⟩
  have hcont_symm : ∀ Q : X, Tendsto (fun w : ℂ => (φ Q).symm w)
      (𝓝 (ctr Q)) (𝓝 Q) := by
    intro Q
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
    exact h
  have hval_on_W : ∀ Q ∈ W, evalAtPoint Q f = G (φ R Q) := by
    intro Q hQ
    have hQW : Q ∈ W := hQ
    rcases hQ with ⟨hQsrc, hQball⟩
    let H_Q : ℂ → ℂ := fun w => G ((φ R ∘ (φ Q).symm) w)
    have hTan : AnalyticAt ℂ (φ R ∘ (φ Q).symm) (ctr Q) := by
      apply analyticAt_transition_bridge R Q (mem_extChartAt_target Q)
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
      exact hQsrc
    have hTanVal : (φ R ∘ (φ Q).symm) (ctr Q) = φ R Q := by
      show φ R ((φ Q).symm (ctr Q)) = φ R Q
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    have hHAn : AnalyticAt ℂ H_Q (ctr Q) := by
      have hcomp : AnalyticAt ℂ (G ∘ (φ R ∘ (φ Q).symm)) (ctr Q) := by
        apply AnalyticAt.comp ?_ hTan
        rw [hTanVal]
        exact (hball _ hQball).2.1
      simpa [H_Q, Function.comp_def] using hcomp
    let V : Set X := if Q = R then W else W ∩ ({R}ᶜ : Set X)
    have hVopen : IsOpen V := by
      by_cases hQR : Q = R
      · dsimp only [V]
        rw [if_pos hQR]
        exact hWopen
      · dsimp only [V]
        rw [if_neg hQR]
        exact hWopen.inter isOpen_compl_singleton
    have hQV : Q ∈ V := by
      by_cases hQR : Q = R
      · dsimp only [V]
        rw [if_pos hQR]
        exact hQW
      · dsimp only [V]
        rw [if_neg hQR]
        exact ⟨hQW, by simpa using hQR⟩
    have hVsubW : V ⊆ W := by
      intro x hx
      by_cases hQR : Q = R
      · dsimp only [V] at hx
        rwa [if_pos hQR] at hx
      · dsimp only [V] at hx
        rw [if_neg hQR] at hx
        exact hx.1
    have hQ'_ne_R : ∀ᶠ w in 𝓝[≠] (ctr Q), (φ Q).symm w ≠ R := by
      by_cases hQR : Q = R
      · subst hQR
        have htarget : ∀ᶠ z in 𝓝 (ctr Q), z ∈ (φ Q).target :=
          (isOpen_extChartAt_target (I := 𝓘(ℂ)) Q).mem_nhds
            ((φ Q).map_source (mem_extChartAt_source Q))
        filter_upwards [self_mem_nhdsWithin (a := ctr Q) (s := ({ctr Q} : Set ℂ)ᶜ),
          htarget.filter_mono nhdsWithin_le_nhds] with w hwne hwt hwR
        have hwne' : w ≠ ctr Q := by simpa using hwne
        have hwφ : w = ctr Q := by
          have h := congrArg (fun x => (φ Q) x) hwR
          rw [(φ Q).right_inv hwt] at h
          simpa [ctr] using h
        exact hwne' hwφ
      · have hcompl : ({R}ᶜ : Set X) ∈ 𝓝 Q := isOpen_compl_singleton.mem_nhds hQR
        exact (hcont_symm Q).eventually hcompl |>.filter_mono nhdsWithin_le_nhds
    have heqQ : rd m.toFun Q =ᶠ[𝓝[≠] (ctr Q)] H_Q := by
      filter_upwards [((hcont_symm Q).eventually (hVopen.mem_nhds hQV)).filter_mono
          nhdsWithin_le_nhds, hQ'_ne_R] with w hwV hwR
      have hwW : (φ Q).symm w ∈ W := hVsubW hwV
      have hwball : φ R ((φ Q).symm w) ∈ Metric.ball (ctr R) r := hwW.2
      have hφR_ne : φ R ((φ Q).symm w) ≠ ctr R := by
        intro hz
        apply hwR
        exact (φ R).injOn hwW.1 (mem_extChartAt_source R) (by simpa [ctr] using hz)
      have hG_eq : rd m.toFun R (φ R ((φ Q).symm w)) =
          G (φ R ((φ Q).symm w)) := (hball _ hwball).2.2 hφR_ne
      have hleft := (φ R).left_inv hwW.1
      have hm_eq : m.toFun ((φ Q).symm w) = G (φ R ((φ Q).symm w)) := by
        have htmp := hG_eq
        unfold rd at htmp
        rw [hleft] at htmp
        exact htmp
      simpa [rd, H_Q, Function.comp_def] using hm_eq
    have hvalQ : evalAtPoint Q f = H_Q (ctr Q) := by
      have h1 := evalAtRep_eq_of_eventuallyEq_analytic Q m hHAn heqQ
      have h2 : evalAtPoint Q f = evalAtRep Q m := by
        rw [← hmk]
        rfl
      rw [h2, h1]
    have hHval : H_Q (ctr Q) = G (φ R Q) := by
      change G ((φ R ∘ (φ Q).symm) (ctr Q)) = G (φ R Q)
      rw [hTanVal]
    rw [hvalQ, hHval]
  have hcont_comp : ContinuousAt (fun Q : X => G (φ R Q)) R := by
    have hφ : ContinuousAt (fun Q : X => φ R Q) R :=
      continuousAt_extChartAt' (I := 𝓘(ℂ)) (mem_extChartAt_source R)
    have ht := hGAn.continuousAt.tendsto.comp hφ.tendsto
    exact ht
  have hEq_nhds : (fun Q : X => G (φ R Q)) =ᶠ[𝓝 R]
      (fun Q : X => evalAtPoint Q f) := by
    filter_upwards [hWopen.mem_nhds hRW] with Q hQ
    exact (hval_on_W Q hQ).symm
  exact hcont_comp.congr hEq_nhds


/-- **Analytic readings of a regular meromorphic function.**  If `f` is regular at `R`,
then on an open neighborhood of `R` the analytic value `evalAtPoint Q f` is given by an
analytic function of the chart coordinate at `R`; in particular it is holomorphic there. -/
lemma exists_open_evalAtPoint_eq_analytic (R : X) {f : MeroField X}
    (hf : (0 : WithTop ℤ) ≤ orderAt R f) :
    ∃ (W : Set X) (G : ℂ → ℂ), IsOpen W ∧ R ∈ W ∧
      AnalyticAt ℂ G (ctr R) ∧
      meromorphicOrderAt G (ctr R) = orderAt R f ∧
      (∀ Q ∈ W, evalAtPoint Q f = G (φ R Q)) := by
  classical
  let m : MeroFun X := Quotient.out f
  have hmk : mk X m = f := Quotient.out_eq f
  have h0 : (0 : WithTop ℤ) ≤ analyticOrd m.toFun R := by
    have h := hf
    rw [← hmk, orderAt_mk R m] at h
    exact h
  obtain ⟨G, hGAn, hGev⟩ := exists_analytic_extension_bridge R m h0
  have hGev_nhds : ∀ᶠ z in 𝓝 (ctr R), z ≠ ctr R → rd m.toFun R z = G z := by
    have htmp : ∀ᶠ z in 𝓝[≠] (ctr R), rd m.toFun R z = G z := hGev
    rwa [eventually_nhdsWithin_iff] at htmp
  have hev : ∀ᶠ z in 𝓝 (ctr R),
      z ∈ (φ R).target ∧ AnalyticAt ℂ G z ∧
        (z ≠ ctr R → rd m.toFun R z = G z) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) R,
      hGAn.eventually_analyticAt, hGev_nhds] with z hzt hzG hzeq
    exact ⟨hzt, hzG, hzeq⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let W : Set X := (φ R).source ∩ (φ R) ⁻¹' Metric.ball (ctr R) r
  have hGorder : meromorphicOrderAt G (ctr R) = orderAt R f := by
    have hcongr := meromorphicOrderAt_congr hGev
    have h_rd : meromorphicOrderAt (rd m.toFun R) (ctr R) = orderAt R f := by
      rw [← hmk]
      rfl
    rw [← hcongr]
    exact h_rd
  refine ⟨W, G, isOpen_extChartAt_preimage' (I := 𝓘(ℂ)) R Metric.isOpen_ball,
    ⟨mem_extChartAt_source R, Metric.mem_ball_self hr⟩, hGAn, hGorder, ?_⟩
  have hcont_symm : ∀ Q : X, Tendsto (fun w : ℂ => (φ Q).symm w)
      (𝓝 (ctr Q)) (𝓝 Q) := by
    intro Q
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
    exact h
  intro Q hQW
  rcases hQW with ⟨hQsrc, hQball⟩
  let H_Q : ℂ → ℂ := fun w => G ((φ R ∘ (φ Q).symm) w)
  have hTan : AnalyticAt ℂ (φ R ∘ (φ Q).symm) (ctr Q) := by
    apply analyticAt_transition_bridge R Q (mem_extChartAt_target Q)
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    exact hQsrc
  have hTanVal : (φ R ∘ (φ Q).symm) (ctr Q) = φ R Q := by
    show φ R ((φ Q).symm (ctr Q)) = φ R Q
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
  have hHAn : AnalyticAt ℂ H_Q (ctr Q) := by
    have hcomp : AnalyticAt ℂ (G ∘ (φ R ∘ (φ Q).symm)) (ctr Q) := by
      apply AnalyticAt.comp ?_ hTan
      rw [hTanVal]
      exact (hball _ hQball).2.1
    simpa [H_Q, Function.comp_def] using hcomp
  have hWopen : IsOpen W :=
    isOpen_extChartAt_preimage' (I := 𝓘(ℂ)) R Metric.isOpen_ball
  have hQ_W : Q ∈ W := ⟨hQsrc, hQball⟩
  let V : Set X := if Q = R then W else W ∩ ({R}ᶜ : Set X)
  have hVopen : IsOpen V := by
    by_cases hQR : Q = R
    · dsimp only [V]; rw [if_pos hQR]; exact hWopen
    · dsimp only [V]; rw [if_neg hQR]
      exact hWopen.inter isOpen_compl_singleton
  have hQV : Q ∈ V := by
    by_cases hQR : Q = R
    · dsimp only [V]; rw [if_pos hQR]; exact hQ_W
    · dsimp only [V]; rw [if_neg hQR]
      exact ⟨hQ_W, by simpa using hQR⟩
  have hVsubW : V ⊆ W := by
    intro x hx
    by_cases hQR : Q = R
    · dsimp only [V] at hx; rwa [if_pos hQR] at hx
    · dsimp only [V] at hx; rw [if_neg hQR] at hx; exact hx.1
  have hQ'_ne_R : ∀ᶠ w in 𝓝[≠] (ctr Q), (φ Q).symm w ≠ R := by
    by_cases hQR : Q = R
    · subst hQR
      have htarget : ∀ᶠ z in 𝓝 (ctr Q), z ∈ (φ Q).target :=
        (isOpen_extChartAt_target (I := 𝓘(ℂ)) Q).mem_nhds
          ((φ Q).map_source (mem_extChartAt_source Q))
      filter_upwards [self_mem_nhdsWithin (a := ctr Q) (s := ({ctr Q} : Set ℂ)ᶜ),
        htarget.filter_mono nhdsWithin_le_nhds] with w hwne hwt hwR
      have hwne' : w ≠ ctr Q := by simpa using hwne
      have hwφ : w = ctr Q := by
        have h := congrArg (fun x => (φ Q) x) hwR
        rw [(φ Q).right_inv hwt] at h
        simpa [ctr] using h
      exact hwne' hwφ
    · have hcompl : ({R}ᶜ : Set X) ∈ 𝓝 Q := isOpen_compl_singleton.mem_nhds hQR
      exact (hcont_symm Q).eventually hcompl |>.filter_mono nhdsWithin_le_nhds
  have heqQ : rd m.toFun Q =ᶠ[𝓝[≠] (ctr Q)] H_Q := by
    filter_upwards [((hcont_symm Q).eventually (hVopen.mem_nhds hQV)).filter_mono
        nhdsWithin_le_nhds, hQ'_ne_R] with w hwV hwR
    have hwW : (φ Q).symm w ∈ W := hVsubW hwV
    have hwball : φ R ((φ Q).symm w) ∈ Metric.ball (ctr R) r := hwW.2
    have hφR_ne : φ R ((φ Q).symm w) ≠ ctr R := by
      intro hz
      apply hwR
      exact (φ R).injOn hwW.1 (mem_extChartAt_source R) (by simpa [ctr] using hz)
    have hG_eq : rd m.toFun R (φ R ((φ Q).symm w)) =
        G (φ R ((φ Q).symm w)) := (hball _ hwball).2.2 hφR_ne
    have hleft := (φ R).left_inv hwW.1
    have hm_eq : m.toFun ((φ Q).symm w) = G (φ R ((φ Q).symm w)) := by
      have htmp := hG_eq
      unfold rd at htmp
      rw [hleft] at htmp
      exact htmp
    simpa [rd, H_Q, Function.comp_def] using hm_eq
  have hvalQ : evalAtPoint Q f = H_Q (ctr Q) := by
    have h1 := evalAtRep_eq_of_eventuallyEq_analytic Q m hHAn heqQ
    have h2 : evalAtPoint Q f = evalAtRep Q m := by
      rw [← hmk]
      rfl
    rw [h2, h1]
  have hHval : H_Q (ctr Q) = G (φ R Q) := by
    change G ((φ R ∘ (φ Q).symm) (ctr Q)) = G (φ R Q)
    rw [hTanVal]
  rw [hvalQ, hHval]

end EvalContinuity


/-! ## Continuity of the inverse comparison map -/

section InverseContinuity

open RiemannSurface.Sheaf

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- The comparison map as an equivalence of types. -/
noncomputable def toPlaceEquiv : X ≃ AlgebraicCurve.Place ℂ (MeroField X) :=
  Equiv.ofBijective (toPlace (X := X)) (toPlace_bijective (X := X))

@[simp] lemma toPlaceEquiv_apply (P : X) :
    toPlaceEquiv (X := X) P = placeAt P := rfl

/-- **The inverse comparison map is continuous.** -/
theorem continuous_toPlaceEquiv_symm :
    Continuous (toPlaceEquiv (X := X)).symm := by
  classical
  rw [continuous_iff_continuousAt]
  intro v
  let e := toPlaceEquiv (X := X)
  let P : X := e.symm v
  have hPv : e P = v := e.apply_symm_apply v
  let Pd := surface (MeroField X)
  let γz : ℂ → AlgebraicCurve.Place ℂ (MeroField X) := fun z => Pd.γ v z
  -- continuity of the inverse along the local branch at `v`
  have hbranch_cont : ContinuousAt (fun z : ℂ => e.symm (γz z)) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    have hγ0 : γz 0 = v := Pd.γ_zero v
    have hf0 : e.symm (γz 0) = P := by
      rw [hγ0]
    rw [hf0]
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (l := 𝓝[≠] (0 : ℂ)) (f := fun z : ℂ => e.symm (γz z)) ?hmem ?huniq
    · exact Eventually.of_forall fun _ => trivial
    · intro R _ hclu
      by_contra hRP
      obtain ⟨n, hnpos, s, hpp, hRpunct, hnonconst⟩ :=
        exists_separating_meromorphic_function (X := X) (Ne.symm hRP)
      let E : AnalyticDivisor X := n • pointDivisor P
      let h : MeroField X := sectionClass E s
      have hEpos : 0 < E P := by simp [E, pointDivisor, hnpos]
      have hPneg : orderAt P h < 0 :=
        orderAt_lt_zero_of_principalPartValueAt_ne_zero hEpos hpp
      have hE_zero : ∀ Q ≠ P, E Q = 0 := by
        intro Q hQ
        have hsingle : pointDivisor P Q = 0 :=
          Finsupp.single_eq_of_ne (a := P) (a' := Q) hQ
        simp [E, Finsupp.smul_apply, hsingle]
      have hRnonneg : (0 : WithTop ℤ) ≤ orderAt R h :=
        orderAt_sectionClass_nonneg_of_ne (E := E) hE_zero hRP
      have hne : h ≠ 0 := by
        intro hzero
        rw [hzero, orderAt_zero] at hPneg
        exact not_lt_of_ge le_top hPneg
      have hvord : v.ord h < 0 := by
        have hplaceord : (placeAt P).ord h < 0 :=
          (placeAt_ord_neg_iff P h).mpr hPneg
        have hplacePv : placeAt P = v := hPv
        rw [← hplacePv]
        exact hplaceord
      let G_h : ℂ → ℂ := fun z => (γz z).evalAt h
      have hpkg := Pd.pkg v h hne 0 (Metric.mem_ball_self (Pd.ρ_pos v))
      have hmerord_neg : meromorphicOrderAt G_h 0 < 0 := by
        have hvcast : (v.ord h : WithTop ℤ) < 0 := WithTop.coe_lt_coe.mpr hvord
        have h1 : G_h = fun u : ℂ => (Pd.γ v u).evalAt h := rfl
        rw [h1, hpkg.2.1, Pd.γ_zero v]
        exact hvcast
      have hblow : Tendsto (fun z : ℂ => ‖G_h z‖) (𝓝[≠] (0 : ℂ)) atTop := by
        rw [tendsto_norm_atTop_iff_cobounded]
        exact tendsto_cobounded_of_meromorphicOrderAt_neg hmerord_neg
      -- local boundedness of the analytic value near `R`
      have hcontEval : ContinuousAt (fun Q : X => evalAtPoint Q h) R :=
        continuousAt_evalAtPoint_of_orderAt_nonneg R hRnonneg
      let B : ℝ := ‖evalAtPoint R h‖ + 1
      have hbound_event : ∀ᶠ Q in 𝓝 R, ‖evalAtPoint Q h‖ ≤ B := by
        have ht : ContinuousAt (fun Q : X => ‖evalAtPoint Q h‖) R := hcontEval.norm
        have hmemIio : (‖evalAtPoint R h‖ : ℝ) < B := by
          dsimp [B]
          linarith
        have hIio : Set.Iio B ∈ 𝓝 (‖evalAtPoint R h‖) :=
          isOpen_Iio.mem_nhds hmemIio
        filter_upwards [ht.eventually hIio] with Q hQ
        exact le_of_lt hQ
      obtain ⟨Wb, hWbsub, hWbopen, hRWb⟩ := mem_nhds_iff.mp hbound_event
      obtain ⟨W0, hW0open, hRW0, hW0ord⟩ :=
        exists_open_orderAt_nonneg R h hRnonneg
      let W : Set X := W0 ∩ Wb
      have hWopen : IsOpen W := hW0open.inter hWbopen
      have hRW : R ∈ W := ⟨hRW0, hRWb⟩
      have hWprop : ∀ Q ∈ W,
          (0 : WithTop ℤ) ≤ orderAt Q h ∧ ‖evalAtPoint Q h‖ ≤ B := by
        intro Q hQ
        rcases hQ with ⟨hQW0, hQWb⟩
        exact ⟨hW0ord Q hQW0, hWbsub hQWb⟩
      have hfreqW : ∃ᶠ z in 𝓝[≠] (0 : ℂ), e.symm (γz z) ∈ W :=
        (mapClusterPt_iff_frequently.mp hclu) W (hWopen.mem_nhds hRW)
      have hbig_event : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B + 1 ≤ ‖G_h z‖ :=
        tendsto_atTop.mp hblow (B + 1)
      have hboth : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
          e.symm (γz z) ∈ W ∧ B + 1 ≤ ‖G_h z‖ :=
        hfreqW.and_eventually hbig_event
      obtain ⟨z, hzW, hzbig⟩ := hboth.exists
      let Q : X := e.symm (γz z)
      have hQprop := hWprop Q hzW
      have hplaceQ : placeAt Q = γz z := by
        change e Q = γz z
        exact e.apply_symm_apply (γz z)
      have hvalQ : (γz z).evalAt h = evalAtPoint Q h := by
        rw [← hplaceQ]
        exact placeAt_evalAt_eq_evalAtPoint Q hQprop.1
      have hboundQ : ‖(γz z).evalAt h‖ ≤ B := by
        rw [hvalQ]
        exact hQprop.2
      have hbigQ : B + 1 ≤ ‖(γz z).evalAt h‖ := hzbig
      linarith
  -- transfer from the branch at `0` to a neighbourhood of `v`
  let φv : OpenPartialHomeomorph (AlgebraicCurve.Place ℂ (MeroField X)) ℂ :=
    Pd.core.openPartialHomeomorph (Pd.chart v) ⟨v, rfl⟩
  have hv_source : v ∈ φv.source := by
    change v ∈ (Pd.chart v).source
    exact Pd.mem_chart_source v
  have hφ_cont : ContinuousAt (fun w => φv w) v := by
    have hcontOn : ContinuousOn (fun w => φv w) φv.source := φv.continuousOn_toFun
    exact hcontOn.continuousAt (φv.open_source.mem_nhds hv_source)
  have hφ_zero : φv v = 0 := by
    change Pd.chart v v = 0
    exact Pd.chart_self v
  have hφ_tend : Tendsto (fun w => φv w) (𝓝 v) (𝓝 (0 : ℂ)) := by
    simpa [hφ_zero] using hφ_cont.tendsto
  have hbranch_tend : Tendsto (fun z : ℂ => e.symm (γz z)) (𝓝 (0 : ℂ)) (𝓝 P) := by
    simpa [γz, Pd.γ_zero v] using hbranch_cont.tendsto
  have hcomp_tend : Tendsto (fun w => e.symm (γz (φv w))) (𝓝 v) (𝓝 P) :=
    hbranch_tend.comp hφ_tend
  have hev_eq : (fun w : AlgebraicCurve.Place ℂ (MeroField X) => e.symm (γz (φv w)))
      =ᶠ[𝓝 v] (fun w => e.symm w) := by
    filter_upwards [φv.open_source.mem_nhds hv_source] with w hw
    have hleft : φv.symm (φv w) = w := φv.left_inv hw
    have hγ : γz (φv w) = φv.symm (φv w) := by
      change Pd.γ v (Pd.chart v w) = (Pd.chart v).symm (Pd.chart v w)
      rw [Pd.chart_symm_apply]
    rw [hγ, hleft]
  have htend : Tendsto (fun w : AlgebraicCurve.Place ℂ (MeroField X) => e.symm w)
      (𝓝 v) (𝓝 (e.symm v)) := by
    exact Tendsto.congr' hev_eq hcomp_tend
  exact htend

end InverseContinuity


/-! ## The homeomorphism and its continuity -/

section Homeomorphism

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- **The comparison homeomorphism** `X ≃ₜ Place ℂ (MeroField X)`. -/
noncomputable def toPlaceHomeomorph : X ≃ₜ AlgebraicCurve.Place ℂ (MeroField X) :=
  (Continuous.homeoOfEquivCompactToT2 (f := (toPlaceEquiv (X := X)).symm)
    (continuous_toPlaceEquiv_symm (X := X))).symm

@[simp] lemma toPlaceHomeomorph_apply (P : X) :
    toPlaceHomeomorph (X := X) P = placeAt P := rfl

lemma toPlaceHomeomorph_inv_apply (v : AlgebraicCurve.Place ℂ (MeroField X)) :
    (toPlaceHomeomorph (X := X)).symm v = (toPlaceEquiv (X := X)).symm v := rfl

/-- The comparison map itself is continuous. -/
lemma continuous_toPlace : Continuous (toPlace (X := X)) := by
  have hfun : (fun P : X => (toPlaceHomeomorph (X := X)) P) = toPlace (X := X) := by
    funext P
    rw [toPlaceHomeomorph_apply]
    rfl
  rw [← hfun]
  exact (toPlaceHomeomorph (X := X)).continuous

/-- The exact order dictionary: for a nonzero meromorphic function, the analytic order at
`P` equals the place order at `placeAt P`. -/
lemma orderAtInt_eq_placeAt_ord (P : X) {f : MeroField X} (hf : f ≠ 0) :
    orderAtInt P f = (placeAt P).ord f := by
  rw [orderAtInt_eq_ramificationIndex_mul_ord P hf, ramificationIndex_eq_one P]
  norm_num

lemma orderAt_eq_placeAt_ord (P : X) {f : MeroField X} (hf : f ≠ 0) :
    orderAt P f = (((placeAt P).ord f : ℤ) : WithTop ℤ) := by
  rw [orderAt_eq_ramificationIndex_mul_ord P hf, ramificationIndex_eq_one P]
  norm_num

end Homeomorphism


section ChartCompatibility

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- A holomorphic function with meromorphic order `1` at a point has nonzero derivative. -/
lemma deriv_ne_zero_of_analyticAt_meromorphicOrderAt_one {G : ℂ → ℂ} {c : ℂ}
    (hAn : AnalyticAt ℂ G c) (hord : meromorphicOrderAt G c = (1 : WithTop ℤ)) :
    deriv G c ≠ 0 := by
  have hGord1 : meromorphicOrderAt G c = ((1 : ℤ) : WithTop ℤ) := by simpa using hord
  have hderiv_ord : meromorphicOrderAt (deriv G) c = 0 := by
    have h := meromorphicOrderAt_deriv_eq_sub_one (f := G) (x := c) (n := 1)
      (by norm_num) hGord1
    simpa using h
  intro hzero
  have hAnD : AnalyticAt ℂ (deriv G) c := hAn.deriv
  have hDmer : MeromorphicAt (deriv G) c := hAnD.meromorphicAt
  have hpos : (0 : WithTop ℤ) < meromorphicOrderAt (deriv G) c := by
    have htend : Tendsto (deriv G) (𝓝[≠] c) (𝓝 0) := by
      have hcont := hAnD.continuousAt.tendsto
      rw [hzero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    exact (tendsto_zero_iff_meromorphicOrderAt_pos hDmer).mp htend
  rw [hderiv_ord] at hpos
  exact lt_irrefl _ hpos

/-- **Chart compatibility.**  In the chart at `placeAt P`, the comparison map is analytic
with nonzero derivative when read in the canonical chart of `X` at `P`.  Hence the
comparison is biholomorphic. -/
theorem toPlace_chart_analyticAt (P : X) :
    let Pd := surface (MeroField X)
    let v := placeAt P
    AnalyticAt ℂ (Pd.chart v ∘ toPlace ∘ (φ P).symm) (ctr P) ∧
    deriv (Pd.chart v ∘ toPlace ∘ (φ P).symm) (ctr P) ≠ 0 := by
  classical
  dsimp only
  let Pd := surface (MeroField X)
  let v := placeAt P
  let t : MeroField X := Pd.t v
  have htv : v.ord t = 1 := by
    have h := Pd.ord_t v 0 (Metric.mem_ball_self (Pd.ρ_pos v))
    rw [Pd.γ_zero v] at h
    simpa using h
  have ht_ne : t ≠ 0 := Pd.t_ne_zero v
  have hp : placeAt P = v := rfl
  have h_int_one : orderAtInt P t = 1 := by
    rw [orderAtInt_eq_placeAt_ord P ht_ne, hp, htv]
  have ht_one : orderAt P t = (1 : WithTop ℤ) := by
    have hcoe := orderAtInt_coe P t (orderAt_ne_top_of_ne_zero P ht_ne)
    rw [← hcoe, h_int_one]
    norm_num
  have ht_reg : (0 : WithTop ℤ) ≤ orderAt P t := by
    rw [ht_one]
    norm_num
  obtain ⟨W₁, G, hW1open, hPW1, hGAn, hGord, hEq⟩ :=
    exists_open_evalAtPoint_eq_analytic P ht_reg
  have hGord1 : meromorphicOrderAt G (ctr P) = (1 : WithTop ℤ) := by
    rw [hGord, ht_one]
  have hGderiv : deriv G (ctr P) ≠ 0 :=
    deriv_ne_zero_of_analyticAt_meromorphicOrderAt_one hGAn hGord1
  obtain ⟨W₀, hW0open, hPW0, hW0ord⟩ :=
    exists_open_orderAt_nonneg P t ht_reg
  let W : Set X := W₁ ∩ W₀
  have hWopen : IsOpen W := hW1open.inter hW0open
  have hPW : P ∈ W := ⟨hPW1, hPW0⟩
  have hev_eq : ((Pd.chart v) ∘ toPlace ∘ (φ P).symm) =ᶠ[𝓝 (ctr P)] G := by
    have hsymm_cont : Tendsto (fun w : ℂ => (φ P).symm w) (𝓝 (ctr P)) (𝓝 P) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) P).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) P] at h
      exact h
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) P,
      hsymm_cont.eventually (hWopen.mem_nhds hPW)] with w hwt hwW
    rcases hwW with ⟨hwW1, hwW0⟩
    have hQord : (0 : WithTop ℤ) ≤ orderAt ((φ P).symm w) t := hW0ord _ hwW0
    have htoPlace : toPlace ((φ P).symm w) = placeAt ((φ P).symm w) := rfl
    change (toPlace ((φ P).symm w)).evalAt (Pd.t v) = G w
    rw [htoPlace]
    rw [placeAt_evalAt_eq_evalAtPoint _ hQord]
    have hEq' := hEq ((φ P).symm w) hwW1
    change evalAtPoint ((φ P).symm w) (Pd.t v) = G (φ P ((φ P).symm w)) at hEq'
    rw [hEq', (φ P).right_inv hwt]
  have hAnComp : AnalyticAt ℂ ((Pd.chart v) ∘ toPlace ∘ (φ P).symm) (ctr P) :=
    hGAn.congr hev_eq.symm
  refine ⟨hAnComp, ?_⟩
  have hderiv_eq := Filter.EventuallyEq.deriv_eq hev_eq
  rw [hderiv_eq]
  exact hGderiv

end ChartCompatibility

end RiemannSurface.MeroField

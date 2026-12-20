import FLTForHuman.RiemannSurface.PlaceLineBundles
import FLTForHuman.RiemannSurface.CanonicalAndPullback
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.LineBundle

open RiemannSurface.Sheaf
open AlgebraicCurve

section GeneralVeryAmple

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- `L` separates points if for every `P ≠ Q`, some section vanishes at `P` and not at `Q`. -/
def SeparatesPoints (L : HoloLineBundle X) : Prop :=
  ∀ P Q : X, P ≠ Q → ∃ s : H0 L, vanishesAt L s P ∧ ¬ vanishesAt L s Q

/-- A section `s ∈ H⁰(L)` vanishes to order at least `2` at `P` if it vanishes at `P` and its
local chart representatives have vanishing `mfderiv` at `P`. -/
def vanishesToOrderTwoAt (L : HoloLineBundle X) (s : H0 L) (P : X) : Prop :=
  vanishesAt L s P ∧
    ∀ i : Fin L.cover.n, ∀ _ : P ∈ L.cover.U i,
      mfderiv 𝓘(ℂ) 𝓘(ℂ) (extendByZero (L.cover.U i) (s.1 i).1) P = 0

/-- `L` separates tangents if at every point `P`, some section vanishes at `P` with nonzero
differential (`¬ vanishesToOrderTwoAt L s P`). -/
def SeparatesTangents (L : HoloLineBundle X) : Prop :=
  ∀ P : X, ∃ s : H0 L, vanishesAt L s P ∧ ¬ vanishesToOrderTwoAt L s P

/-- `L` is very ample (in the surface sense) if it is basepoint-free, separates points, and
separates tangents. -/
def IsVeryAmple (L : HoloLineBundle X) : Prop :=
  IsBasepointFree L ∧ SeparatesPoints L ∧ SeparatesTangents L

end GeneralVeryAmple

section PlaceVeryAmple

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

private noncomputable def coverIdxV (𝒰 : FiniteCover (Place ℂ F)) (P : Place ℂ F) :
    Fin 𝒰.n :=
  Classical.choose (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

private lemma coverIdxV_mem (𝒰 : FiniteCover (Place ℂ F)) (P : Place ℂ F) :
    P ∈ 𝒰.U (coverIdxV 𝒰 P) :=
  Classical.choose_spec (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

/-- A section of `O(D)` arising from `f ∈ L(D - 2[v])` vanishes to order at least `2` at `v`
(wait: for `SeparatesTangents`, we only need the contrapositive: if `s` vanishes to order `2` in
the `mfderiv` sense at `v`, then `f ∈ L(D - 2[v])`!). -/
private lemma mem_sub_two_of_vanishesToOrderTwoAt (D : Divisor ℂ F) (v : Place ℂ F)
    (s : H0 (ofDivisor D)) (hs : vanishesToOrderTwoAt (ofDivisor D) s v) :
    (ofDivisorH0Equiv D s).1 ∈ riemannRochSpace (D - Finsupp.single v 2) := by
  let d := (DivisorBundleData.ofDivisor D).2
  let f : riemannRochSpace D := ofDivisorH0Equiv D s
  by_cases hf0 : f.1 = 0
  · simp [f, hf0, zero_mem]
  · have hsub1 : f.1 ∈ riemannRochSpace (D - Finsupp.single v 1) :=
      (mem_vanishingSubmodule_ofDivisor_iff D v s).mp hs.1
    let i := coverIdxV (ofDivisor D).cover v
    have hvi : v ∈ (ofDivisor D).cover.U i := coverIdxV_mem (ofDivisor D).cover v
    have hmf0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (extendByZero ((ofDivisor D).cover.U i) (s.1 i).1) v = 0 :=
      hs.2 i hvi
    have hs_eq : riemannRochSpaceToSectionSpace (ofDivisor D).cover d f = s :=
      (riemannRochSpaceEquivSectionSpace d).apply_symm_apply s
    let g : F := f.1 * d.localFn i
    have hg0 : g ≠ 0 := mul_ne_zero hf0 (d.localFn_ne_zero i)
    have hle1 := ((mem_riemannRochSpace_iff).mp hsub1 v).resolve_left hf0
    simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hle1
    have hd_div : d.divisor = D := rfl
    have hord_pos : 1 ≤ v.ord g := by
      dsimp [g]
      rw [v.ord_mul hf0 (d.localFn_ne_zero i), d.order_localFn i v hvi, hd_div]
      omega
    -- On `U i`, `extendByZero (U i) (s.1 i).1` agrees near `v` with `q ↦ q.evalAt g`.
    let Rfun : ℂ → ℂ := fun z => Place.evalAt ((chartAt ℂ v).symm z) g
    let c : ℂ := (chartAt ℂ v) v
    have hmem_sub : g ∈ v.toValuationSubring := v.mem_of_ord_nonneg hg0 (by omega)
    have hAnR : AnalyticAt ℂ Rfun c :=
      AlgebraicCurve.Place.analyticAt_evalAt_extChartAt_symm_of_mem F (chartsRead F) v hmem_sub
    have hordR : meromorphicOrderAt Rfun c = (v.ord g : WithTop ℤ) :=
      (chartsRead F g hg0 v).2
    -- Relate `extendByZero (U i) (s.1 i).1 ∘ (chartAt ℂ v).symm` to `Rfun`:
    have hR_eq :
        (fun z => extendByZero ((ofDivisor D).cover.U i) (s.1 i).1 ((chartAt ℂ v).symm z)) =ᶠ[
          𝓝 c] Rfun := by
      have hpre : ((chartAt ℂ v).symm ⁻¹' ((ofDivisor D).cover.U i : Set (Place ℂ F))) ∈ 𝓝 c := by
        have hc_symm : ContinuousAt (chartAt ℂ v).symm c :=
          (chartAt ℂ v).continuousAt_symm (mem_chart_target ℂ v)
        apply hc_symm.preimage_mem_nhds
        rw [(chartAt ℂ v).left_inv (mem_chart_source ℂ v)]
        exact ((ofDivisor D).cover.U i).isOpen.mem_nhds hvi
      filter_upwards [hpre] with z hz
      dsimp only [extendByZero, Rfun]
      split_ifs with hz'
      · have hpt : (s.1 i).1 ⟨(chartAt ℂ v).symm z, hz'⟩ =
            Place.evalAt ((chartAt ℂ v).symm z) g := by
          rw [← hs_eq]
          erw [riemannRochSpaceToSectionSpace_apply]
        exact hpt
      · exact (hz' hz).elim
    -- `mfderiv = 0` at `v` implies `deriv Rfun c = 0`.
    have hmd_ext : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (extendByZero ((ofDivisor D).cover.U i) (s.1 i).1) v :=
      mdifferentiableAt_extendByZero (X := Place ℂ F) ((ofDivisor D).cover.U i) (s.1 i).2 hvi
    have hsymm_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ v).symm c :=
      (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ, ℂ)) v).symm.mdifferentiableAt
        (mem_chart_target ℂ v)
    have hcv : (chartAt ℂ v).symm c = v := by
      dsimp [c]
      exact (chartAt ℂ v).left_inv (mem_chart_source ℂ v)
    have hcomp_deriv :
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun z => extendByZero ((ofDivisor D).cover.U i) (s.1 i).1 ((chartAt ℂ v).symm z)) c =
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extendByZero ((ofDivisor D).cover.U i) (s.1 i).1) v).comp
            (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ v).symm c) := by
      have h1 := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, ℂ))
        (g := extendByZero ((ofDivisor D).cover.U i) (s.1 i).1)
        (f := (chartAt ℂ v).symm) (x := c)
        (by simpa [hcv] using hmd_ext) hsymm_md
      rw [hcv] at h1
      simpa [Function.comp_def] using h1
    have hderiv_ext0 : deriv (fun z =>
        extendByZero ((ofDivisor D).cover.U i) (s.1 i).1 ((chartAt ℂ v).symm z)) c = 0 := by
      have hmf0' : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z =>
          extendByZero ((ofDivisor D).cover.U i) (s.1 i).1 ((chartAt ℂ v).symm z)) c = 0 := by
        rw [hcomp_deriv, hmf0]
        exact ContinuousLinearMap.zero_comp _
      have hfderiv0 : fderiv ℂ (fun z =>
          extendByZero ((ofDivisor D).cover.U i) (s.1 i).1 ((chartAt ℂ v).symm z)) c = 0 := by
        rw [mfderiv_eq_fderiv] at hmf0'
        exact hmf0'
      have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) hfderiv0
      simpa [fderiv_apply_one_eq_deriv] using h1
    have hderivR0 : deriv Rfun c = 0 := by
      rw [← hR_eq.deriv_eq]
      exact hderiv_ext0
    -- Analytic `Rfun` with `Rfun c = 0` and `deriv Rfun c = 0` has order ≥ 2.
    have hord_ge2 : (2 : WithTop ℤ) ≤ meromorphicOrderAt Rfun c := by
      by_contra hlt
      have hord_lt : meromorphicOrderAt Rfun c < 2 := lt_of_not_ge hlt
      have hord1 : meromorphicOrderAt Rfun c = (1 : ℤ) := by
        have hpos_m : (1 : WithTop ℤ) ≤ meromorphicOrderAt Rfun c := by
          rw [hordR]; exact WithTop.coe_le_coe.mpr hord_pos
        have hv1 : v.ord g = 1 := by
          have : (v.ord g : WithTop ℤ) < 2 := hordR ▸ hord_lt
          have hltZ : v.ord g < 2 := WithTop.coe_lt_coe.mp this
          omega
        rw [hordR, hv1]
      have hne0 := RiemannSurface.MeroField.deriv_ne_zero_of_analyticAt_meromorphicOrderAt_one
        hAnR hord1
      exact hne0 hderivR0
    have hord_g_ge2 : 2 ≤ v.ord g := by
      rw [hordR] at hord_ge2
      exact WithTop.coe_le_coe.mp hord_ge2
    rw [mem_riemannRochSpace_iff]
    intro w
    right
    by_cases hwv : w = v
    · subst w
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same]
      dsimp [g] at hord_g_ge2
      rw [v.ord_mul hf0 (d.localFn_ne_zero i), d.order_localFn i v hvi, hd_div] at hord_g_ge2
      change -(D v - 2) ≤ v.ord f.1
      omega
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hwv, sub_zero]
      exact ((mem_riemannRochSpace_iff).mp f.2 w).resolve_left hf0

/-- **`deg D ≥ 2g + 1` implies `O(D)` separates points.** -/
theorem separatesPoints_ofDivisor_of_deg_ge [HasCanonicalDivisor (K := ℂ) (F := F)]
    {D : Divisor ℂ F} (hdeg : 2 * (AlgebraicCurve.genus ℂ F : ℤ) + 1 ≤ Divisor.degree D) :
    SeparatesPoints (ofDivisor D) := by
  intro v w hvw
  obtain ⟨eta, heta⟩ := exists_ne (0 : Ω[F⁄ℂ])
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
  have hdegK : Divisor.degree (canonicalDivisorOf heta) =
      2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 :=
    degree_canonicalDivisor_eq_of_riemannRoch hpair.1 hpair.2 heta
  have hdeg1 : Divisor.degree (Finsupp.single v (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed v]; simp
  have hdeg2 : Divisor.degree (Finsupp.single w (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed w]; simp
  let D1 : Divisor ℂ F := D - Finsupp.single v 1
  let D2 : Divisor ℂ F := D1 - Finsupp.single w 1
  have hneg1 : Divisor.degree (canonicalDivisorOf heta - D1) < 0 := by
    dsimp [D1]; rw [map_sub, map_sub, hdegK, hdeg1]; linarith
  have hneg2 : Divisor.degree (canonicalDivisorOf heta - D2) < 0 := by
    dsimp [D2, D1]; rw [map_sub, map_sub, map_sub, hdegK, hdeg1, hdeg2]; linarith
  have hRR1 := hpair.1 heta D1
  have hRR2 := hpair.1 heta D2
  simp only [ell_eq_zero_of_degree_neg hneg1, Nat.cast_zero, sub_zero] at hRR1
  simp only [ell_eq_zero_of_degree_neg hneg2, Nat.cast_zero, sub_zero] at hRR2
  have hdegD1 : Divisor.degree D1 = Divisor.degree D - 1 := by
    dsimp [D1]; rw [map_sub, hdeg1]
  have hdegD2 : Divisor.degree D2 = Divisor.degree D - 2 := by
    dsimp [D2, D1]; rw [map_sub, map_sub, hdeg1, hdeg2]; ring
  rw [hdegD1] at hRR1
  rw [hdegD2] at hRR2
  have hlt : ell D2 < ell D1 := by omega
  have hsub_ne : ∃ f : riemannRochSpace D1, f.1 ∉ riemannRochSpace D2 := by
    by_contra hnone
    push Not at hnone
    let emb : riemannRochSpace D1 →ₗ[ℂ] riemannRochSpace D2 :=
      { toFun := fun f => ⟨f.1, hnone f⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := by
      intro x y h
      apply Subtype.ext
      have hv : (emb x).1 = (emb y).1 := congrArg (fun z : riemannRochSpace D2 => z.1) h
      simpa [emb] using hv
    have hle : ell D1 ≤ ell D2 := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨f, hf_not⟩ := hsub_ne
  have hfD : f.1 ∈ riemannRochSpace D := by
    rw [mem_riemannRochSpace_iff]
    intro u
    rcases (mem_riemannRochSpace_iff).mp f.2 u with h0 | hu
    · exact Or.inl h0
    · refine Or.inr ?_
      by_cases huv : u = v
      · subst huv
        simp only [D1, Finsupp.sub_apply, Finsupp.single_eq_same] at hu
        omega
      · simp [D1, Finsupp.sub_apply, Ne.symm huv] at hu
        exact hu
  let s : H0 (ofDivisor D) := (ofDivisorH0Equiv D).symm ⟨f.1, hfD⟩
  refine ⟨s, ?_, ?_⟩
  · change s ∈ vanishingSubmodule (ofDivisor D) v
    rw [mem_vanishingSubmodule_ofDivisor_iff]
    simp only [s, LinearEquiv.apply_symm_apply]
    exact f.2
  · intro hsw
    have hsw' : s ∈ vanishingSubmodule (ofDivisor D) w := hsw
    rw [mem_vanishingSubmodule_ofDivisor_iff] at hsw'
    have hf_w : f.1 ∈ riemannRochSpace (D - Finsupp.single w 1) := by
      simpa [s] using hsw'
    apply hf_not
    rw [mem_riemannRochSpace_iff]
    intro u
    by_cases hf0 : f.1 = 0
    · exact Or.inl hf0
    · refine Or.inr ?_
      by_cases huw : u = w
      · subst u
        have h1 := ((mem_riemannRochSpace_iff).mp hf_w w).resolve_left hf0
        simp only [D2, D1, Finsupp.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hvw), sub_zero] at h1 ⊢
        exact h1
      · have h1 := ((mem_riemannRochSpace_iff).mp f.2 u).resolve_left hf0
        simp only [D2, D1, Finsupp.sub_apply, Finsupp.single_eq_of_ne huw, sub_zero]
          at h1 ⊢
        exact h1

/-- **`deg D ≥ 2g + 1` implies `O(D)` separates tangents.** -/
theorem separatesTangents_ofDivisor_of_deg_ge [HasCanonicalDivisor (K := ℂ) (F := F)]
    {D : Divisor ℂ F} (hdeg : 2 * (AlgebraicCurve.genus ℂ F : ℤ) + 1 ≤ Divisor.degree D) :
    SeparatesTangents (ofDivisor D) := by
  intro v
  obtain ⟨eta, heta⟩ := exists_ne (0 : Ω[F⁄ℂ])
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
  have hdegK : Divisor.degree (canonicalDivisorOf heta) =
      2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 :=
    degree_canonicalDivisor_eq_of_riemannRoch hpair.1 hpair.2 heta
  have hdeg1 : Divisor.degree (Finsupp.single v (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed v]; simp
  have hdeg2 : Divisor.degree (Finsupp.single v (2 : ℤ)) = 2 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed v]; simp
  let D1 : Divisor ℂ F := D - Finsupp.single v 1
  let D2 : Divisor ℂ F := D - Finsupp.single v 2
  have hneg1 : Divisor.degree (canonicalDivisorOf heta - D1) < 0 := by
    dsimp [D1]; rw [map_sub, map_sub, hdegK, hdeg1]; linarith
  have hneg2 : Divisor.degree (canonicalDivisorOf heta - D2) < 0 := by
    dsimp [D2]; rw [map_sub, map_sub, hdegK, hdeg2]; linarith
  have hRR1 := hpair.1 heta D1
  have hRR2 := hpair.1 heta D2
  simp only [ell_eq_zero_of_degree_neg hneg1, Nat.cast_zero, sub_zero] at hRR1
  simp only [ell_eq_zero_of_degree_neg hneg2, Nat.cast_zero, sub_zero] at hRR2
  have hdegD1 : Divisor.degree D1 = Divisor.degree D - 1 := by
    dsimp [D1]; rw [map_sub, hdeg1]
  have hdegD2 : Divisor.degree D2 = Divisor.degree D - 2 := by
    dsimp [D2]; rw [map_sub, hdeg2]
  rw [hdegD1] at hRR1
  rw [hdegD2] at hRR2
  have hlt : ell D2 < ell D1 := by omega
  have hsub_ne : ∃ f : riemannRochSpace D1, f.1 ∉ riemannRochSpace D2 := by
    by_contra hnone
    push Not at hnone
    let emb : riemannRochSpace D1 →ₗ[ℂ] riemannRochSpace D2 :=
      { toFun := fun f => ⟨f.1, hnone f⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := by
      intro x y h
      apply Subtype.ext
      have hv : (emb x).1 = (emb y).1 := congrArg (fun z : riemannRochSpace D2 => z.1) h
      simpa [emb] using hv
    have hle : ell D1 ≤ ell D2 := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨f, hf_not⟩ := hsub_ne
  have hfD : f.1 ∈ riemannRochSpace D := by
    rw [mem_riemannRochSpace_iff]
    intro u
    rcases (mem_riemannRochSpace_iff).mp f.2 u with h0 | hu
    · exact Or.inl h0
    · refine Or.inr ?_
      by_cases huv : u = v
      · subst huv
        simp only [D1, Finsupp.sub_apply, Finsupp.single_eq_same] at hu
        omega
      · simp [D1, Finsupp.sub_apply, Ne.symm huv] at hu
        exact hu
  let s : H0 (ofDivisor D) := (ofDivisorH0Equiv D).symm ⟨f.1, hfD⟩
  refine ⟨s, ?_, ?_⟩
  · change s ∈ vanishingSubmodule (ofDivisor D) v
    rw [mem_vanishingSubmodule_ofDivisor_iff]
    simp only [s, LinearEquiv.apply_symm_apply]
    exact f.2
  · intro hs2
    have h2 := mem_sub_two_of_vanishesToOrderTwoAt D v s hs2
    apply hf_not
    simpa [D2, s] using h2

/-- **`deg D ≥ 2g + 1` implies `O(D)` is very ample.** -/
theorem isVeryAmple_ofDivisor_of_deg_ge [HasCanonicalDivisor (K := ℂ) (F := F)]
    {D : Divisor ℂ F} (hdeg : 2 * (AlgebraicCurve.genus ℂ F : ℤ) + 1 ≤ Divisor.degree D) :
    IsVeryAmple (ofDivisor D) :=
  ⟨isBasepointFree_ofDivisor_of_deg_ge (by linarith),
   separatesPoints_ofDivisor_of_deg_ge hdeg,
   separatesTangents_ofDivisor_of_deg_ge hdeg⟩

/-- **Pluricanonical embedding theorem:** for any curve of genus `g ≥ 2`, `O(3 K)` is very ample. -/
theorem isVeryAmple_canonical_three_of_genus_ge_two [HasCanonicalDivisor (K := ℂ) (F := F)]
    (hg : 2 ≤ AlgebraicCurve.genus ℂ F) {eta : Ω[F⁄ℂ]} (heta : eta ≠ 0) :
    IsVeryAmple (ofDivisor (3 • canonicalDivisorOf heta)) := by
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
  have hdegK : Divisor.degree (canonicalDivisorOf heta) =
      2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 :=
    degree_canonicalDivisor_eq_of_riemannRoch hpair.1 hpair.2 heta
  apply isVeryAmple_ofDivisor_of_deg_ge
  rw [map_nsmul, hdegK, nsmul_eq_mul]
  have hg' : (2 : ℤ) ≤ AlgebraicCurve.genus ℂ F := by exact_mod_cast hg
  have h3 : ((3 : ℕ) : ℤ) * (2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2) =
      6 * (AlgebraicCurve.genus ℂ F : ℤ) - 6 := by push_cast; ring
  rw [h3]
  linarith

end PlaceVeryAmple

end RiemannSurface.LineBundle

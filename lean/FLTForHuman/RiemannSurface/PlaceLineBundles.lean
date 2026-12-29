module

public import FLTForHuman.RiemannSurface.LineBundleGeometry
public import FLTForHuman.RiemannSurface.AnalyticRR
public import FLTForHuman.RiemannSurface.Weierstrass
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
public import FLTForHuman.AlgebraicCurve.ResidueTheorem.FromFunctionField

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.LineBundle

open RiemannSurface.Sheaf
open AlgebraicCurve

section PlaceBundles

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

private noncomputable def coverIdxPlace (𝒰 : FiniteCover (Place ℂ F)) (P : Place ℂ F) :
    Fin 𝒰.n :=
  Classical.choose (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

private lemma coverIdxPlace_mem (𝒰 : FiniteCover (Place ℂ F)) (P : Place ℂ F) :
    P ∈ 𝒰.U (coverIdxPlace 𝒰 P) :=
  Classical.choose_spec (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

/-! ## Bundled divisor line bundles on `Place ℂ F` -/

/-- The bundled holomorphic line bundle `O(D)` on `Place ℂ F` for `D : Divisor ℂ F`. -/
noncomputable abbrev ofDivisor (D : Divisor ℂ F) : HoloLineBundle (Place ℂ F) :=
  ⟨(DivisorBundleData.ofDivisor D).1,
    bundleOfDivisor (DivisorBundleData.ofDivisor D).1 (DivisorBundleData.ofDivisor D).2⟩

/-- `H⁰(Place ℂ F, O(D)) ≃ₗ[ℂ] L(D)`. -/
noncomputable def ofDivisorH0Equiv (D : Divisor ℂ F) :
    H0 (ofDivisor D) ≃ₗ[ℂ] riemannRochSpace D :=
  (riemannRochSpaceEquivSectionSpace (DivisorBundleData.ofDivisor D).2).symm

@[simp]
theorem finrank_H0_ofDivisor (D : Divisor ℂ F) :
    Module.finrank ℂ (H0 (ofDivisor D)) = ell D :=
  (ofDivisorH0Equiv D).finrank_eq

/-- On `Place ℂ F`, `0 < v.ord g` implies `v.evalAt g = 0`. -/
private lemma evalAt_eq_zero_of_ord_pos {v : Place ℂ F} {g : F} (hg : g ≠ 0)
    (hpos : 0 < v.ord g) : v.evalAt g = 0 := by
  have hmem : g ∈ v.toValuationSubring := v.mem_of_ord_nonneg hg (le_of_lt hpos)
  have hAn : AnalyticAt ℂ (fun z => Place.evalAt ((chartAt ℂ v).symm z) g)
      ((chartAt ℂ v) v) :=
    AlgebraicCurve.Place.analyticAt_evalAt_extChartAt_symm_of_mem F (chartsRead F) v hmem
  have hord : meromorphicOrderAt (fun z => Place.evalAt ((chartAt ℂ v).symm z) g)
      ((chartAt ℂ v) v) = (v.ord g : WithTop ℤ) :=
    (chartsRead F g hg v).2
  have hAnalNe : analyticOrderAt (fun z => Place.evalAt ((chartAt ℂ v).symm z) g)
      ((chartAt ℂ v) v) ≠ 0 := by
    intro h0
    have hmap := hAn.meromorphicOrderAt_eq
    rw [h0, hord] at hmap
    have hzero : ((v.ord g : ℤ) : WithTop ℤ) = (0 : WithTop ℤ) := by
      simpa using hmap.symm
    have hiz : v.ord g = 0 := WithTop.coe_inj.mp hzero
    omega
  have hz := apply_eq_zero_of_analyticOrderAt_ne_zero hAnalNe
  simpa [(chartAt ℂ v).left_inv (mem_chart_source ℂ v)] using hz

/-! ## Additivity & duality of `ofDivisor` via `BundleEquiv` -/

lemma ord_add_ratio_eq_zero (D₁ D₂ : Divisor ℂ F)
    (i : Fin (ofDivisor (D₁ + D₂)).cover.n)
    (j : Fin (tensor (ofDivisor D₁) (ofDivisor D₂)).cover.n)
    {q : Place ℂ F}
    (hq : q ∈ ((ofDivisor (D₁ + D₂)).cover.U i ⊓
      (tensor (ofDivisor D₁) (ofDivisor D₂)).cover.U j : Opens (Place ℂ F))) :
    let d₁₂ := (DivisorBundleData.ofDivisor (D₁ + D₂)).2
    let d₁ := (DivisorBundleData.ofDivisor D₁).2
    let d₂ := (DivisorBundleData.ofDivisor D₂).2
    let pj := finProdFinEquiv.symm j
    q.ord (d₁₂.localFn i / (d₁.localFn pj.1 * d₂.localFn pj.2)) = 0 := by
  intro d₁₂ d₁ d₂ pj
  have hne₁₂ := d₁₂.localFn_ne_zero i
  have hne₁ := d₁.localFn_ne_zero pj.1
  have hne₂ := d₂.localFn_ne_zero pj.2
  rw [ord_div q hne₁₂ (mul_ne_zero hne₁ hne₂), q.ord_mul hne₁ hne₂,
    d₁₂.order_localFn i q hq.1, d₁.order_localFn pj.1 q hq.2.1,
    d₂.order_localFn pj.2 q hq.2.2]
  change (D₁ + D₂) q - (D₁ q + D₂ q) = 0
  simp

/-- `O(D₁ + D₂) ≃ O(D₁) ⊗ O(D₂)` as bundled holomorphic line bundles. -/
noncomputable def ofDivisorAddEquiv (D₁ D₂ : Divisor ℂ F) :
    BundleEquiv (ofDivisor (D₁ + D₂)) (tensor (ofDivisor D₁) (ofDivisor D₂)) :=
  let d₁₂ := (DivisorBundleData.ofDivisor (D₁ + D₂)).2
  let d₁ := (DivisorBundleData.ofDivisor D₁).2
  let d₂ := (DivisorBundleData.ofDivisor D₂).2
  { ψ := fun i j =>
      let pj := finProdFinEquiv.symm j
      let r : F := d₁₂.localFn i / (d₁.localFn pj.1 * d₂.localFn pj.2)
      unitHoloOfNonzero
        (holoOfRegular _ r (fun q hq => (ord_add_ratio_eq_zero D₁ D₂ i j hq).ge))
        (fun x => Place.evalAt_ne_zero x.1 (Place.isRational_of_isCurveOver x.1)
          (div_ne_zero (d₁₂.localFn_ne_zero i)
            (mul_ne_zero (d₁.localFn_ne_zero pj.1) (d₂.localFn_ne_zero pj.2)))
          (ord_add_ratio_eq_zero D₁ D₂ i j x.2))
    compat_left := fun i i' j x => by
      let pj := finProdFinEquiv.symm j
      let q : Place ℂ F := x.1
      let a : F := d₁₂.localFn i / (d₁.localFn pj.1 * d₂.localFn pj.2)
      let b : F := d₁₂.localFn i / d₁₂.localFn i'
      let c : F := d₁₂.localFn i' / (d₁.localFn pj.1 * d₂.localFn pj.2)
      have ha0 : q.ord a = 0 := ord_add_ratio_eq_zero D₁ D₂ i j ⟨x.2.1.1, x.2.2⟩
      have hb0 : q.ord b = 0 := d₁₂.ord_ratio_eq_zero i i' q x.2.1
      have hc0 : q.ord c = 0 := ord_add_ratio_eq_zero D₁ D₂ i' j ⟨x.2.1.2, x.2.2⟩
      have habc : a = b * c := by
        dsimp [a, b, c]
        field_simp [d₁₂.localFn_ne_zero i, d₁₂.localFn_ne_zero i',
          d₁.localFn_ne_zero pj.1, d₂.localFn_ne_zero pj.2]
      have hval : q.evalAt a = q.evalAt b * q.evalAt c := by
        rw [habc]
        exact evalAt_mul_of_ord_nonneg hb0.ge hc0.ge
      change q.evalAt a = ((d₁₂.transition i i').toMul.1 ⟨x.1, x.2.1⟩ : ℂ) * q.evalAt c
      erw [d₁₂.transition_toMul_apply]
      exact hval
    compat_right := fun i j j' x => by
      let pj := finProdFinEquiv.symm j
      let pj' := finProdFinEquiv.symm j'
      let q : Place ℂ F := x.1
      let a : F := d₁₂.localFn i / (d₁.localFn pj.1 * d₂.localFn pj.2)
      let b₁ : F := d₁.localFn pj.1 / d₁.localFn pj'.1
      let b₂ : F := d₂.localFn pj.2 / d₂.localFn pj'.2
      let c : F := d₁₂.localFn i / (d₁.localFn pj'.1 * d₂.localFn pj'.2)
      have ha0 : q.ord a = 0 := ord_add_ratio_eq_zero D₁ D₂ i j ⟨x.2.1, x.2.2.1⟩
      have hb₁0 : q.ord b₁ = 0 := d₁.ord_ratio_eq_zero pj.1 pj'.1 q ⟨x.2.2.1.1, x.2.2.2.1⟩
      have hb₂0 : q.ord b₂ = 0 := d₂.ord_ratio_eq_zero pj.2 pj'.2 q ⟨x.2.2.1.2, x.2.2.2.2⟩
      have habc : a * (b₁ * b₂) = c := by
        dsimp [a, b₁, b₂, c]
        field_simp [d₁₂.localFn_ne_zero i, d₁.localFn_ne_zero pj.1, d₁.localFn_ne_zero pj'.1,
          d₂.localFn_ne_zero pj.2, d₂.localFn_ne_zero pj'.2]
      have hbc0 : 0 ≤ q.ord (b₁ * b₂) := by
        rw [q.ord_mul (d₁.ratio_ne_zero pj.1 pj'.1) (d₂.ratio_ne_zero pj.2 pj'.2),
          hb₁0, hb₂0, add_zero]
      have hval : q.evalAt a * (q.evalAt b₁ * q.evalAt b₂) = q.evalAt c := by
        rw [← evalAt_mul_of_ord_nonneg hb₁0.ge hb₂0.ge,
          ← evalAt_mul_of_ord_nonneg ha0.ge hbc0, habc]
      have htr : (((tensor (ofDivisor D₁) (ofDivisor D₂)).bundle.transition j j').toMul.1
          ⟨x.1, x.2.2⟩ : ℂ) = q.evalAt b₁ * q.evalAt b₂ := by
        change (((unitHoloRes (X := Place ℂ F) _ (d₁.transition pj.1 pj'.1) +
          unitHoloRes (X := Place ℂ F) _ (d₂.transition pj.2 pj'.2) :
            UnitHolo (X := Place ℂ F) _).toMul.1 ⟨x.1, x.2.2⟩ : ℂ)) = _
        have hm : ∀ (u v : ↥(unitHoloSubgroup (X := Place ℂ F) _))
            (z : ↥((tensor (ofDivisor D₁) (ofDivisor D₂)).cover.U j ⊓
              (tensor (ofDivisor D₁) (ofDivisor D₂)).cover.U j')),
            ((u * v).1 z : ℂ) = (u.1 z : ℂ) * (v.1 z : ℂ) := fun _ _ _ => rfl
        erw [toMul_add, hm, unitHoloRes_toMul_apply, unitHoloRes_toMul_apply,
          d₁.transition_toMul_apply, d₂.transition_toMul_apply]
      change q.evalAt a * (((tensor (ofDivisor D₁) (ofDivisor D₂)).bundle.transition j j').toMul.1
        ⟨x.1, x.2.2⟩ : ℂ) = q.evalAt c
      rw [htr]
      exact hval }

lemma ord_neg_prod_eq_zero (D : Divisor ℂ F)
    (i : Fin (ofDivisor (-D)).cover.n) (j : Fin (dual (ofDivisor D)).cover.n)
    {q : Place ℂ F}
    (hq : q ∈ ((ofDivisor (-D)).cover.U i ⊓
      (dual (ofDivisor D)).cover.U j : Opens (Place ℂ F))) :
    let dneg := (DivisorBundleData.ofDivisor (-D)).2
    let d := (DivisorBundleData.ofDivisor D).2
    q.ord (dneg.localFn i * d.localFn j) = 0 := by
  intro dneg d
  rw [q.ord_mul (dneg.localFn_ne_zero i) (d.localFn_ne_zero j),
    dneg.order_localFn i q hq.1, d.order_localFn j q hq.2]
  change (-D) q + D q = 0
  simp

/-- `O(-D) ≃ O(D)⁻¹` as bundled holomorphic line bundles. -/
noncomputable def ofDivisorNegEquiv (D : Divisor ℂ F) :
    BundleEquiv (ofDivisor (-D)) (dual (ofDivisor D)) :=
  let dneg := (DivisorBundleData.ofDivisor (-D)).2
  let d := (DivisorBundleData.ofDivisor D).2
  { ψ := fun i j =>
      let r : F := dneg.localFn i * d.localFn j
      unitHoloOfNonzero
        (holoOfRegular _ r (fun q hq => (ord_neg_prod_eq_zero D i j hq).ge))
        (fun x => Place.evalAt_ne_zero x.1 (Place.isRational_of_isCurveOver x.1)
          (mul_ne_zero (dneg.localFn_ne_zero i) (d.localFn_ne_zero j))
          (ord_neg_prod_eq_zero D i j x.2))
    compat_left := fun i i' j x => by
      let q : Place ℂ F := x.1
      let a : F := dneg.localFn i * d.localFn j
      let b : F := dneg.localFn i / dneg.localFn i'
      let c : F := dneg.localFn i' * d.localFn j
      have hb0 : q.ord b = 0 := dneg.ord_ratio_eq_zero i i' q x.2.1
      have hc0 : q.ord c = 0 := ord_neg_prod_eq_zero D i' j ⟨x.2.1.2, x.2.2⟩
      have habc : a = b * c := by
        dsimp [a, b, c]
        field_simp [dneg.localFn_ne_zero i, dneg.localFn_ne_zero i', d.localFn_ne_zero j]
      have hval : q.evalAt a = q.evalAt b * q.evalAt c := by
        rw [habc]
        exact evalAt_mul_of_ord_nonneg hb0.ge hc0.ge
      change q.evalAt a = ((dneg.transition i i').toMul.1 ⟨x.1, x.2.1⟩ : ℂ) * q.evalAt c
      erw [dneg.transition_toMul_apply]
      exact hval
    compat_right := fun i j j' x => by
      let q : Place ℂ F := x.1
      let a : F := dneg.localFn i * d.localFn j
      let b : F := d.localFn j' / d.localFn j
      let c : F := dneg.localFn i * d.localFn j'
      have ha0 : q.ord a = 0 := ord_neg_prod_eq_zero D i j ⟨x.2.1, x.2.2.1⟩
      have hb0 : q.ord b = 0 := d.ord_ratio_eq_zero j' j q ⟨x.2.2.2, x.2.2.1⟩
      have habc : a * b = c := by
        dsimp [a, b, c]
        field_simp [dneg.localFn_ne_zero i, d.localFn_ne_zero j, d.localFn_ne_zero j']
      have hval : q.evalAt a * q.evalAt b = q.evalAt c := by
        rw [← evalAt_mul_of_ord_nonneg ha0.ge hb0.ge, habc]
      have htr : (((dual (ofDivisor D)).bundle.transition j j').toMul.1 ⟨x.1, x.2.2⟩ : ℂ) =
          q.evalAt b := by
        change ((d.transition j j').toMul.1 ⟨x.1, x.2.2⟩ : ℂ)⁻¹ = q.evalAt b
        erw [d.transition_toMul_apply]
        have hr0 : q.ord (d.localFn j / d.localFn j') = 0 :=
          d.ord_ratio_eq_zero j j' q x.2.2
        have hinv : q.evalAt (d.localFn j / d.localFn j')⁻¹ =
            (q.evalAt (d.localFn j / d.localFn j'))⁻¹ :=
          q.evalAt_inv (Place.isRational_of_isCurveOver q) (d.ratio_ne_zero j j') hr0
        rw [← hinv]
        congr 1
        dsimp [b]
        field_simp [d.localFn_ne_zero j, d.localFn_ne_zero j']
      change q.evalAt a * (((dual (ofDivisor D)).bundle.transition j j').toMul.1
        ⟨x.1, x.2.2⟩ : ℂ) = q.evalAt c
      rw [htr]
      exact hval }

/-! ## Vanishing, Riemann–Roch, and basepoint-freeness on `ofDivisor` -/

/-- Under `ofDivisorH0Equiv D`, sections vanishing at `v` are precisely `L(D - [v])`. -/
theorem mem_vanishingSubmodule_ofDivisor_iff (D : Divisor ℂ F) (v : Place ℂ F)
    (s : H0 (ofDivisor D)) :
    s ∈ vanishingSubmodule (ofDivisor D) v ↔
      (ofDivisorH0Equiv D s).1 ∈ riemannRochSpace (D - Finsupp.single v 1) := by
  let d := (DivisorBundleData.ofDivisor D).2
  let f : riemannRochSpace D := ofDivisorH0Equiv D s
  have hs_eq : riemannRochSpaceToSectionSpace (ofDivisor D).cover d f = s :=
    (riemannRochSpaceEquivSectionSpace d).apply_symm_apply s
  nth_rw 1 [← hs_eq]
  let i := coverIdxPlace (ofDivisor D).cover v
  have hvi : v ∈ (ofDivisor D).cover.U i := coverIdxPlace_mem (ofDivisor D).cover v
  change vanishesAt (ofDivisor D) (riemannRochSpaceToSectionSpace (ofDivisor D).cover d f) v ↔
    f.1 ∈ riemannRochSpace (D - Finsupp.single v 1)
  erw [vanishesAt_iff_mem (ofDivisor D) _ i hvi, riemannRochSpaceToSectionSpace_apply]
  by_cases hf0 : f.1 = 0
  · simp [hf0, Place.evalAt_zero]
  · have hprod_ord : v.ord (f.1 * d.localFn i) = v.ord f.1 + D v := by
      rw [v.ord_mul hf0 (d.localFn_ne_zero i), d.order_localFn i v hvi]
      rfl
    have hprod_ne : f.1 * d.localFn i ≠ 0 := mul_ne_zero hf0 (d.localFn_ne_zero i)
    constructor
    · intro hev
      rw [mem_riemannRochSpace_iff]
      intro w
      right
      by_cases hwv : w = v
      · subst w
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same]
        by_contra hnot
        have heq0 : v.ord (f.1 * d.localFn i) = 0 := by
          have h1 : -(D v) ≤ v.ord f.1 := ((mem_riemannRochSpace_iff).mp f.2 v).resolve_left hf0
          omega
        exact Place.evalAt_ne_zero v (Place.isRational_of_isCurveOver v) hprod_ne heq0 hev
      · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hwv, sub_zero]
        exact ((mem_riemannRochSpace_iff).mp f.2 w).resolve_left hf0
    · intro hf_sub
      have hle_v : -(D v - 1) ≤ v.ord f.1 := by
        have h := ((mem_riemannRochSpace_iff).mp hf_sub v).resolve_left hf0
        simpa [Finsupp.sub_apply, Finsupp.single_eq_same] using h
      have hpos : 0 < v.ord (f.1 * d.localFn i) := by
        rw [hprod_ord]
        omega
      exact evalAt_eq_zero_of_ord_pos hprod_ne hpos

/-- `vanishingSubmodule (ofDivisor D) v ≃ₗ[ℂ] L(D - [v])`. -/
noncomputable def vanishingSubmoduleOfDivisorEquiv (D : Divisor ℂ F) (v : Place ℂ F) :
    vanishingSubmodule (ofDivisor D) v ≃ₗ[ℂ]
      riemannRochSpace (D - Finsupp.single v 1) where
  toFun s := ⟨(ofDivisorH0Equiv D s.1).1,
    (mem_vanishingSubmodule_ofDivisor_iff D v s.1).mp s.2⟩
  invFun f := ⟨(ofDivisorH0Equiv D).symm ⟨f.1, by
    rw [mem_riemannRochSpace_iff]
    intro w
    rcases (mem_riemannRochSpace_iff).mp f.2 w with h0 | hw
    · exact Or.inl h0
    · refine Or.inr ?_
      by_cases hwv : w = v
      · subst w
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hw
        omega
      · simp [Ne.symm hwv] at hw
        exact hw⟩,
    by
      rw [mem_vanishingSubmodule_ofDivisor_iff]
      simp⟩
  map_add' s t := by apply Subtype.ext; simp
  map_smul' c s := by apply Subtype.ext; simp
  left_inv s := by apply Subtype.ext; simp
  right_inv f := by apply Subtype.ext; simp

@[simp]
theorem finrank_vanishingSubmodule_ofDivisor (D : Divisor ℂ F) (v : Place ℂ F) :
    Module.finrank ℂ (vanishingSubmodule (ofDivisor D) v) =
      ell (D - Finsupp.single v 1) :=
  (vanishingSubmoduleOfDivisorEquiv D v).finrank_eq

/-- Negative-degree vanishing for `H⁰(Place ℂ F, O(D))`. -/
theorem subsingleton_H0_ofDivisor_of_deg_neg [HasCanonicalDivisor (K := ℂ) (F := F)]
    {D : Divisor ℂ F} (hdeg : Divisor.degree D < 0) :
    Subsingleton (H0 (ofDivisor D)) := by
  have hell : ell D = 0 := ell_eq_zero_of_degree_neg hdeg
  have hfin : Module.finrank ℂ (H0 (ofDivisor D)) = 0 := by
    rw [finrank_H0_ofDivisor, hell]
  have : FiniteDimensional ℂ (H0 (ofDivisor D)) := by
    rw [← finrank_H0_ofDivisor] at hell
    exact (ofDivisorH0Equiv D).symm.finiteDimensional
  exact Module.finrank_zero_iff.mp hfin

/-- Line-bundle Riemann–Roch for `O(D)` on `Place ℂ F`. -/
theorem riemannRoch_ofDivisor [HasCanonicalDivisor (K := ℂ) (F := F)]
    (D : Divisor ℂ F) {eta : Ω[F⁄ℂ]} (heta : eta ≠ 0) :
    (Module.finrank ℂ (H0 (ofDivisor D)) : ℤ) -
        (Module.finrank ℂ (H0 (ofDivisor (canonicalDivisorOf heta - D))) : ℤ) =
      Divisor.degree D + 1 - (AlgebraicCurve.genus ℂ F : ℤ) := by
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
  have hRR := hpair.1 heta D
  rw [finrank_H0_ofDivisor, finrank_H0_ofDivisor]
  exact hRR

/-- **Sturm vanishing on `Place ℂ F`** (the Layer 1 transport of
`sturm_vanishing`): a nonzero `f ∈ L(D)` cannot have place order strictly exceeding
`deg D - D(v)`.  This is the analytic Sturm statement written directly on the place
divisors of `F`; via `MeroFieldBridge`'s order dictionary
(`chartsRead`/`orderAt_eq_placeAt_ord`) it is the same statement as
`sturm_vanishing` on the analytic surface attached to `F`, with no modular-curve
assumptions. -/
theorem sturm_vanishing_place (D : Divisor ℂ F) (v : Place ℂ F) (f : F)
    (hf : f ∈ riemannRochSpace D)
    (hord : (Divisor.degree D - D v : ℤ) < v.ord f) : f = 0 := by
  by_contra hf0
  let m : ℤ := Divisor.degree D + 1
  let D' : Divisor ℂ F := D - Finsupp.single v m
  have hfD' : f ∈ riemannRochSpace D' := by
    rw [mem_riemannRochSpace_iff]
    intro w
    right
    by_cases hwv : w = v
    · subst hwv
      simp only [D', Finsupp.sub_apply, Finsupp.single_eq_same, m]
      omega
    · have hw := ((mem_riemannRochSpace_iff.mp hf) w).resolve_left hf0
      simp only [D', Finsupp.sub_apply, Finsupp.single_eq_of_ne hwv, sub_zero]
      exact hw
  have hdeg_single : Divisor.degree (Finsupp.single v m) = m := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed v]
    simp
  have hdegD' : Divisor.degree D' < 0 := by
    rw [map_sub, hdeg_single]
    dsimp [m]
    linarith
  have hell0 : ell D' = 0 := ell_eq_zero_of_degree_neg hdegD'
  have hsub : Subsingleton (riemannRochSpace D') := Module.finrank_zero_iff.mp hell0
  have hfzero : (⟨f, hfD'⟩ : riemannRochSpace D') = 0 := Subsingleton.elim _ _
  exact hf0 (congrArg Subtype.val hfzero)

/-- **Sturm vanishing for regular differentials.** If a regular differential has
order strictly exceeding `2g - 2` at a place `v`, it is zero.  Write a regular
differential as `f • η₀` for a nonzero canonical differential `η₀`; then
`f ∈ L(canonicalDivisorOf η₀)` and `sturm_vanishing_place` at
`D = canonicalDivisorOf η₀` forces `f = 0`. -/
theorem eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two
    {η : Ω[F⁄ℂ]} (hη : η ∈ regularDifferentials ℂ F) (v : Place ℂ F)
    (hgt : 2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 < v.ordDifferential η) : η = 0 := by
  by_cases hη0 : η = 0
  · exact hη0
  obtain ⟨η₀, hη₀⟩ := exists_ne (0 : Ω[F⁄ℂ])
  obtain ⟨f, hfω⟩ :=
    AlgebraicCurve.RegularDifferentialsFinrank.exists_smul_eq (K := ℂ) (F := F) hη₀ η
  have hf0 : f ≠ 0 := by
    intro hf
    apply hη0
    rw [← hfω, hf, zero_smul]
  have hfmem : f ∈ riemannRochSpace (canonicalDivisorOf hη₀) := by
    rw [← AlgebraicCurve.RegularDifferentialsFinrank.smul_mem_regularDifferentials_iff
      (K := ℂ) (F := F) hη₀ f]
    rwa [hfω]
  have hdegK : Divisor.degree (canonicalDivisorOf hη₀) =
      2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 := by
    have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
    exact degree_canonicalDivisor_eq_of_riemannRoch hpair.1 hpair.2 hη₀
  have hord_smul : v.ordDifferential η = v.ord f + canonicalDivisorOf hη₀ v := by
    rw [← hfω, canonicalDivisorOf_apply hη₀]
    exact v.ordDifferential_smul hf0 (v.differentialCoeff_ne_zero hη₀)
  have hordf : (Divisor.degree (canonicalDivisorOf hη₀) -
      (canonicalDivisorOf hη₀) v : ℤ) < v.ord f := by
    omega
  exact absurd (sturm_vanishing_place (canonicalDivisorOf hη₀) v f hfmem hordf) hf0

/-- Basepoint-freeness criterion: `deg D ≥ 2g` implies `O(D)` is basepoint-free. -/
theorem isBasepointFree_ofDivisor_of_deg_ge [HasCanonicalDivisor (K := ℂ) (F := F)]
    {D : Divisor ℂ F} (hdeg : 2 * (AlgebraicCurve.genus ℂ F : ℤ) ≤ Divisor.degree D) :
    IsBasepointFree (ofDivisor D) := by
  intro v
  obtain ⟨eta, heta⟩ := exists_ne (0 : Ω[F⁄ℂ])
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := F)
  have hdegK : Divisor.degree (canonicalDivisorOf heta) =
      2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 :=
    degree_canonicalDivisor_eq_of_riemannRoch hpair.1 hpair.2 heta
  have hdeg_v : Divisor.degree (Finsupp.single v (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed v]
    simp
  have hneg1 : Divisor.degree (canonicalDivisorOf heta - D) < 0 := by
    rw [map_sub, hdegK]; linarith
  have hneg2 : Divisor.degree (canonicalDivisorOf heta - (D - Finsupp.single v 1)) < 0 := by
    rw [map_sub, map_sub, hdegK, hdeg_v]; linarith
  have hRR1 := hpair.1 heta D
  have hRR2 := hpair.1 heta (D - Finsupp.single v 1)
  simp only [ell_eq_zero_of_degree_neg hneg1, Nat.cast_zero, sub_zero] at hRR1
  simp only [ell_eq_zero_of_degree_neg hneg2, Nat.cast_zero, sub_zero, map_sub, hdeg_v] at hRR2
  have hlt : Module.finrank ℂ (vanishingSubmodule (ofDivisor D) v) <
      Module.finrank ℂ (H0 (ofDivisor D)) := by
    rw [finrank_vanishingSubmodule_ofDivisor, finrank_H0_ofDivisor]
    omega
  by_contra hnone
  push Not at hnone
  have htop : vanishingSubmodule (ofDivisor D) v = ⊤ := by
    rw [eq_top_iff]
    intro s _
    exact hnone s
  have heq : Module.finrank ℂ (vanishingSubmodule (ofDivisor D) v) =
      Module.finrank ℂ (H0 (ofDivisor D)) := by
    rw [htop, finrank_top]
  omega

end PlaceBundles

/-! ## Sturm vanishing on a compact Riemann surface `X` -/

section SturmOnX

open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- **Sturm vanishing (universal geometric form):** no nonzero section of `L(mapDivisor D)`
can vanish at `P` to order strictly exceeding `analyticDegree D - D P`. -/
theorem sturm_vanishing (D : AnalyticDivisor X) (P : X)
    (f : riemannRochSpace (mapDivisor D)) (hf : (f : MeroField X) ≠ 0)
    (hord : ((analyticDegree D - D P : ℤ) : WithTop ℤ) < orderAt P (f : MeroField X)) :
    False := by
  have hD_le : ∀ Q : X, -(D Q) ≤ (placeAt Q).ord (f : MeroField X) := by
    intro Q
    have h1 := orderAt_ge_of_mem_riemannRochSpace_mapDivisor D f.2 Q
    rw [orderAt_eq_placeAt_ord Q hf] at h1
    exact_mod_cast h1
  have hP_lt : analyticDegree D - D P < (placeAt P).ord (f : MeroField X) := by
    rw [orderAt_eq_placeAt_ord P hf] at hord
    exact_mod_cast hord
  let m : ℤ := analyticDegree D + 1
  let D' : Divisor ℂ (MeroField X) := mapDivisor D - Finsupp.single (placeAt P) m
  have hfD' : (f : MeroField X) ∈ riemannRochSpace D' := by
    rw [mem_riemannRochSpace_iff]
    intro v
    right
    by_cases hvp : v = placeAt P
    · subst hvp
      simp only [D', Finsupp.sub_apply, mapDivisor_placeAt, Finsupp.single_eq_same, m]
      omega
    · have hQ : ∃ Q : X, placeAt Q = v := toPlace_surjective v
      rcases hQ with ⟨Q, rfl⟩
      dsimp only [D']
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hvp, sub_zero, mapDivisor_placeAt]
      exact hD_le Q
  have hdeg_single : Divisor.degree (Finsupp.single (placeAt P) m) = m := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed (placeAt P)]
    simp
  have hdegD' : Divisor.degree D' < 0 := by
    rw [map_sub, mapDivisor_degree, hdeg_single]
    dsimp [m]
    linarith
  have hell0 : ell D' = 0 := ell_eq_zero_of_degree_neg hdegD'
  have hsub : Subsingleton (riemannRochSpace D') := Module.finrank_zero_iff.mp hell0
  have hf0 : (⟨(f : MeroField X), hfD'⟩ : riemannRochSpace D') = 0 := Subsingleton.elim _ _
  exact hf (congrArg Subtype.val hf0)

/-- **Sturm vanishing (effective/nonnegative at `P`):** when `0 ≤ D P` (e.g. `D` is effective),
no nonzero section of `L(mapDivisor D)` has order strictly exceeding `analyticDegree D` at `P`. -/
theorem sturm_vanishing_of_nonneg (D : AnalyticDivisor X) (P : X) (hDP : 0 ≤ D P)
    (f : riemannRochSpace (mapDivisor D)) (hf : (f : MeroField X) ≠ 0)
    (hord : (analyticDegree D : WithTop ℤ) < orderAt P (f : MeroField X)) :
    False :=
  sturm_vanishing D P f hf
    (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith)) hord)

end SturmOnX

end RiemannSurface.LineBundle

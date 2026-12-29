module

public import FLTForHuman.RiemannSurface.RiemannSphere
public import FLTForHuman.RiemannSurface.PlaceLineBundles

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter

namespace RiemannSurface.LineBundle

open RiemannSurface.Sheaf
open RiemannSurface.RiemannSphere

section GeneralPencil

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

noncomputable def coverIndexPencil (𝒰 : FiniteCover X) (P : X) : Fin 𝒰.n :=
  Classical.choose (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

lemma coverIndexPencil_mem (𝒰 : FiniteCover X) (P : X) : P ∈ 𝒰.U (coverIndexPencil 𝒰 P) :=
  Classical.choose_spec (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

/-- Two sections `s₀, s₁ : H0 L` have no common zeros if no point of `X` lies in the zero locus
of both. -/
def NoCommonZeros (L : HoloLineBundle X) (s₀ s₁ : H0 L) : Prop :=
  ∀ P : X, ¬ (vanishesAt L s₀ P ∧ vanishesAt L s₁ P)

/-- The rational/meromorphic map `X → OnePoint ℂ` (`P ↦ [s₀(P) : s₁(P)]`) induced by a pair
of sections of `L`. -/
noncomputable def pencilMap (L : HoloLineBundle X) (s₀ s₁ : H0 L) (P : X) : OnePoint ℂ := by
  classical
  let i := coverIndexPencil L.cover P
  let hP := coverIndexPencil_mem L.cover P
  let z₁ := (s₁.1 i).1 ⟨P, hP⟩
  exact if z₁ = 0 then OnePoint.infty else (((s₀.1 i).1 ⟨P, hP⟩ / z₁ : ℂ) : OnePoint ℂ)

private lemma extendByZero_apply_of_mem {U : Opens X} (f : U → ℂ) {x : X}
    (hx : x ∈ (U : Set X)) :
    extendByZero U f x = f ⟨x, hx⟩ := by
  classical
  simp only [extendByZero]
  split_ifs with hx'
  · exact congrArg f (Subtype.ext rfl)
  · exact (hx' hx).elim

/-- `pencilMap L s₀ s₁ P` is independent of the choice of cover chart `i` containing `P`. -/
theorem pencilMap_eq_of_mem (L : HoloLineBundle X) (s₀ s₁ : H0 L)
    {P : X} (i : Fin L.cover.n) (hP : P ∈ L.cover.U i) :
    pencilMap L s₀ s₁ P =
      by classical
      exact if (s₁.1 i).1 ⟨P, hP⟩ = 0 then OnePoint.infty
        else (((s₀.1 i).1 ⟨P, hP⟩ / (s₁.1 i).1 ⟨P, hP⟩ : ℂ) : OnePoint ℂ) := by
  classical
  let i₀ := coverIndexPencil L.cover P
  let hP₀ := coverIndexPencil_mem L.cover P
  have h0 := congrFun (congrArg Subtype.val (s₀.2 i₀ i)) ⟨P, hP₀, hP⟩
  have h1 := congrFun (congrArg Subtype.val (s₁.2 i₀ i)) ⟨P, hP₀, hP⟩
  let g : ℂ := ((L.bundle.transition i₀ i).toMul.1 ⟨P, hP₀, hP⟩ : ℂ)
  have hg : g ≠ 0 := Units.ne_zero _
  have hs0 : (s₀.1 i₀).1 ⟨P, hP₀⟩ = g * (s₀.1 i).1 ⟨P, hP⟩ := h0
  have hs1 : (s₁.1 i₀).1 ⟨P, hP₀⟩ = g * (s₁.1 i).1 ⟨P, hP⟩ := h1
  have hL : pencilMap L s₀ s₁ P =
      if (s₁.1 i₀).1 ⟨P, hP₀⟩ = 0 then OnePoint.infty
        else (((s₀.1 i₀).1 ⟨P, hP₀⟩ / (s₁.1 i₀).1 ⟨P, hP₀⟩ : ℂ) : OnePoint ℂ) := by
    dsimp only [pencilMap, i₀, hP₀]
  rw [hL]
  by_cases hz : (s₁.1 i).1 ⟨P, hP⟩ = 0
  · have hz₀ : (s₁.1 i₀).1 ⟨P, hP₀⟩ = 0 := by rw [hs1, hz, mul_zero]
    simp only [hz, hz₀, ↓reduceIte]
  · have hz₀ : (s₁.1 i₀).1 ⟨P, hP₀⟩ ≠ 0 := by
      rw [hs1]
      exact mul_ne_zero hg hz
    simp only [hz, hz₀, ↓reduceIte]
    congr 1
    rw [hs0, hs1]
    field_simp [hg, hz]

theorem pencilMap_eq_infty_iff (L : HoloLineBundle X) (s₀ s₁ : H0 L) (P : X) :
    pencilMap L s₀ s₁ P = OnePoint.infty ↔ vanishesAt L s₁ P := by
  classical
  let i := coverIndexPencil L.cover P
  let hP := coverIndexPencil_mem L.cover P
  rw [vanishesAt_iff_mem L s₁ i hP, pencilMap_eq_of_mem L s₀ s₁ i hP]
  by_cases hz : (s₁.1 i).1 ⟨P, hP⟩ = 0
  · simp [hz]
  · simp [hz, OnePoint.coe_ne_infty]

/-- Coercing a holomorphic `X → ℂ` map into `OnePoint ℂ` is holomorphic. -/
private lemma mdifferentiableAt_coe_onePoint {g : X → ℂ} {Q : X}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g Q) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun R => (g R : OnePoint ℂ)) Q := by
  have hcont : ContinuousAt (fun R => (g R : OnePoint ℂ)) Q :=
    OnePoint.continuous_coe.continuousAt.comp hg.continuousAt
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ]
  have hcomp : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) Q (fun R => (g R : OnePoint ℂ)) =
      writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) Q g := by
    funext w
    unfold writtenInExtChartAt
    have hchart : extChartAt 𝓘(ℂ) (g Q : OnePoint ℂ) = finiteChart.extend 𝓘(ℂ) := by
      simp
    simp only [Function.comp_apply, hchart, OpenPartialHomeomorph.extend_coe, finiteChart_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe]
  rw [hcomp]
  have hg' := hg.differentiableWithinAt_writtenInExtChartAt
  rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at hg'

/-- A map `f : X → OnePoint ℂ` mapping `Q ↦ ∞` is holomorphic at `Q` if `inftyChart ∘ f`
agrees near `Q` with a holomorphic `g : X → ℂ` satisfying `g Q = 0`. -/
private lemma mdifferentiableAt_infty_of_eq {f : X → OnePoint ℂ} {g : X → ℂ} {Q : X}
    (hfQ : f Q = OnePoint.infty) (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g Q) (hg0 : g Q = 0)
    (heq : ∀ᶠ R in 𝓝 Q, inftyChart (f R) = g R ∧ f R ∈ inftyChart.source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f Q := by
  have hcont : ContinuousAt f Q := by
    have hsymm : ContinuousAt (fun R => inftyChart.symm (g R)) Q := by
      have h0 : ContinuousAt inftyChart.symm (g Q) := by
        rw [hg0]
        exact inftyChart.continuousAt_symm (by simp)
      exact h0.comp hg.continuousAt
    refine hsymm.congr_of_eventuallyEq ?_
    filter_upwards [heq] with R ⟨hRg, hRsrc⟩
    rw [← hRg, inftyChart.left_inv hRsrc]
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ]
  have hsymm_tend : Tendsto (fun w : ℂ => (extChartAt 𝓘(ℂ) Q).symm w)
      (𝓝 (extChartAt 𝓘(ℂ) Q Q)) (𝓝 Q) := by
    have hh := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
    rwa [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at hh
  have hev_chart :
      writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) Q f =ᶠ[𝓝 (extChartAt 𝓘(ℂ) Q Q)]
        writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) Q g := by
    filter_upwards [hsymm_tend.eventually heq] with w ⟨hw_eq, _⟩
    unfold writtenInExtChartAt
    have hchart : extChartAt 𝓘(ℂ) (f Q) = inftyChart.extend 𝓘(ℂ) := by
      rw [hfQ]
      simp
    simp only [Function.comp_apply, hchart, OpenPartialHomeomorph.extend_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact hw_eq
  have hg' := hg.differentiableWithinAt_writtenInExtChartAt
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at hg'
  exact hg'.congr_of_eventuallyEq hev_chart

/-- **Holomorphicity of `pencilMap`:** for two sections `s₀, s₁ : H0 L` with no common zeros,
`pencilMap L s₀ s₁ : X → OnePoint ℂ` is holomorphic everywhere. -/
theorem mdifferentiable_pencilMap (L : HoloLineBundle X) (s₀ s₁ : H0 L)
    (hne : NoCommonZeros L s₀ s₁) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (pencilMap L s₀ s₁) := by
  intro P
  let i := coverIndexPencil L.cover P
  let hP := coverIndexPencil_mem L.cover P
  let U : Opens X := L.cover.U i
  let f₀ : X → ℂ := extendByZero U (s₀.1 i).1
  let f₁ : X → ℂ := extendByZero U (s₁.1 i).1
  have hPset : P ∈ (U : Set X) := hP
  have hf₀_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ P :=
    mdifferentiableAt_extendByZero (X := X) U (s₀.1 i).2 hP
  have hf₁_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₁ P :=
    mdifferentiableAt_extendByZero (X := X) U (s₁.1 i).2 hP
  have hf₀_apply : ∀ Q (hQ : Q ∈ (U : Set X)), f₀ Q = (s₀.1 i).1 ⟨Q, hQ⟩ := by
    intro Q hQ
    dsimp only [f₀]
    exact extendByZero_apply_of_mem (f := (s₀.1 i).1) hQ
  have hf₁_apply : ∀ Q (hQ : Q ∈ (U : Set X)), f₁ Q = (s₁.1 i).1 ⟨Q, hQ⟩ := by
    intro Q hQ
    dsimp only [f₁]
    exact extendByZero_apply_of_mem (f := (s₁.1 i).1) hQ
  have hU_nhds : (U : Set X) ∈ 𝓝 P := U.isOpen.mem_nhds hP
  by_cases h1 : (s₁.1 i).1 ⟨P, hP⟩ = 0
  · -- Case `s₁(P) = 0`: `s₀(P) ≠ 0`, use `inftyChart` and `g = f₁ / f₀`.
    have h0 : (s₀.1 i).1 ⟨P, hP⟩ ≠ 0 := by
      intro h0z
      apply hne P
      exact ⟨(vanishesAt_iff_mem L s₀ i hP).mpr h0z, (vanishesAt_iff_mem L s₁ i hP).mpr h1⟩
    have hf₀_ne : f₀ P ≠ 0 := by
      rw [hf₀_apply P hPset]
      exact h0
    have hf₁_eq0 : f₁ P = 0 := by
      rw [hf₁_apply P hPset]
      exact h1
    let g : X → ℂ := fun Q => f₁ Q / f₀ Q
    have hg_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g P := hf₁_md.div hf₀_md hf₀_ne
    have hg0 : g P = 0 := by simp [g, hf₁_eq0]
    have hf₀_ev : ∀ᶠ Q in 𝓝 P, f₀ Q ≠ 0 := hf₀_md.continuousAt.eventually_ne hf₀_ne
    have heq : ∀ᶠ Q in 𝓝 P,
        inftyChart (pencilMap L s₀ s₁ Q) = g Q ∧ pencilMap L s₀ s₁ Q ∈ inftyChart.source := by
      filter_upwards [hU_nhds, hf₀_ev] with Q hQU hQf₀
      have hQ0_ne : (s₀.1 i).1 ⟨Q, hQU⟩ ≠ 0 := by
        intro hzero
        apply hQf₀
        rw [hf₀_apply Q hQU]
        exact hzero
      rw [pencilMap_eq_of_mem L s₀ s₁ i hQU]
      by_cases hQ1 : (s₁.1 i).1 ⟨Q, hQU⟩ = 0
      · simp only [hQ1, ↓reduceIte]
        rw [inftyChart_infty]
        constructor
        · dsimp [g]
          rw [hf₁_apply Q hQU, hf₀_apply Q hQU, hQ1]
          simp
        · simp
      · simp only [hQ1, ↓reduceIte]
        constructor
        · rw [inftyChart_coe, inv_div]
          dsimp [g]
          rw [hf₀_apply Q hQU, hf₁_apply Q hQU]
        · rw [mem_inftyChart_source_iff]
          simp only [ne_eq, OnePoint.coe_eq_coe]
          exact div_ne_zero hQ0_ne hQ1
    have hPinft : pencilMap L s₀ s₁ P = OnePoint.infty := by
      rw [pencilMap_eq_infty_iff, vanishesAt_iff_mem L s₁ i hP]
      exact h1
    exact mdifferentiableAt_infty_of_eq hPinft hg_md hg0 heq
  · -- Case `s₁(P) ≠ 0`: work in `finiteChart` with `g = f₀ / f₁`.
    have hf₁_ne : f₁ P ≠ 0 := by
      rw [hf₁_apply P hPset]
      exact h1
    let g : X → ℂ := fun Q => f₀ Q / f₁ Q
    have hg_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g P := hf₀_md.div hf₁_md hf₁_ne
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun Q => (g Q : OnePoint ℂ)) P :=
      mdifferentiableAt_coe_onePoint hg_md
    have hf₁_ev : ∀ᶠ Q in 𝓝 P, f₁ Q ≠ 0 := hf₁_md.continuousAt.eventually_ne hf₁_ne
    refine hcoe_md.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds, hf₁_ev] with Q hQU hQf₁
    have hQ1_ne : (s₁.1 i).1 ⟨Q, hQU⟩ ≠ 0 := by
      intro hzero
      apply hQf₁
      rw [hf₁_apply Q hQU]
      exact hzero
    rw [pencilMap_eq_of_mem L s₀ s₁ i hQU]
    simp only [hQ1_ne, ↓reduceIte]
    congr 1
    dsimp [g]
    rw [hf₀_apply Q hQU, hf₁_apply Q hQU]

end GeneralPencil

section PlacePencil

open AlgebraicCurve

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- Away from poles and zeros of `f₀ / f₁` and `D`, `pencilMap (ofDivisor D) s₀ s₁` evaluates
to `(q.evalAt (f₀ / f₁) : OnePoint ℂ)`. -/
theorem pencilMap_ofDivisor_eq_evalAt_div (D : Divisor ℂ F) (s₀ s₁ : H0 (ofDivisor D))
    {q : Place ℂ F} (hqD : q ∉ D.support)
    (hf₁_ne : (ofDivisorH0Equiv D s₁).1 ≠ 0)
    (hf₁_ord : q.ord (ofDivisorH0Equiv D s₁).1 = 0)
    (hf₀_ord : 0 ≤ q.ord (ofDivisorH0Equiv D s₀).1) :
    pencilMap (ofDivisor D) s₀ s₁ q =
      ((q.evalAt ((ofDivisorH0Equiv D s₀).1 / (ofDivisorH0Equiv D s₁).1) : ℂ) : OnePoint ℂ) := by
  let d := (DivisorBundleData.ofDivisor D).2
  let f₀ := ofDivisorH0Equiv D s₀
  let f₁ := ofDivisorH0Equiv D s₁
  have hf₁_ne' : f₁.1 ≠ 0 := hf₁_ne
  have hs₀ : riemannRochSpaceToSectionSpace (ofDivisor D).cover d f₀ = s₀ :=
    (riemannRochSpaceEquivSectionSpace d).apply_symm_apply s₀
  have hs₁ : riemannRochSpaceToSectionSpace (ofDivisor D).cover d f₁ = s₁ :=
    (riemannRochSpaceEquivSectionSpace d).apply_symm_apply s₁
  let i := coverIndexPencil (ofDivisor D).cover q
  have hqi : q ∈ (ofDivisor D).cover.U i := coverIndexPencil_mem (ofDivisor D).cover q
  have hDq : D q = 0 := by
    by_contra h0
    exact hqD (Finsupp.mem_support_iff.mpr h0)
  have hloc0 : q.ord (d.localFn i) = 0 := by
    rw [d.order_localFn i q hqi]
    exact hDq
  have hval₀ : (s₀.1 i).1 ⟨q, hqi⟩ = q.evalAt (f₀.1 * d.localFn i) := by
    rw [← hs₀]
    rfl
  have hval₁ : (s₁.1 i).1 ⟨q, hqi⟩ = q.evalAt (f₁.1 * d.localFn i) := by
    rw [← hs₁]
    rfl
  have hloc_ne : d.localFn i ≠ 0 := d.localFn_ne_zero i
  have hprod₁_ord : q.ord (f₁.1 * d.localFn i) = 0 := by
    rw [q.ord_mul hf₁_ne' hloc_ne, hf₁_ord, hloc0, add_zero]
  have hprod₁_ne : f₁.1 * d.localFn i ≠ 0 := mul_ne_zero hf₁_ne' hloc_ne
  have hs₁_ne : (s₁.1 i).1 ⟨q, hqi⟩ ≠ 0 := by
    rw [hval₁]
    exact Place.evalAt_ne_zero q (Place.isRational_of_isCurveOver q) hprod₁_ne hprod₁_ord
  rw [pencilMap_eq_of_mem (ofDivisor D) s₀ s₁ i hqi]
  simp only [hs₁_ne, ↓reduceIte]
  congr 1
  change (s₀.1 i).1 ⟨q, hqi⟩ / (s₁.1 i).1 ⟨q, hqi⟩ = q.evalAt (f₀.1 / f₁.1)
  rw [hval₀, hval₁, evalAt_mul_of_ord_nonneg hf₀_ord hloc0.ge,
    evalAt_mul_of_ord_nonneg hf₁_ord.ge hloc0.ge]
  have hloc_ev_ne : q.evalAt (d.localFn i) ≠ 0 :=
    Place.evalAt_ne_zero q (Place.isRational_of_isCurveOver q) hloc_ne hloc0
  have hdiv : q.evalAt (f₀.1 / f₁.1) = q.evalAt f₀.1 / q.evalAt f₁.1 := by
    have hinv_ord : q.ord f₁.1⁻¹ = 0 := by rw [q.ord_inv, hf₁_ord, neg_zero]
    rw [div_eq_mul_inv, evalAt_mul_of_ord_nonneg hf₀_ord hinv_ord.ge,
      q.evalAt_inv (Place.isRational_of_isCurveOver q) hf₁_ne' hf₁_ord, div_eq_mul_inv]
  rw [hdiv]
  change (q.evalAt f₀.1 * q.evalAt (d.localFn i)) /
      (q.evalAt f₁.1 * q.evalAt (d.localFn i)) = q.evalAt f₀.1 / q.evalAt f₁.1
  exact mul_div_mul_right (q.evalAt f₀.1) (q.evalAt f₁.1) hloc_ev_ne

end PlacePencil

end RiemannSurface.LineBundle

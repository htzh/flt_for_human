/-
# Holomorphic Hodge period-map bijection from the cell Riemann bilinear identity

This module implements Step 3 of the cell-dissection Hodge programme: the ℝ-linear
holomorphic period map attached to the cotree cycles of a `CellDissection`, its injectivity
from the conjugate Riemann bilinear identity of `CellRiemannBilinear.lean` and the
positivity of `cellPair`, and its bijectivity by dimension count.
-/
module

public import FLTForHuman.RiemannSurface.CellRiemannBilinear
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Filter MeasureTheory Set Complex

namespace RiemannSurface

open AlgebraicCurve
open CellPeriods

/-! ## Isotropy of the cotree period pairing -/

section Isotropy

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
/-- The holomorphic-holomorphic cotree period pairing is isotropic on regular differentials. -/
theorem period_isotropy
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z)
    {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J P)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
      period 𝒟 Z θ₁ j * (P j l : ℂ) * period 𝒟 Z θ₂ l = 0 := by
  classical
  let η : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ])
  have hR : ∀ i' i : Fin n,
      ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
        period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l = 0 := by
    intro i' i
    have h := CellPeriods.riemann hfg hF hvert hP hJ hJ0 hZ' hJF hP.hη i i'
    calc
      (∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) =
          ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            zv Z (Ivec 𝒟 η) j i' * (P j l : ℂ) * zv Z (Ivec 𝒟 η) l i := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        have h1 : period 𝒟 Z (b i') j = zv Z (Ivec 𝒟 η) j i' := by
          simpa only [period, η] using per_eq_zv Z η j i'
        have h2 : period 𝒟 Z (b i) l = zv Z (Ivec 𝒟 η) l i := by
          simpa only [period, η] using per_eq_zv Z η l i
        rw [h1, h2]
      _ = 0 := h
  have hper1 : ∀ j : 𝒟.ιE,
      period 𝒟 Z θ₁ j = ∑ i' : Fin n, b.repr θ₁ i' * period 𝒟 Z (b i') j := by
    intro j
    conv_lhs => rw [← b.sum_repr θ₁]
    exact period_sum hfg hF b 𝒟 Z Finset.univ (fun i => b.repr θ₁ i) j
  have hper2 : ∀ l : 𝒟.ιE,
      period 𝒟 Z θ₂ l = ∑ i : Fin n, b.repr θ₂ i * period 𝒟 Z (b i) l := by
    intro l
    conv_lhs => rw [← b.sum_repr θ₂]
    exact period_sum hfg hF b 𝒟 Z Finset.univ (fun i => b.repr θ₂ i) l
  calc
    (∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
        period 𝒟 Z θ₁ j * (P j l : ℂ) * period 𝒟 Z θ₂ l)
        = ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            (∑ i' : Fin n, b.repr θ₁ i' * period 𝒟 Z (b i') j) * (P j l : ℂ) *
              (∑ i : Fin n, b.repr θ₂ i * period 𝒟 Z (b i) l) := by
          simp_rw [hper1, hper2]
    _ = ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          ∑ i' : Fin n, ∑ i : Fin n,
            b.repr θ₁ i' * b.repr θ₂ i *
              (period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ i' : Fin n, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          ∑ i : Fin n, b.repr θ₁ i' * b.repr θ₂ i *
            (period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ i' : Fin n, ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          ∑ i : Fin n, b.repr θ₁ i' * b.repr θ₂ i *
            (period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) := by
          rw [Finset.sum_comm]
    _ = ∑ i' : Fin n, ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ i : Fin n, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          b.repr θ₁ i' * b.repr θ₂ i *
            (period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ i' : Fin n, ∑ i : Fin n, ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          b.repr θ₁ i' * b.repr θ₂ i *
            (period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ i' : Fin n, ∑ i : Fin n, b.repr θ₁ i' * b.repr θ₂ i *
          (∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            period 𝒟 Z (b i') j * (P j l : ℂ) * period 𝒟 Z (b i) l) := by
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
    _ = 0 := by
          refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun i _ => ?_
          rw [hR i' i, mul_zero]

end Isotropy

/-! ## The holomorphic period map -/

section PeriodMap

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

/-- The ℝ-linear holomorphic period map to the cotree-cycle periods. -/
noncomputable def hodgePeriodMap
    (𝒟 : CellDissection F) (𝒯 𝒯s : Finset 𝒟.ιE)
    (Z : 𝒟.ιE → 𝒟.ιE → ℤ) :
    (↥(regularDifferentials ℂ F) × ↥(regularDifferentials ℂ F)) →ₗ[ℝ]
      (((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE) → ℂ) where
  toFun p j := period 𝒟 Z p.1 j + conj (period 𝒟 Z p.2 j)
  map_add' x y := by
    funext j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [period_add hfg hF, period_add hfg hF, map_add]
    ring
  map_smul' c x := by
    funext j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
    have hc : c • x.1 = (c : ℂ) • x.1 := rfl
    have hc' : c • x.2 = (c : ℂ) • x.2 := rfl
    rw [hc, hc']
    rw [period_smul hfg hF, period_smul hfg hF]
    simp only [map_mul, Complex.conj_ofReal]
    rw [Complex.real_smul]
    simp only [RingHom.id_apply]
    ring

include hfg hF in
private lemma hodgePeriodMap_ker_eq_zero
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z)
    {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J P)
    (p : ↥(regularDifferentials ℂ F) × ↥(regularDifferentials ℂ F))
    (hp : hodgePeriodMap hfg hF 𝒟 𝒯 𝒯s Z p = 0) : p = 0 := by
  classical
  rcases p with ⟨θ₁, θ₂⟩
  have hper0 : ∀ j ∈ (𝒯 ∪ 𝒯s)ᶜ,
      period 𝒟 Z θ₁ j + conj (period 𝒟 Z θ₂ j) = 0 := by
    intro j hj
    have h := congrFun hp ⟨j, hj⟩
    simpa only [hodgePeriodMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] using h
  have hconjθ₁ : ∀ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
      conj (period 𝒟 Z θ₁ l) = - period 𝒟 Z θ₂ l := by
    intro l hl
    have h := congrArg (starRingEnd ℂ) (hper0 l hl)
    simp only [map_add, Complex.conj_conj, map_zero] at h
    linear_combination h
  have h2I : (2 * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    exact I_ne_zero
  have hbil1 := two_mul_I_mul_cellPair_eq_bilinear hfg hF b 𝒟 hvert V Ψ J hP hJ
    hJ0 hZ' hJF θ₁ θ₁
  have hzero1 : 2 * I * cellPair 𝒟 θ₁ θ₁ = 0 := by
    calc
      2 * I * cellPair 𝒟 θ₁ θ₁ =
          -∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              conj (per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) l) := hbil1
      _ = ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have h := hconjθ₁ l hl
        change conj (per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) l) =
          - per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l at h
        rw [h]
        ring
      _ = 0 := by
        simpa only [period] using
          period_isotropy hfg hF b 𝒟 hvert V Ψ J hP hJ hJ0 hZ' hJF θ₁ θ₂
  have hcp1 : cellPair 𝒟 θ₁ θ₁ = 0 := by
    exact (mul_eq_zero.mp hzero1).resolve_left h2I
  have hθ1eq : θ₁ = 0 :=
    eq_zero_of_cellPair_self_eq_zero hfg hF 𝒟 θ₁ hcp1
  have hper2zero : ∀ j ∈ (𝒯 ∪ 𝒯s)ᶜ, period 𝒟 Z θ₂ j = 0 := by
    intro j hj
    have h := hper0 j hj
    have h1 : period 𝒟 Z θ₁ j = 0 := by
      rw [hθ1eq]
      exact period_zero hfg hF 𝒟 Z j
    rw [h1, zero_add] at h
    have hc := congrArg (starRingEnd ℂ) h
    simpa using hc
  have hbil2 := two_mul_I_mul_cellPair_eq_bilinear hfg hF b 𝒟 hvert V Ψ J hP hJ
    hJ0 hZ' hJF θ₂ θ₂
  have hzero2 : 2 * I * cellPair 𝒟 θ₂ θ₂ = 0 := by
    calc
      2 * I * cellPair 𝒟 θ₂ θ₂ =
          -∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l) := hbil2
      _ = 0 := by
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
        have hj0 : per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) j = 0 := hper2zero j hj
        rw [hj0, zero_mul, zero_mul]
  have hcp2 : cellPair 𝒟 θ₂ θ₂ = 0 := by
    exact (mul_eq_zero.mp hzero2).resolve_left h2I
  have hθ2eq : θ₂ = 0 :=
    eq_zero_of_cellPair_self_eq_zero hfg hF 𝒟 θ₂ hcp2
  simp only [hθ1eq, hθ2eq, Prod.mk_zero_zero]

/-- **Holomorphic Hodge period-map bijection.**  The cotree-cycle period map on pairs of
regular differentials is bijective whenever the number of cotree cycles is `2 * dim H^{1,0}`. -/
theorem hodgePeriodMap_bijective
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    (hcard : ((𝒯 ∪ 𝒯s)ᶜ).card = 2 * n)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z)
    {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J P) :
    Function.Bijective (hodgePeriodMap hfg hF 𝒟 𝒯 𝒯s Z) := by
  classical
  haveI hfinC : FiniteDimensional ℂ ↥(regularDifferentials ℂ F) :=
    Module.Finite.of_basis b
  haveI hfinR : FiniteDimensional ℝ ↥(regularDifferentials ℂ F) :=
    FiniteDimensional.complexToReal _
  have hinj : Function.Injective (hodgePeriodMap hfg hF 𝒟 𝒯 𝒯s Z) := by
    intro x y hxy
    have hsub : hodgePeriodMap hfg hF 𝒟 𝒯 𝒯s Z (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp
      (hodgePeriodMap_ker_eq_zero hfg hF b 𝒟 hvert V Ψ J hP hJ hJ0 hZ' hJF (x - y) hsub)
  have hfinV : Module.finrank ℝ ↥(regularDifferentials ℂ F) = 2 * n := by
    calc
      Module.finrank ℝ ↥(regularDifferentials ℂ F) =
          2 * Module.finrank ℂ ↥(regularDifferentials ℂ F) := finrank_real_of_complex _
      _ = 2 * n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdom : Module.finrank ℝ
      (↥(regularDifferentials ℂ F) × ↥(regularDifferentials ℂ F)) = 4 * n := by
    rw [Module.finrank_prod, hfinV]; ring
  have hcod : Module.finrank ℝ
      (((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE) → ℂ) = 4 * n := by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, hcard, Complex.finrank_real_complex]
    ring
  have hdim : Module.finrank ℝ
      (↥(regularDifferentials ℂ F) × ↥(regularDifferentials ℂ F)) =
      Module.finrank ℝ (((𝒯 ∪ 𝒯s)ᶜ : Finset 𝒟.ιE) → ℂ) := hdom.trans hcod.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end PeriodMap



section Existence

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- **Unconditional holomorphic Hodge period-map bijection** for a compact connected
Riemann surface over `ℂ`: some basis, cell dissection, tree/cotree and cotree flow give
a bijective holomorphic period map. -/
theorem exists_hodgePeriodMap_bijective
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [HasCanonicalDivisor (K := ℂ) (F := F)]
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)] :
    ∃ (n : ℕ) (𝒟 : CellDissection F) (𝒯 𝒯s : Finset 𝒟.ιE)
      (Z : 𝒟.ιE → 𝒟.ιE → ℤ),
      ((𝒯 ∪ 𝒯s)ᶜ).card = 2 * n ∧
        Function.Bijective (hodgePeriodMap hfg hF 𝒟 𝒯 𝒯s Z) := by
  classical
  have hfg_copy := hfg
  obtain ⟨x, htr, hfd⟩ := hfg_copy
  haveI hfinC : Module.Finite ℂ ↥(regularDifferentials ℂ F) :=
    (finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := F)).1
  let n : ℕ := Module.finrank ℂ ↥(regularDifferentials ℂ F)
  let b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F) :=
    Module.finBasis ℂ ↥(regularDifferentials ℂ F)
  obtain ⟨P₀⟩ :=
    AlgebraicCurve.RegularProlongation.ResidueIntegralClosure.nonempty_place_of_transcendental
      (K := ℂ) (F := F) (x := x) htr
  obtain ⟨𝒟, hd1, hd2, hEuler, hd5, hvert, hends⟩ :=
    exists_cellDissection F hfg hF P₀ ∅
  obtain ⟨C₀, hC₀⟩ := hd1 P₀ (Set.mem_insert _ _)
  haveI : Nonempty 𝒟.ιC := ⟨C₀⟩
  obtain ⟨𝒯, 𝒯s, h𝒯path, h𝒯s, _hdisj, hcard, hwalk⟩ :=
    AlgebraicCurve.CellDissection.exists_tree_cotree 𝒟 hvert hends hEuler
  have hcard' : ((𝒯 ∪ 𝒯s)ᶜ).card = 2 * n := by
    rw [hcard, Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨Z, hZk, hZd, hZ0, hZdec⟩ := exists_fundamentalCycles_of_spanningTree
    (fun e => (𝒟.ends e).2) (fun e => (𝒟.ends e).1) 𝒯 h𝒯path
  have hZA : ∀ (A : Type) [AddCommGroup A], FlowDecomp A 𝒟 𝒯 Z :=
    fun A _ f hf e => hZdec f hf e
  have hZℤ : FlowDecomp ℤ 𝒟 𝒯 Z := hZA ℤ
  have hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z := hZA _
  obtain ⟨V, Ψ, J, hP, -, hJ, hJ0, hΨ0⟩ :=
    exists_normalised hfg hF 𝒟 (bfam b) (bfam_regular b) 𝒯s h𝒯s
      (cellOf 𝒟 P₀) ((𝒟.cell (cellOf 𝒟 P₀)).ζ P₀)
  by_cases hL : ∃ e, e ∉ 𝒯s
  · obtain ⟨hne, wd, hW1, hW3⟩ :=
      AlgebraicCurve.CellDissection.exists_polygonWord 𝒟 hvert 𝒯s h𝒯s hL
    have hW1' : ∀ i : ZMod (Fintype.card {q : 𝒟.ιE × Bool // q.1 ∉ 𝒯s}),
        endV 𝒟 (wd i).1 = startV 𝒟 (wd (i + 1)).1 ∧
        ∃ cs : List 𝒟.ιC, cs.head? = some (arcOf 𝒟 (wd i).1).1 ∧
          cs.getLast? = some (arcOf 𝒟 (wd (i + 1)).1).1 ∧
          cs.IsChain (fun D D' => ∃ g ∈ 𝒯s,
            (((arcOf 𝒟 (g, true)).1 = D ∧ (arcOf 𝒟 (g, false)).1 = D') ∨
              ((arcOf 𝒟 (g, true)).1 = D' ∧ (arcOf 𝒟 (g, false)).1 = D)) ∧
            (endV 𝒟 (wd i).1 = (𝒟.ends g).1 ∨ endV 𝒟 (wd i).1 = (𝒟.ends g).2)) := hW1
    have hW3' : ∀ (e : 𝒟.ιE) (he : e ∉ 𝒯s) (w : 𝒟.ιV),
        (∑ f with (𝒟.ends f).2 = w, wordChain wd e he f) =
          ∑ f with (𝒟.ends f).1 = w, wordChain wd e he f := hW3
    have hJF := jump_formula hfg hF hvert hP hJ hJ0 hZℤ hZ'
      wd hW1' hW3'
    refine ⟨n, 𝒟, 𝒯, 𝒯s, Z, hcard', ?_⟩
    exact hodgePeriodMap_bijective hfg hF b 𝒟 hvert V Ψ J hP hJ hJ0 hcard' hZ' hJF
  · have hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J 0 :=
      fun j hj => (hL ⟨j, hj⟩).elim
    refine ⟨n, 𝒟, 𝒯, 𝒯s, Z, hcard', ?_⟩
    exact hodgePeriodMap_bijective hfg hF b 𝒟 hvert V Ψ J hP hJ hJ0 hcard' hZ' hJF

end Existence

end RiemannSurface

export RiemannSurface (period_isotropy hodgePeriodMap hodgePeriodMap_bijective
  exists_hodgePeriodMap_bijective)

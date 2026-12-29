/-
# Analytic--algebraic Riemann--Roch transport

This module transports the analytic divisor sheaf `O_X(D)` on a compact connected
Riemann surface `X` to the algebraic Riemann--Roch space on the function field
`MeroField X`.

The central comparison is
```
ODSection D ⊤  ≃ₗ[ℂ]  riemannRochSpace (mapDivisor D)
```
where `mapDivisor D` is `D` transported along the comparison equivalence
`toPlaceEquiv : X ≃ Place ℂ (MeroField X)`.

The forward map is `sectionClass`.  Injectivity follows from
`sectionClass_eq_zero_iff`; surjectivity is obtained by taking a representative
`m : MeroFun X` of `f ∈ L(mapDivisor D)`, forming the analytic value function
`Q ↦ evalAtPoint Q f` on the punctured open set `X \ supp D`, and checking the
local analytic-extension condition with a planar removable-singularity lemma.

From the linear equivalence we obtain, unconditionally,

* finite-dimensionality of `ODSection D ⊤` for every analytic divisor `D`;
* the dimension formula `finrank (ODSection D ⊤) = ell (mapDivisor D)`;
* the transported algebraic Riemann--Roch formula;
* the lower bound `AlgebraicCurve.genus ℂ (MeroField X) ≤ analyticGenus X`.

The reverse genus inequality (cover-independence of the bounded Čech
`H¹(O_X)`, equivalently the vanishing of `H¹` on a Stein/acyclic cover) is not
available in the project; it is isolated as the hypothesis of the conditional
theorem at the end of the module and recorded in `RiemannExistence.md`.
-/
module

public import FLTForHuman.RiemannSurface.MeroFieldBridge
public import FLTForHuman.RiemannSurface.EulerCharacteristic
public import FLTForHuman.RiemannSurface.Weierstrass

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter
open RiemannSurface.AnalyticOD
open RiemannSurface.Sheaf
open AlgebraicCurve

namespace RiemannSurface.MeroField

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ## Transport of divisors along `X ≃ Place ℂ (MeroField X)` -/

section MapDivisor

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- Transport an analytic divisor on `X` to a divisor on `Place ℂ (MeroField X)`. -/
noncomputable def mapDivisor (D : AnalyticDivisor X) : Divisor ℂ (MeroField X) :=
  Finsupp.mapDomain (toPlaceEquiv (X := X)) D

lemma mapDivisor_apply (D : AnalyticDivisor X) (w : Place ℂ (MeroField X)) :
    mapDivisor D w = D ((toPlaceEquiv (X := X)).symm w) := by
  unfold mapDivisor
  rw [Finsupp.mapDomain_equiv_apply]

@[simp] lemma mapDivisor_placeAt (D : AnalyticDivisor X) (P : X) :
    mapDivisor D (placeAt P) = D P := by
  rw [mapDivisor_apply]
  have h : (toPlaceEquiv (X := X)).symm (placeAt P) = P := by
    rw [← toPlaceEquiv_apply (X := X) P]
    exact Equiv.symm_apply_apply _ _
  rw [h]

@[simp] lemma mapDivisor_zero :
    mapDivisor (0 : AnalyticDivisor X) = 0 := by
  unfold mapDivisor
  exact Finsupp.mapDomain_zero

lemma mapDivisor_add (D E : AnalyticDivisor X) :
    mapDivisor (D + E) = mapDivisor D + mapDivisor E := by
  unfold mapDivisor
  exact Finsupp.mapDomain_add

lemma mapDivisor_smul (c : ℤ) (D : AnalyticDivisor X) :
    mapDivisor (c • D) = c • mapDivisor D := by
  unfold mapDivisor
  exact Finsupp.mapDomain_smul c D

lemma mapDivisor_nsmul (n : ℕ) (D : AnalyticDivisor X) :
    mapDivisor (n • D) = n • mapDivisor D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [AddMonoid.nsmul_succ, mapDivisor_add, ih, AddMonoid.nsmul_succ]

lemma mapDivisor_sub (D E : AnalyticDivisor X) :
    mapDivisor (D - E) = mapDivisor D - mapDivisor E := by
  unfold mapDivisor
  have hneg : Finsupp.mapDomain (toPlaceEquiv (X := X)) (-E) =
      -Finsupp.mapDomain (toPlaceEquiv (X := X)) E := by
    have h := Finsupp.mapDomain_smul (f := (toPlaceEquiv (X := X))) (-1 : ℤ) E
    simpa using h
  rw [sub_eq_add_neg, Finsupp.mapDomain_add, hneg, sub_eq_add_neg]

@[simp] lemma mapDivisor_pointDivisor (P : X) :
    mapDivisor (pointDivisor P) = Finsupp.single (placeAt P) (1 : ℤ) := by
  unfold mapDivisor pointDivisor
  rw [Finsupp.mapDomain_single, toPlaceEquiv_apply]

/-- The analytic degree of a divisor: the sum of its coefficients (all points have degree
one over an algebraically closed base). -/
noncomputable def analyticDegree (D : AnalyticDivisor X) : ℤ :=
  ∑ P ∈ D.support, D P

lemma analyticDegree_eq_sum (D : AnalyticDivisor X) :
    analyticDegree D = ∑ P ∈ D.support, D P := rfl

lemma mapDivisor_degree (D : AnalyticDivisor X) :
    Divisor.degree (mapDivisor D) = analyticDegree D := by
  classical
  rw [Divisor.degree_eq_sum]
  -- Reindex the finite sum over `Place` by the equivalence `toPlaceEquiv`.
  let e := toPlaceEquiv (X := X)
  have hsupp : (mapDivisor D).support = D.support.map e.toEmbedding := by
    ext w
    simp only [Finsupp.mem_support_iff, Finset.mem_map_equiv]
    rw [mapDivisor_apply]
  rw [hsupp, Finset.sum_map]
  unfold analyticDegree
  refine Finset.sum_congr rfl ?_
  intro P hP
  have hdeg : (e.toEmbedding P).deg = 1 := by
    change (placeAt P).deg = 1
    exact IsCurveOver.deg_eq_one_of_isAlgClosed (placeAt P)
  rw [hdeg, mapDivisor_apply]
  change D ((toPlaceEquiv (X := X)).symm (placeAt P)) * (1 : ℤ) = D P
  have h : (toPlaceEquiv (X := X)).symm (placeAt P) = P := by
    rw [← toPlaceEquiv_apply (X := X) P]
    exact Equiv.symm_apply_apply _ _
  rw [h]
  simp

end MapDivisor


/-! ## Planar local analytic-extension lemma -/

section PlanarExtension

/-- If `H` is meromorphic at `c` and its meromorphic order satisfies `-d ≤ ord`, then
`z ↦ (z - c)^d * H z` extends analytically across `c`. -/
lemma exists_analytic_extension_local {H : ℂ → ℂ} {c : ℂ} {d : ℤ}
    (hM : MeromorphicAt H c)
    (hord : ((-d : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt H c) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧
      ∀ᶠ z in 𝓝[≠] c, g z = (z - c) ^ d * H z := by
  by_cases htop : meromorphicOrderAt H c = ⊤
  · refine ⟨0, analyticAt_const, ?_⟩
    have hz := meromorphicOrderAt_eq_top_iff.mp htop
    filter_upwards [hz] with z hz
    simp [hz]
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hn_ge : -d ≤ n := by
      have h := hord
      rw [← hn] at h
      exact WithTop.coe_le_coe.mp h
    obtain ⟨G, hGAn, -, hGev⟩ := (meromorphicOrderAt_eq_int_iff hM).1 hn.symm
    have hdn : 0 ≤ d + n := by omega
    refine ⟨fun z => (z - c) ^ (d + n) * G z, ?_, ?_⟩
    · have hsub : AnalyticAt ℂ (fun z : ℂ => z - c) c :=
        analyticAt_id.sub analyticAt_const
      have hpow : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (d + n)) c :=
        hsub.zpow_nonneg hdn
      exact hpow.mul hGAn
    · filter_upwards [hGev, self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)]
        with z hz hzne
      have hzc : z - c ≠ 0 := by
        intro h0
        apply hzne
        simpa [sub_eq_zero] using h0
      rw [hz, smul_eq_mul]
      calc
        (z - c) ^ (d + n) * G z = ((z - c) ^ d * (z - c) ^ n) * G z := by
          rw [zpow_add₀ hzc]
        _ = (z - c) ^ d * ((z - c) ^ n * G z) := by ring

end PlanarExtension


/-! ## The analytic value of a representative near a point -/

section RepNear

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- Analyticity of a transition map between two canonical charts. -/
private lemma analyticAt_transition_local (P Q : X) {w : ℂ}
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

/-- Chart readings at two points agree through the chart transition. -/
private lemma rd_eq_comp_local {g : X → ℂ} {P Q : X} {w : ℂ}
    (h : (φ Q).symm w ∈ (φ P).source) :
    rd g Q w = rd g P (φ P ((φ Q).symm w)) := by
  simp only [rd]
  rw [(φ P).left_inv h]

/-- A meromorphic function is analytic at every point of a punctured neighborhood of its
base point. -/
lemma meromorphicAt_eventually_analyticAt_off_center {H : ℂ → ℂ} {c : ℂ}
    (hM : MeromorphicAt H c) :
    ∀ᶠ z in 𝓝[≠] c, AnalyticAt ℂ H z := by
  obtain ⟨n, hAn⟩ := hM
  have hga : ∀ᶠ z in 𝓝 c,
      AnalyticAt ℂ (fun w : ℂ => (w - c) ^ n • H w) z := hAn.eventually_analyticAt
  filter_upwards [hga.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hzAn hzne
  have hzc : z - c ≠ 0 := by
    intro h0
    apply hzne
    simpa [sub_eq_zero] using h0
  have hpow : AnalyticAt ℂ (fun w : ℂ => (w - c) ^ (-(n : ℤ))) z := by
    have hsub : AnalyticAt ℂ (fun w : ℂ => w - c) z :=
      analyticAt_id.sub analyticAt_const
    exact hsub.zpow (by simpa using hzc)
  have hprod : AnalyticAt ℂ
      (fun w : ℂ => (w - c) ^ (-(n : ℤ)) * ((w - c) ^ n • H w)) z :=
    hpow.mul hzAn
  refine hprod.congr ?_
  have hzc' : z ≠ c := sub_ne_zero.mp hzc
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hzc')] with w hw
  have hwc : w - c ≠ 0 := sub_ne_zero.mpr (by simpa using hw)
  rw [smul_eq_mul]
  calc
    (w - c) ^ (-(n : ℤ)) * ((w - c) ^ n * H w)
        = ((w - c) ^ n)⁻¹ * ((w - c) ^ n * H w) := by
          rw [zpow_neg, zpow_natCast]
    _ = H w := by rw [inv_mul_cancel_left₀ (pow_ne_zero n hwc)]

/-- Near a point, the analytic value of a meromorphic class agrees with the pointwise value
of any representative. -/
lemma evalAtPoint_mk_near (P : X) (m : MeroFun X) :
    ∀ᶠ z in 𝓝[≠] (ctr P),
      evalAtPoint ((φ P).symm z) (mk X m) = m.toFun ((φ P).symm z) := by
  classical
  let c := ctr P
  let H : ℂ → ℂ := rd m.toFun P
  have hM : MeromorphicAt H c := m.meromorphic P
  have hAnH : ∀ᶠ z in 𝓝[≠] c, AnalyticAt ℂ H z :=
    meromorphicAt_eventually_analyticAt_off_center hM
  filter_upwards [hAnH,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) P)]
    with z hzAn hzt
  let Q : X := (φ P).symm z
  have hQsrc : Q ∈ (φ P).source := (φ P).map_target hzt
  let T : ℂ → ℂ := fun w => φ P ((φ Q).symm w)
  have hT_center : T (ctr Q) = z := by
    show φ P ((φ Q).symm (ctr Q)) = z
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    exact (φ P).right_inv hzt
  have hTAn : AnalyticAt ℂ T (ctr Q) := by
    apply analyticAt_transition_local P Q (mem_extChartAt_target Q)
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    exact hQsrc
  have hHAn_z : AnalyticAt ℂ (H ∘ T) (ctr Q) := by
    have hzAn' : AnalyticAt ℂ H (T (ctr Q)) := by
      rw [hT_center]
      exact hzAn
    have hcomp := hzAn'.comp hTAn
    simpa [Function.comp_def] using hcomp
  have hEq_rd : rd m.toFun Q =ᶠ[𝓝 (ctr Q)] H ∘ T := by
    have hcont_symm : Tendsto (fun w : ℂ => (φ Q).symm w) (𝓝 (ctr Q)) (𝓝 Q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
      exact h
    have hsrc_event : ∀ᶠ w in 𝓝 (ctr Q), (φ Q).symm w ∈ (φ P).source :=
      hcont_symm.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℂ)) P).mem_nhds hQsrc)
    filter_upwards [hsrc_event] with w hw
    exact rd_eq_comp_local (g := m.toFun) hw
  have hrdAn : AnalyticAt ℂ (rd m.toFun Q) (ctr Q) :=
    hHAn_z.congr hEq_rd.symm
  have hval : evalAtPoint Q (mk X m) = m.toFun Q :=
    evalAtPoint_mk_eq_of_analyticAt Q m hrdAn
  simpa [Q] using hval

end RepNear


/-! ## The linear map from analytic sections to Riemann--Roch spaces -/

section SectionClassMap

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- If `f ∈ L(mapDivisor D)`, then its analytic order at `P` is at least `-D P`. -/
lemma orderAt_ge_of_mem_riemannRochSpace_mapDivisor (D : AnalyticDivisor X)
    {f : MeroField X} (hf : f ∈ riemannRochSpace (mapDivisor D)) (P : X) :
    ((-(D P) : ℤ) : WithTop ℤ) ≤ orderAt P f := by
  by_cases hf0 : f = 0
  · rw [hf0, orderAt_zero]
    exact le_top
  · have h := (mem_riemannRochSpace_iff.mp hf) (placeAt P)
    have h' : -(mapDivisor D (placeAt P)) ≤ (placeAt P).ord f :=
      h.resolve_left hf0
    rw [mapDivisor_placeAt] at h'
    rw [orderAt_eq_placeAt_ord P hf0]
    exact WithTop.coe_le_coe.mpr h'

/-- The class of a global section of `O_X(D)` lies in `L(mapDivisor D)`. -/
lemma sectionClass_mem_riemannRochSpace_mapDivisor (D : AnalyticDivisor X)
    (s : ODSection D (⊤ : Opens X)) :
    sectionClass D s ∈ riemannRochSpace (mapDivisor D) := by
  classical
  let f : MeroField X := sectionClass D s
  rw [mem_riemannRochSpace_iff]
  intro w
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  right
  obtain ⟨Q, hQ⟩ := toPlace_surjective (X := X) w
  rw [← hQ]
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
  have hb := hbound Q trivial
  have hord : orderAt Q f =
      analyticOrd (sectionTotalOf D (⊤ : Opens X) s.toHolo) Q := by
    change orderAt Q (mk X (sectionMeroFun D s)) = analyticOrd
      (sectionTotalOf D (⊤ : Opens X) s.toHolo) Q
    rw [orderAt_mk]
    rfl
  have hne_top : orderAt Q f ≠ ⊤ := orderAt_ne_top_of_ne_zero Q hf0
  have hordInt_le : -(D Q) ≤ orderAtInt Q f := by
    have hcoe : (orderAtInt Q f : WithTop ℤ) = orderAt Q f :=
      orderAtInt_coe Q f hne_top
    have hle : ((-(D Q) : ℤ) : WithTop ℤ) ≤ (orderAtInt Q f : WithTop ℤ) := by
      rw [hcoe, hord]
      exact hb
    exact WithTop.coe_le_coe.mp hle
  rw [toPlace_apply, mapDivisor_placeAt]
  rw [← orderAtInt_eq_placeAt_ord Q hf0]
  exact hordInt_le

/-- The complex-linear map `sectionClass` from analytic sections of `O_X(D)` to the
algebraic Riemann--Roch space of `mapDivisor D`. -/
noncomputable def sectionClassLinearMapMapDivisor (D : AnalyticDivisor X) :
    ODSection D (⊤ : Opens X) →ₗ[ℂ] riemannRochSpace (mapDivisor D) where
  toFun s := ⟨sectionClass D s, sectionClass_mem_riemannRochSpace_mapDivisor D s⟩
  map_add' s t := by
    apply Subtype.ext
    exact sectionClass_add D s t
  map_smul' c s := by
    apply Subtype.ext
    exact sectionClass_smul D c s

lemma sectionClassLinearMapMapDivisor_injective (D : AnalyticDivisor X) :
    Function.Injective (sectionClassLinearMapMapDivisor D) := by
  intro s t hst
  have hzero_phi : sectionClassLinearMapMapDivisor D (s - t) = 0 := by
    rw [map_sub, hst, sub_self]
  have hsub : sectionClass D (s - t) = 0 := congrArg Subtype.val hzero_phi
  have hs : s - t = 0 := (sectionClass_eq_zero_iff D (s - t)).mp hsub
  exact sub_eq_zero.mp hs

end SectionClassMap

/-! ## Surjectivity: constructing a section from a Riemann--Roch function -/

section SectionConstruction

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- The holomorphic function `Q ↦ evalAtPoint Q f` on the punctured open set. -/
noncomputable def evalAtPointHolo (D : AnalyticDivisor X) (f : MeroField X)
    (hf : f ∈ riemannRochSpace (mapDivisor D)) :
    Holo (X := X) (punctured D (⊤ : Opens X)) := by
  classical
  let F : X → ℂ := fun Q => evalAtPoint Q f
  have hord : ∀ Q : X, Q ∉ D.support → (0 : WithTop ℤ) ≤ orderAt Q f := by
    intro Q hQ
    have hb := orderAt_ge_of_mem_riemannRochSpace_mapDivisor D hf Q
    have hD0 : D Q = 0 := by
      by_contra hne
      exact hQ (Finsupp.mem_support_iff.mpr hne)
    simpa [hD0] using hb
  have hF_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (punctured D (⊤ : Opens X) : Set X) := by
    intro Q hQ
    have hQord := hord Q hQ.2
    obtain ⟨W, G, hWopen, hQW, hGAn, -, hEq⟩ :=
      exists_open_evalAtPoint_eq_analytic Q hQord
    have hcont_symm : Tendsto (fun z : ℂ => (φ Q).symm z) (𝓝 (ctr Q)) (𝓝 Q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
      exact h
    have hAn : AnalyticAt ℂ (fun z : ℂ => F ((φ Q).symm z)) (ctr Q) := by
      refine hGAn.congr ?_
      have hWev : ∀ᶠ z in 𝓝 (ctr Q), (φ Q).symm z ∈ W :=
        hcont_symm.eventually (hWopen.mem_nhds hQW)
      filter_upwards [hWev, extChartAt_target_mem_nhds (I := 𝓘(ℂ)) Q] with z hzW hzt
      have hE := hEq ((φ Q).symm z) hzW
      rw [show (φ Q) ((φ Q).symm z) = z from (φ Q).right_inv hzt] at hE
      exact hE.symm
    exact (mdifferentiableAt_of_analyticAt_chart hAn).mdifferentiableWithinAt
  have hF_sub : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun Q : (punctured D (⊤ : Opens X)) => F Q.1) :=
    (mdifferentiableOn_iff_subtype (punctured D (⊤ : Opens X)) F).mp hF_md
  exact ⟨fun Q => F Q.1, hF_sub⟩

@[simp] lemma evalAtPointHolo_coe_apply (D : AnalyticDivisor X) (f : MeroField X)
    (hf : f ∈ riemannRochSpace (mapDivisor D))
    (Q : (punctured D (⊤ : Opens X) : Opens X)) :
    (evalAtPointHolo D f hf).1 Q = evalAtPoint Q.1 f := rfl

/-- The local analytic-extension condition for the analytic value function, using the
planar removable-singularity lemma at the support points. -/
lemma evalAtPointHolo_localExtendsAt (D : AnalyticDivisor X) (f : MeroField X)
    (hf : f ∈ riemannRochSpace (mapDivisor D)) (P : X) :
    localExtendsAt D (⊤ : Opens X) (evalAtPointHolo D f hf) P := by
  classical
  let m : MeroFun X := Quotient.out f
  have hm : mk X m = f := Quotient.out_eq f
  let c : ℂ := ctr P
  let H : ℂ → ℂ := rd m.toFun P
  have hbound : ((-(D P) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt H c := by
    have h := orderAt_ge_of_mem_riemannRochSpace_mapDivisor D hf P
    have hord : meromorphicOrderAt H c = orderAt P f := by
      rw [← hm]
      rfl
    rwa [hord]
  obtain ⟨G, hGAn, hGev⟩ :=
    exists_analytic_extension_local (m.meromorphic P) hbound
  refine ⟨G, hGAn, ?_⟩
  have hnear := evalAtPoint_mk_near P m
  have hpunct := eventually_symm_mem_punctured (D := D) (U := ⊤) (P := P) trivial
  filter_upwards [hGev, hnear, hpunct] with z hG hNear hPunct
  have hHoloRead : holoRead (punctured D (⊤ : Opens X)) P
      (evalAtPointHolo D f hf) z = evalAtPoint ((φ P).symm z) f := by
    unfold holoRead
    rw [extendByZero_apply_of_mem hPunct]
    rfl
  have hNear' : evalAtPoint ((φ P).symm z) f = H z := by
    have h := hNear
    rw [hm] at h
    exact h
  rw [hG, chartExpr, hHoloRead, hNear']

/-- The section of `O_X(D)` attached to `f ∈ L(mapDivisor D)`. -/
noncomputable def sectionOfRiemannRochSpace (D : AnalyticDivisor X) (f : MeroField X)
    (hf : f ∈ riemannRochSpace (mapDivisor D)) :
    ODSection D (⊤ : Opens X) :=
  ODSection.ofExtend (evalAtPointHolo D f hf)
    (fun P _ => evalAtPointHolo_localExtendsAt D f hf P)

lemma sectionClass_sectionOfRiemannRochSpace (D : AnalyticDivisor X) (f : MeroField X)
    (hf : f ∈ riemannRochSpace (mapDivisor D)) :
    sectionClass D (sectionOfRiemannRochSpace D f hf) = f := by
  classical
  let m : MeroFun X := Quotient.out f
  have hm : mk X m = f := Quotient.out_eq f
  change mk X (sectionMeroFun D (sectionOfRiemannRochSpace D f hf)) = f
  conv_rhs => rw [← hm]
  apply mk_eq_of_germEq
  intro P
  have hnear := evalAtPoint_mk_near P m
  have hpunct := eventually_symm_mem_punctured (D := D) (U := ⊤) (P := P) trivial
  filter_upwards [hnear, hpunct] with z hNear hPunct
  have htot : (sectionOfRiemannRochSpace D f hf).total ((φ P).symm z) =
      evalAtPoint ((φ P).symm z) f := by
    unfold ODSection.total
    rw [extendByZero_apply_of_mem hPunct]
    rfl
  have hNear' : evalAtPoint ((φ P).symm z) f = m.toFun ((φ P).symm z) := by
    have h := hNear
    rw [hm] at h
    exact h
  change (sectionOfRiemannRochSpace D f hf).total ((φ P).symm z) =
    m.toFun ((φ P).symm z)
  rw [htot, hNear']

lemma sectionClassLinearMapMapDivisor_surjective (D : AnalyticDivisor X) :
    Function.Surjective (sectionClassLinearMapMapDivisor D) := by
  intro f
  refine ⟨sectionOfRiemannRochSpace D f.1 f.2, ?_⟩
  apply Subtype.ext
  exact sectionClass_sectionOfRiemannRochSpace D f.1 f.2

/-- **The canonical linear equivalence**
`O_X(D)(X) ≃ₗ[ℂ] L(mapDivisor D)`. -/
noncomputable def odSectionLinearEquivRiemannRochSpace (D : AnalyticDivisor X) :
    ODSection D (⊤ : Opens X) ≃ₗ[ℂ] riemannRochSpace (mapDivisor D) :=
  LinearEquiv.ofBijective (sectionClassLinearMapMapDivisor D)
    ⟨sectionClassLinearMapMapDivisor_injective D,
      sectionClassLinearMapMapDivisor_surjective D⟩

@[simp] lemma odSectionLinearEquivRiemannRochSpace_apply (D : AnalyticDivisor X)
    (s : ODSection D (⊤ : Opens X)) :
    odSectionLinearEquivRiemannRochSpace D s =
      ⟨sectionClass D s, sectionClass_mem_riemannRochSpace_mapDivisor D s⟩ := rfl

/-- Unconditional finite-dimensionality of the global analytic sections of any
`O_X(D)`. -/
instance finiteDimensional_ODSection_top (D : AnalyticDivisor X) :
    FiniteDimensional ℂ (ODSection D (⊤ : Opens X)) :=
  (odSectionLinearEquivRiemannRochSpace D).symm.finiteDimensional

/-- The dimension of the analytic sections equals the algebraic `ell` of the transported
divisor. -/
lemma finrank_ODSection_eq_ell_mapDivisor (D : AnalyticDivisor X) :
    Module.finrank ℂ (ODSection D (⊤ : Opens X)) = ell (mapDivisor D) :=
  (odSectionLinearEquivRiemannRochSpace D).finrank_eq

/-- The dimension of the Čech `H⁰` on any finite cover agrees with the algebraic `ell`. -/
lemma finrank_cechH0_eq_ell_mapDivisor (D : AnalyticDivisor X) (𝒰 : FiniteCover X) :
    Module.finrank ℂ (CechH0 (analyticODSheaf D) 𝒰) = ell (mapDivisor D) := by
  rw [(RiemannSurface.EulerCharacteristic.cechH0LinearEquiv
    (ℱ := analyticODSheaf D) 𝒰).finrank_eq]
  exact finrank_ODSection_eq_ell_mapDivisor D

end SectionConstruction


/-! ## Algebraic Riemann--Roch transported to analytic divisors -/

section RiemannRochTransport

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

open KaehlerDifferential

/-- The degree of `n` times a place point divisor is `n`. -/
lemma degree_nsmul_single_placeAt (n : ℕ) (P : X) :
    Divisor.degree (n • Finsupp.single (placeAt P) (1 : ℤ)) = (n : ℤ) := by
  rw [map_nsmul, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed (placeAt P)]
  simp

/-- The transported algebraic Riemann--Roch formula for a divisor coming from `X`. -/
lemma riemannRoch_mapDivisor (D : AnalyticDivisor X) {eta : Ω[MeroField X⁄ℂ]} (heta : eta ≠ 0) :
    (ell (mapDivisor D) : ℤ) -
      (ell (canonicalDivisorOf heta - mapDivisor D) : ℤ)
      = Divisor.degree (mapDivisor D) + 1 -
        (AlgebraicCurve.genus ℂ (MeroField X) : ℤ) := by
  have hRR : FunctionFieldRiemannRoch ℂ (MeroField X) :=
    (riemannRoch_and_constantsAreBase (K := ℂ) (F := MeroField X)).1
  exact hRR heta (mapDivisor D)

/-- **Analytic Riemann--Roch** for an arbitrary analytic divisor `D`, expressed with the
algebraic `L`-space of the transported divisor.  The analytic `H⁰` is
`ODSection D ⊤`; the `H¹` term is `ell (K - mapDivisor D)`. -/
theorem analytic_riemannRoch (D : AnalyticDivisor X) {eta : Ω[MeroField X⁄ℂ]} (heta : eta ≠ 0) :
    (Module.finrank ℂ (ODSection D (⊤ : Opens X)) : ℤ)
        - (ell (canonicalDivisorOf heta - mapDivisor D) : ℤ)
      = analyticDegree D + 1 -
        (AlgebraicCurve.genus ℂ (MeroField X) : ℤ) := by
  rw [finrank_ODSection_eq_ell_mapDivisor D, ← mapDivisor_degree]
  exact riemannRoch_mapDivisor D heta

/-- Analytic Riemann--Roch with the analytic genus on the right, conditional on the genus
identification. -/
theorem analytic_riemannRoch_analyticGenus
    (hgenus : analyticGenus (X := X) = AlgebraicCurve.genus ℂ (MeroField X))
    (D : AnalyticDivisor X) {eta : Ω[MeroField X⁄ℂ]} (heta : eta ≠ 0) :
    (Module.finrank ℂ (ODSection D (⊤ : Opens X)) : ℤ)
        - (ell (canonicalDivisorOf heta - mapDivisor D) : ℤ)
      = analyticDegree D + 1 - (analyticGenus (X := X) : ℤ) := by
  rw [hgenus]
  exact analytic_riemannRoch D heta

/-- Riemann--Roch in the `L`-space formulation with the analytic dimension on the left. -/
theorem finrank_ODSection_sub_ell_eq (D : AnalyticDivisor X) :
    (Module.finrank ℂ (ODSection D (⊤ : Opens X)) : ℤ) -
        (ell (mapDivisor D) : ℤ) = 0 := by
  rw [finrank_ODSection_eq_ell_mapDivisor D]
  ring

end RiemannRochTransport


/-! ## The lower bound `genus ≤ analyticGenus` -/

section GenusLowerBound

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- **The algebraic genus is bounded by the analytic genus.**  On an isolating cover of a
point `P`, the Euler step for `O_X(nP)`, together with the `H⁰` dictionary and algebraic
Riemann--Roch, shows that the cover-dependent `H¹(O_X)` has dimension at least the
algebraic genus; the refinement upper bound then gives the inequality for `analyticGenus`. -/
theorem algebraicGenus_le_analyticGenus :
    AlgebraicCurve.genus ℂ (MeroField X) ≤ analyticGenus (X := X) := by
  classical
  let P : X := Classical.arbitrary X
  let g : ℕ := AlgebraicCurve.genus ℂ (MeroField X)
  let Sset : Finset X := {P}
  -- An isolating refinement of the fixed chart-disk cover at `P`.
  obtain ⟨𝒟, idx, ρ, hidx, hcenter, hUsub, hwithin, hUdisj, hVdisj,
      hnonimage, hinner⟩ :=
    RiemannSurface.CechBound.exists_bddRefinement_isolatingWithin
      (fixedChartDiskCover (X := X)) Sset (fun _ => Set.univ)
      (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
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
        have hQmem : (Q : X) ∈ Sset := Q.2
        simp only [Sset, Finset.mem_singleton] at hQmem
        exact hQmem
      have hQP : Q = P' := Subtype.ext hQval
      subst hQP
      exact hi rfl
    · have hPouter : P ∈ (𝒟.U i : Set X) := 𝒟.inner_subset_outer i hPmem
      exact hnonimage i hir P' (by simpa using hPouter)
  have hZero : Subsingleton (CechH1 (skyscraperSheaf (X := X) P) 𝒰) :=
    cechH1_skyscraper_subsingleton_of_unique (X := X) P 𝒰 i0 hi0_mem hother
  have hSes : ∀ n : ℕ, RiemannSurface.SixTerm.ShortExactOnCover 𝒰
      (divisorInclHom (n • pointDivisor P) P)
      (principalPartHom (n • pointDivisor P) P) := by
    intro n
    refine shortExactOnCover_of_isolating (n • pointDivisor P) P 𝒟 Sset
      (by simp [Sset]) idx hidx hcenter hUdisj hnonimage ?_
    intro Q hQ
    by_contra hQS
    have hQP : Q ≠ P := by
      intro hQP
      exact hQS (by simp [Sset, hQP])
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
    apply hQ
    rw [Finsupp.add_apply, Finsupp.smul_apply, pointDivisor_apply_of_ne hQP,
      smul_zero]
    simp
  have hfinH1 : ∀ n : ℕ, FiniteDimensional ℂ
      (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) := by
    intro n
    induction n with
    | zero =>
      have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
      rw [hzero]
      exact finiteDimensional_cechH1_ODZero (X := X) 𝒟
    | succ n ih =>
      haveI := ih
      have h := finiteDimensional_cechH1_add_point (X := X)
        (n • pointDivisor P) P 𝒰 (hSes n) hZero
      have hsucc : (n + 1) • pointDivisor P =
          n • pointDivisor P + pointDivisor P :=
        AddMonoid.nsmul_succ n (pointDivisor P)
      rw [hsucc]
      exact h
  -- The Euler step in `ℤ`-valued form.
  have heuler : ∀ n : ℕ,
      (Module.finrank ℂ (CechH0 (analyticODSheaf ((n + 1) • pointDivisor P)) 𝒰) : ℤ)
        - (Module.finrank ℂ (CechH0 (analyticODSheaf (n • pointDivisor P)) 𝒰) : ℤ)
        + (Module.finrank ℂ (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) : ℤ)
        - (Module.finrank ℂ (CechH1 (analyticODSheaf ((n + 1) • pointDivisor P)) 𝒰) : ℤ)
        = 1 := by
    intro n
    haveI : FiniteDimensional ℂ (CechH0 (analyticODSheaf (n • pointDivisor P)) 𝒰) :=
      finiteDimensional_cechH0_of_ODSection_top (X := X) _ 𝒰
    haveI : FiniteDimensional ℂ
        (CechH0 (analyticODSheaf (n • pointDivisor P + pointDivisor P)) 𝒰) :=
      finiteDimensional_cechH0_of_ODSection_top (X := X) _ 𝒰
    haveI : FiniteDimensional ℂ
        (CechH0 (skyscraperSheaf (X := X) P) 𝒰) :=
      finiteDimensional_cechH0_skyscraper (X := X) (𝒰 := 𝒰) P
    haveI : FiniteDimensional ℂ
        (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) := hfinH1 n
    haveI : FiniteDimensional ℂ
        (CechH1 (analyticODSheaf (n • pointDivisor P + pointDivisor P)) 𝒰) := by
      have hsucc : n • pointDivisor P + pointDivisor P =
          (n + 1) • pointDivisor P := (AddMonoid.nsmul_succ n (pointDivisor P)).symm
      rw [hsucc]
      exact hfinH1 (n + 1)
    have hstep := RiemannSurface.EulerCharacteristic.eulerStep_of_shortExact
      (𝒱 := 𝒰)
      (ℱ' := analyticODSheaf (n • pointDivisor P))
      (ℱ := analyticODSheaf (n • pointDivisor P + pointDivisor P))
      (ℱ'' := skyscraperSheaf (X := X) P)
      (ι := divisorInclHom (n • pointDivisor P) P)
      (π := principalPartHom (n • pointDivisor P) P)
      (hSes n) hZero
    have hnsucc : n • pointDivisor P + pointDivisor P =
        (n + 1) • pointDivisor P :=
      (AddMonoid.nsmul_succ n (pointDivisor P)).symm
    rw [hnsucc] at hstep
    have hsk : (Module.finrank ℂ (CechH0 (skyscraperSheaf (X := X) P) 𝒰) : ℤ) = 1 := by
      rw [finrank_cechH0_skyscraper (X := X) (𝒰 := 𝒰) P]
      simp
    rw [hsk] at hstep
    exact hstep
  -- Algebraic data.
  obtain ⟨heta, heta_ne⟩ : ∃ eta : Ω[MeroField X⁄ℂ], eta ≠ 0 :=
    exists_ne 0
  let K : Divisor ℂ (MeroField X) := canonicalDivisorOf heta_ne
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := MeroField X)
  have hRR : FunctionFieldRiemannRoch ℂ (MeroField X) := hpair.1
  have hC : ConstantsAreBase ℂ (MeroField X) := hpair.2
  have hKell : (ell K : ℤ) = (g : ℤ) := by
    have h0 := hRR heta_ne (0 : Divisor ℂ (MeroField X))
    rw [map_zero, sub_zero, ell_zero_eq_one_of_constantsAreBase hC] at h0
    simp only [zero_add] at h0
    dsimp [K, g]
    omega
  have hstepAlg : ∀ n : ℕ,
      (ell (mapDivisor ((n + 1) • pointDivisor P)) : ℤ)
          - (ell (mapDivisor (n • pointDivisor P)) : ℤ)
        = 1 + ((ell (K - mapDivisor ((n + 1) • pointDivisor P)) : ℤ)
          - (ell (K - mapDivisor (n • pointDivisor P)) : ℤ)) := by
    intro n
    have h1 := hRR heta_ne (mapDivisor (n • pointDivisor P))
    have h2 := hRR heta_ne (mapDivisor ((n + 1) • pointDivisor P))
    have hmapn : mapDivisor (n • pointDivisor P) =
        n • Finsupp.single (placeAt P) (1 : ℤ) := by
      rw [mapDivisor_nsmul, mapDivisor_pointDivisor]
    have hmapn1 : mapDivisor ((n + 1) • pointDivisor P) =
        (n + 1) • Finsupp.single (placeAt P) (1 : ℤ) := by
      rw [mapDivisor_nsmul, mapDivisor_pointDivisor]
    have hd1 : Divisor.degree (mapDivisor (n • pointDivisor P)) = (n : ℤ) := by
      rw [hmapn]
      exact degree_nsmul_single_placeAt n P
    have hd2 : Divisor.degree (mapDivisor ((n + 1) • pointDivisor P)) = ((n + 1 : ℕ) : ℤ) := by
      rw [hmapn1]
      exact degree_nsmul_single_placeAt (n + 1) P
    push_cast at hd2
    rw [hd1] at h1
    rw [hd2] at h2
    linarith
  -- The two Euler characteristics have the same differences.
  have hdiff : ∀ n : ℕ,
      (Module.finrank ℂ (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) : ℤ)
          - (ell (K - mapDivisor (n • pointDivisor P)) : ℤ)
        = (Module.finrank ℂ (CechH1 (analyticODSheaf ((n + 1) • pointDivisor P)) 𝒰) : ℤ)
          - (ell (K - mapDivisor ((n + 1) • pointDivisor P)) : ℤ) := by
    intro n
    have he := heuler n
    rw [finrank_cechH0_eq_ell_mapDivisor ((n + 1) • pointDivisor P) 𝒰,
      finrank_cechH0_eq_ell_mapDivisor (n • pointDivisor P) 𝒰] at he
    have ha := hstepAlg n
    linarith
  have hconst : ∀ n : ℕ, n ≤ 2 * g →
      (Module.finrank ℂ (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) : ℤ)
          - (ell (K - mapDivisor (n • pointDivisor P)) : ℤ)
        = (Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) : ℤ)
          - (g : ℤ) := by
    intro n hn
    induction n with
    | zero =>
      have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
      rw [hzero, mapDivisor_zero, sub_zero, hKell]
    | succ n ih =>
      have hn' : n ≤ 2 * g := by omega
      have hih := ih hn'
      have hd := hdiff n
      rw [← hd, hih]
  -- Vanishing of `L(K - 2g P)`.
  have hdegK : Divisor.degree K = 2 * (g : ℤ) - 2 := by
    dsimp [K, g]
    exact degree_canonicalDivisor_eq_of_riemannRoch hRR hC heta_ne
  have hKzero : ell (K - mapDivisor ((2 * g) • pointDivisor P)) = 0 := by
    apply ell_eq_zero_of_degree_neg
    have hmap : mapDivisor ((2 * g) • pointDivisor P) =
        (2 * g) • Finsupp.single (placeAt P) (1 : ℤ) := by
      rw [mapDivisor_nsmul, mapDivisor_pointDivisor]
    have hdegD : Divisor.degree (mapDivisor ((2 * g) • pointDivisor P)) =
        ((2 * g : ℕ) : ℤ) := by
      rw [hmap]
      exact degree_nsmul_single_placeAt (2 * g) P
    rw [map_sub, hdegK, hdegD]
    push_cast
    have hg0 : (0 : ℤ) ≤ (g : ℤ) := Nat.cast_nonneg g
    linarith
  have hfinal := hconst (2 * g) le_rfl
  rw [hKzero] at hfinal
  have hle : (g : ℤ) ≤
      (Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) : ℤ) := by
    have hnonneg : (0 : ℤ) ≤
        (Module.finrank ℂ (CechH1 (analyticODSheaf ((2 * g) • pointDivisor P)) 𝒰) : ℤ) :=
      Int.natCast_nonneg _
    omega
  have hleNat : g ≤ Module.finrank ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) := by
    exact_mod_cast hle
  have hleGen : Module.finrank ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) ≤ analyticGenus (X := X) :=
    finrank_cechH1_ODZero_le_genus (X := X) ρ
  exact le_trans hleNat hleGen

end GenusLowerBound


/-! ## The analytic genus and its comparison with the algebraic genus -/

section AnalyticGenusComparison

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- `analyticGenus X` is the dimension of `Ȟ¹(O_X)` on the fixed chart-disk cover. -/
lemma analyticGenus_eq_finrank_cechH1_ODZero :
    analyticGenus (X := X) = Module.finrank ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        (fixedChartDiskCover (X := X)).innerFiniteCover) := by
  unfold analyticGenus
  rw [← RiemannSurface.CechBound.finrank_cechH1_eq_finrank_H1Bdd]
  rw [← (cechH1ODZeroLinearEquiv (X := X)
    (𝒰 := (fixedChartDiskCover (X := X)).innerFiniteCover)).finrank_eq]

/-- Conditional genus identification: the missing analytic input is the cover-independent
upper bound `dim Ȟ¹(O_X) ≤ genus`. -/
theorem analyticGenus_eq_genus_of_finrank_le
    (h : Module.finrank ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        (fixedChartDiskCover (X := X)).innerFiniteCover) ≤
      AlgebraicCurve.genus ℂ (MeroField X)) :
    analyticGenus (X := X) = AlgebraicCurve.genus ℂ (MeroField X) := by
  have hle := algebraicGenus_le_analyticGenus (X := X)
  rw [analyticGenus_eq_finrank_cechH1_ODZero] at hle ⊢
  omega

/-- Conditional genus identification in the form `analyticGenus ≤ genus`. -/
theorem analyticGenus_eq_genus_of_le
    (h : analyticGenus (X := X) ≤ AlgebraicCurve.genus ℂ (MeroField X)) :
    analyticGenus (X := X) = AlgebraicCurve.genus ℂ (MeroField X) :=
  le_antisymm h (algebraicGenus_le_analyticGenus (X := X))

end AnalyticGenusComparison

/-! ## Analytic Weierstrass gaps and the hyperelliptic characterization -/

section AnalyticWeierstrass

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [CompactSpace X]

/-- An analytic pole order at `P`: a nonzero meromorphic function regular away from `P`
and with a pole of exact order `n` at `P`. -/
def IsAnalyticPoleOrder (P : X) (n : ℕ) : Prop :=
  ∃ f : MeroField X, f ≠ 0 ∧
    (∀ Q : X, Q ≠ P → (0 : WithTop ℤ) ≤ orderAt Q f) ∧
    orderAt P f = ((-(n : ℤ)) : WithTop ℤ)

lemma isAnalyticPoleOrder_iff (P : X) (n : ℕ) :
    IsAnalyticPoleOrder P n ↔
      RiemannSurface.Weierstrass.IsPoleOrder (MeroField X) (placeAt P) n := by
  constructor
  · rintro ⟨f, hf0, hreg, hP⟩
    refine ⟨f, hf0, ?_, ?_⟩
    · intro q hq
      obtain ⟨Q, rfl⟩ := toPlace_surjective (X := X) q
      by_cases hQP : Q = P
      · subst hQP
        exact (hq rfl).elim
      · have h := hreg Q hQP
        rw [orderAt_eq_placeAt_ord Q hf0] at h
        exact WithTop.coe_le_coe.mp h
    · have h := hP
      rw [orderAt_eq_placeAt_ord P hf0] at h
      exact WithTop.coe_eq_coe.mp h
  · rintro ⟨f, hf0, hreg, hP⟩
    refine ⟨f, hf0, ?_, ?_⟩
    · intro Q hQP
      have hq : placeAt Q ≠ placeAt P := by
        intro h
        exact hQP (toPlace_injective (X := X) h)
      have h := hreg (placeAt Q) hq
      rw [orderAt_eq_placeAt_ord Q hf0]
      exact WithTop.coe_le_coe.mpr h
    · rw [orderAt_eq_placeAt_ord P hf0]
      exact congrArg (fun z : ℤ => (z : WithTop ℤ)) hP

/-- The analytic Weierstrass semigroup of pole orders at `P`, transported along
`toPlaceEquiv`. -/
noncomputable def analyticWeierstrassSemigroup (P : X) : AddSubmonoid ℕ :=
  RiemannSurface.Weierstrass.weierstrassSemigroup (MeroField X) (placeAt P)

lemma mem_analyticWeierstrassSemigroup_iff (P : X) (n : ℕ) :
    n ∈ analyticWeierstrassSemigroup P ↔ IsAnalyticPoleOrder P n := by
  rw [analyticWeierstrassSemigroup, RiemannSurface.Weierstrass.mem_weierstrassSemigroup_iff]
  exact (isAnalyticPoleOrder_iff P n).symm

/-- The analytic Weierstrass gap set at `P`. -/
noncomputable def analyticWeierstrassGaps (P : X) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 * AlgebraicCurve.genus ℂ (MeroField X))).filter
    fun n => ¬ IsAnalyticPoleOrder P n

lemma analyticWeierstrassGaps_eq (P : X) :
    analyticWeierstrassGaps P =
      RiemannSurface.Weierstrass.weierstrassGaps (MeroField X) (placeAt P) := by
  classical
  unfold analyticWeierstrassGaps RiemannSurface.Weierstrass.weierstrassGaps
  apply Finset.filter_congr
  intro n _
  rw [isAnalyticPoleOrder_iff P n, RiemannSurface.Weierstrass.mem_weierstrassSemigroup_iff]

/-- **Unconditional analytic Weierstrass gap count.**  The number of gaps at any point
equals the algebraic genus of the function field `MeroField X`. -/
theorem analyticWeierstrassGaps_card_eq_genus (P : X) :
    (analyticWeierstrassGaps P).card =
      AlgebraicCurve.genus ℂ (MeroField X) := by
  rw [analyticWeierstrassGaps_eq]
  exact RiemannSurface.Weierstrass.weierstrassGaps_card_eq_genus
    (F := MeroField X) (placeAt P)

/-- The gap count equals `analyticGenus X` once the genus identification is supplied. -/
theorem analyticWeierstrassGaps_card_eq_analyticGenus
    (hgenus : analyticGenus (X := X) = AlgebraicCurve.genus ℂ (MeroField X)) (P : X) :
    (analyticWeierstrassGaps P).card = analyticGenus (X := X) := by
  rw [analyticWeierstrassGaps_card_eq_genus, hgenus]

/-- The same statement with the explicit cover-dependent upper-bound hypothesis. -/
theorem analyticWeierstrassGaps_card_eq_analyticGenus_of_finrank_le
    (h : Module.finrank ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        (fixedChartDiskCover (X := X)).innerFiniteCover) ≤
      AlgebraicCurve.genus ℂ (MeroField X)) (P : X) :
    (analyticWeierstrassGaps P).card = analyticGenus (X := X) :=
  analyticWeierstrassGaps_card_eq_analyticGenus
    (analyticGenus_eq_genus_of_finrank_le h) P

/-- An analytic Weierstrass point: the gap set differs from `{1, ..., g}`. -/
def IsAnalyticWeierstrassPoint (P : X) : Prop :=
  analyticWeierstrassGaps P ≠
    Finset.Icc 1 (AlgebraicCurve.genus ℂ (MeroField X))

lemma isAnalyticWeierstrassPoint_iff (P : X) :
    IsAnalyticWeierstrassPoint P ↔
      RiemannSurface.Weierstrass.IsWeierstrassPoint (MeroField X) (placeAt P) := by
  unfold IsAnalyticWeierstrassPoint RiemannSurface.Weierstrass.IsWeierstrassPoint
  rw [analyticWeierstrassGaps_eq]

/-- A compact Riemann surface is analytically hyperelliptic if its algebraic genus is at
least two and some point admits a meromorphic function with a double pole there only. -/
def IsAnalyticHyperelliptic : Prop :=
  2 ≤ AlgebraicCurve.genus ℂ (MeroField X) ∧ ∃ P : X, IsAnalyticPoleOrder P 2

lemma isAnalyticHyperelliptic_iff_weierstrass :
    IsAnalyticHyperelliptic (X := X) ↔
      RiemannSurface.Weierstrass.IsHyperelliptic (MeroField X) := by
  constructor
  · intro h
    change 2 ≤ AlgebraicCurve.genus ℂ (MeroField X) ∧
      ∃ P : X, IsAnalyticPoleOrder P 2 at h
    rcases h with ⟨hg, P, hP⟩
    refine ⟨hg, placeAt P, ?_⟩
    exact (RiemannSurface.Weierstrass.mem_weierstrassSemigroup_iff
      (MeroField X) (placeAt P) 2).mpr ((isAnalyticPoleOrder_iff P 2).mp hP)
  · intro h
    change 2 ≤ AlgebraicCurve.genus ℂ (MeroField X) ∧
      ∃ w : Place ℂ (MeroField X), (2 : ℕ) ∈
        RiemannSurface.Weierstrass.weierstrassSemigroup (MeroField X) w at h
    rcases h with ⟨hg, w, hw⟩
    obtain ⟨P, rfl⟩ := toPlace_surjective (X := X) w
    refine ⟨hg, P, (isAnalyticPoleOrder_iff P 2).mpr ?_⟩
    exact (RiemannSurface.Weierstrass.mem_weierstrassSemigroup_iff
      (MeroField X) (placeAt P) 2).mp hw

/-- Hyperellipticity as a gap condition at a single point. -/
lemma isAnalyticHyperelliptic_iff_exists_gap_two :
    IsAnalyticHyperelliptic (X := X) ↔
      2 ≤ AlgebraicCurve.genus ℂ (MeroField X) ∧
        ∃ P : X, (2 : ℕ) ∉ analyticWeierstrassGaps P := by
  constructor
  · intro h
    change 2 ≤ AlgebraicCurve.genus ℂ (MeroField X) ∧
      ∃ P : X, IsAnalyticPoleOrder P 2 at h
    rcases h with ⟨hg, P, hP⟩
    refine ⟨hg, P, ?_⟩
    classical
    unfold analyticWeierstrassGaps
    rw [Finset.mem_filter]
    intro hmem
    exact hmem.2 hP
  · intro h
    change 2 ≤ AlgebraicCurve.genus ℂ (MeroField X) ∧
      ∃ P : X, IsAnalyticPoleOrder P 2
    rcases h with ⟨hg, P, hP⟩
    refine ⟨hg, P, ?_⟩
    classical
    unfold analyticWeierstrassGaps at hP
    rw [Finset.mem_filter] at hP
    by_contra hno
    apply hP
    refine ⟨?_, hno⟩
    exact Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩

end AnalyticWeierstrass

end RiemannSurface.MeroField

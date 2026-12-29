/-
Jacobi inversion at the coordinate model, and its basis-free form.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's.  Pin source
for the transcribed headline is wired below.

The transcribed row is Jacobi inversion presented in a basis `b` of the first-kind differentials:
for every vector `u : Fin n → ℂ` there is a degree-zero divisor whose Abel–Jacobi vector is `u` up
to a period.  The proof is the pin's: every first-kind differential has a primitive along every path
and two primitives differ by a constant (`FibreSumProof.PrimOK`), so the Abel–Jacobi vector of a
segment is a difference of primitives (`FibreSumProof.abelJacobiVec_local`); the values of the `n`
differentials at the places span `ℂ^n` over `ℂ` (otherwise a first-kind form vanishing at every
place would vanish, `span_ev_eq_top`), which linearises the local inversion at a frame of `n`
places; the divisors supported on that frame whose Abel–Jacobi vector is near `u` therefore fill a
neighbourhood of `u`, and being the trace of an additive subgroup with interior they are
everything.

The second row is the same statement in the curve's own vocabulary, with the coordinate model
removed: `FirstKind F`, `abelJacobi`, `periodLattice` and the single datum `IsFunctionField ℂ F`.
It is read off the first by choosing a basis (`firstKindBasis`) and translating the two memberships
along that basis with `abelJacobiDiv_apply_basis` and `map_coordinates_periodLattice`.

The chart-reading, straight-segment and local Abel–Jacobi prelude is not carried here: it is
`AbelJacobi/FibreSumConstancy.lean`'s `FibreSumProof` block, homed once and imported.  What this
module adds to the prelude is the linearisation at the frame — `ev`, `ev_apply`,
`deriv_chartRead_dCoordFn_ne_zero`, `eq_zero_of_forall_ev`, `span_ev_eq_top` — which is private
here and carries no consumer outside this module.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.FrameExistence
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeReal
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Topology.LocallyConstant.Basic
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ChartReading

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace JacobiInversionProof

/-! ## The values of the first-kind differentials at the places -/

section Frame

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The value of a first-kind differential at a place, as a `ℂ`-linear functional: the reading of
the form in the chart at the place, at the place. -/
private def ev (hgen : ∀ v : Place ℂ F, v.DCoordGenerates) (P : Place ℂ F) :
    ↥(regularDifferentials ℂ F) →ₗ[ℂ] ℂ where
  toFun η := P.readDifferential (η : Ω[F⁄ℂ]) (extChartAt 𝓘(ℂ, ℂ) P P)
  map_add' η η' := by
    have hdc : P.DCoordGenerates := hgen P
    have hcenter : ∀ f : F, P.chartRead f (extChartAt 𝓘(ℂ, ℂ) P P) = P.evalAt f := fun f => by
      rw [Place.chartRead_apply, extChartAt_to_inv]
    have hcoeff : ∀ ξ : ↥(regularDifferentials ℂ F),
        P.differentialCoeff (ξ : Ω[F⁄ℂ]) ∈ P.toValuationSubring := fun ξ =>
      PrimitiveAlongProof.differentialCoeff_mem ξ.2 P
    have hadd : P.differentialCoeff ((η : Ω[F⁄ℂ]) + (η' : Ω[F⁄ℂ])) =
        P.differentialCoeff (η : Ω[F⁄ℂ]) + P.differentialCoeff (η' : Ω[F⁄ℂ]) :=
      P.differentialCoeff_unique (by
        rw [add_smul, P.differentialCoeff_smul_dCoord, P.differentialCoeff_smul_dCoord])
    simp only [Place.readDifferential_apply, hcenter, Submodule.coe_add]
    rw [hadd, Place.evalAt_add P (Place.isRational_of_isCurveOver P) (hcoeff η) (hcoeff η'),
      add_mul]
  map_smul' c η := by
    have hdc : P.DCoordGenerates := hgen P
    have hcenter : ∀ f : F, P.chartRead f (extChartAt 𝓘(ℂ, ℂ) P P) = P.evalAt f := fun f => by
      rw [Place.chartRead_apply, extChartAt_to_inv]
    have hcoeff : P.differentialCoeff (η : Ω[F⁄ℂ]) ∈ P.toValuationSubring :=
      PrimitiveAlongProof.differentialCoeff_mem η.2 P
    have hsmul : P.differentialCoeff (c • (η : Ω[F⁄ℂ])) =
        algebraMap ℂ F c * P.differentialCoeff (η : Ω[F⁄ℂ]) :=
      P.differentialCoeff_unique (by
        rw [mul_smul, P.differentialCoeff_smul_dCoord, algebraMap_smul])
    simp only [Place.readDifferential_apply, hcenter, Submodule.coe_smul,
      RingHom.id_apply, smul_eq_mul]
    rw [hsmul, Place.evalAt_mul P (Place.isRational_of_isCurveOver P) (P.algebraMap_mem' c)
      hcoeff, Place.evalAt_algebraMap, mul_assoc]

/-- The value of a first-kind differential at a place is its reading at the centre of the chart. -/
private theorem ev_apply (hgen : ∀ v : Place ℂ F, v.DCoordGenerates) (P : Place ℂ F)
    (η : ↥(regularDifferentials ℂ F)) :
    ev hgen P η = P.readDifferential (η : Ω[F⁄ℂ]) (extChartAt 𝓘(ℂ, ℂ) P P) := rfl

variable [T2Space (Place ℂ F)]

/-- The reading of `dCoordFn` in its own chart has nonzero derivative at the centre: that reading
has meromorphic order one there. -/
private theorem deriv_chartRead_dCoordFn_ne_zero (hF : PrimitiveAlongProof.ChartCompatible F)
    (P : Place ℂ F) :
    deriv (P.chartRead P.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
  set c : ℂ := extChartAt 𝓘(ℂ, ℂ) P P with hc
  have hmem : P.dCoordFn ∈ P.toValuationSubring :=
    Place.mem_of_ord_nonneg P (Place.ne_zero_of_ord_eq_one P P.ord_dCoordFn)
      (by rw [P.ord_dCoordFn]; exact zero_le_one)
  have hπ0 : P.dCoordFn ≠ 0 := Place.ne_zero_of_ord_eq_one P P.ord_dCoordFn
  have hA : AnalyticAt ℂ (P.chartRead P.dCoordFn) c :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF P hmem
  obtain ⟨-, hord⟩ := hF P.dCoordFn hπ0 P
  rw [P.ord_dCoordFn] at hord
  change meromorphicOrderAt (P.chartRead P.dCoordFn) c = ((1 : ℤ) : WithTop ℤ) at hord
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hA.meromorphicAt).1 hord
  simp only [zpow_one, smul_eq_mul] at hfg
  have hcont : ContinuousAt (fun z => (z - c) * g z) c := by
    have := hg.continuousAt
    fun_prop
  have hfull : (P.chartRead P.dCoordFn) =ᶠ[𝓝 c] fun z => (z - c) * g z :=
    (hA.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).1 hfg
  rw [hfull.deriv_eq]
  have hd : HasDerivAt (fun z => (z - c) * g z) (1 * g c + (c - c) * deriv g c) c :=
    ((hasDerivAt_id c).sub_const c).mul hg.differentiableAt.hasDerivAt
  rw [hd.deriv]
  simpa using hg0

/-- **A first-kind form vanishing at every place is zero.**  The order of any other first-kind
form is nonnegative everywhere and positive wherever the form is nonzero, so its divisor of zeros
would be a divisor of the whole curve; the curve has infinitely many places. -/
private theorem eq_zero_of_forall_ev [HasCanonicalDivisor (K := ℂ) (F := F)]
    (hF : PrimitiveAlongProof.ChartCompatible F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates) (P₀ : Place ℂ F)
    {η : Ω[F⁄ℂ]} (hη : η ∈ regularDifferentials ℂ F)
    (h : ∀ P : Place ℂ F, P.readDifferential η (extChartAt 𝓘(ℂ, ℂ) P P) = 0) : η = 0 := by
  by_contra hη0
  have hinf : Infinite (Place ℂ F) := ReciprocityAssembly.infinite_place P₀
  have hpos : ∀ P : Place ℂ F, 0 < P.ordDifferential η := by
    intro P
    have hdc : P.DCoordGenerates := hgen P
    have hP := h P
    rw [Place.readDifferential_apply, Place.chartRead_apply, extChartAt_to_inv,
      mul_eq_zero_iff_right (deriv_chartRead_dCoordFn_ne_zero hF P)] at hP
    have hne : P.differentialCoeff η ≠ 0 := by
      intro h0
      apply hη0
      rw [← P.differentialCoeff_smul_dCoord η, h0, zero_smul]
    exact Place.ord_pos_of_evalAt_eq_zero P (Place.isRational_of_isCurveOver P) hne
      (PrimitiveAlongProof.differentialCoeff_mem hη P) hP
  obtain ⟨D, hD⟩ := HasCanonicalDivisor.exists_divisor (K := ℂ) (F := F) η hη0
  have hsupp : (Set.univ : Set (Place ℂ F)) ⊆ ↑D.support := by
    intro P _
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hD P]
    exact (hpos P).ne'
  have hfin : (Set.univ : Set (Place ℂ F)).Finite := D.support.finite_toSet.subset hsupp
  exact (Set.finite_univ_iff.1 hfin).not_infinite hinf

/-- **The values of a basis of first-kind differentials at the places span the coordinate space**:
a linear functional vanishing on all of them vanishes on the basis, so the basis element it reads
against is zero. -/
private theorem span_ev_eq_top [HasCanonicalDivisor (K := ℂ) (F := F)]
    (hF : PrimitiveAlongProof.ChartCompatible F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates) (P₀ : Place ℂ F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F)) :
    Submodule.span ℂ (Set.range fun P : Place ℂ F => fun i => ev hgen P (b i)) = ⊤ := by
  by_contra hlt
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hlt)
  set c : Fin n → ℂ := fun i => f (fun j => if i = j then 1 else 0) with hc
  have hfx : ∀ x : Fin n → ℂ, f x = ∑ i, x i * c i := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    rfl
  set η : ↥(regularDifferentials ℂ F) := ∑ i, c i • b i with hηdef
  have hev : ∀ P : Place ℂ F, P.readDifferential (η : Ω[F⁄ℂ]) (extChartAt 𝓘(ℂ, ℂ) P P) = 0 := by
    intro P
    have h1 : ev hgen P η = ∑ i, c i * ev hgen P (b i) := by
      simp only [hηdef, map_sum, map_smul, smul_eq_mul]
    have h2 : f (fun i => ev hgen P (b i)) = 0 := by
      have hmem := hker (Submodule.subset_span ⟨P, rfl⟩)
      simpa using hmem
    have h3 : ∑ i, ev hgen P (b i) * c i = 0 := by
      rw [← hfx]
      exact h2
    calc P.readDifferential (η : Ω[F⁄ℂ]) (extChartAt 𝓘(ℂ, ℂ) P P)
        = ev hgen P η := (ev_apply hgen P η).symm
      _ = ∑ i, c i * ev hgen P (b i) := h1
      _ = 0 := by
        rw [Finset.sum_congr rfl fun i _ => mul_comm (c i) (ev hgen P (b i))]
        exact h3
  have hη0 : (η : Ω[F⁄ℂ]) = 0 := eq_zero_of_forall_ev hF hgen P₀ η.2 hev
  have hη0' : η = 0 := Subtype.ext hη0
  have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent c hη0'
  apply hf0
  ext x
  simp [hfx, hc0]

end Frame

end JacobiInversionProof

open JacobiInversionProof in

/-- **Jacobi inversion at a basis of the first-kind differentials**: every vector is the
Abel–Jacobi vector of a degree-zero divisor, up to a period of the path lattice. -/
theorem exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (u : Fin n → ℂ) :
    ∃ D : Divisor ℂ F, Divisor.degree D = 0 ∧
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D - u ∈
        pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
  classical
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have hess : Algebra.EssFiniteType ℂ F :=
      essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  set bb : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hbb
  have hbreg : ∀ i, bb i ∈ regularDifferentials ℂ F := fun i => (b i).2
  have hprim : ∀ i, FibreSumProof.PrimOK (bb i) := fun i =>
    exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF (bb i) (hbreg i)
  have hconn : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  have hpath : PathConnectedSpace (Place ℂ F) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set Λ := pathPeriodLattice bb with hΛ
  let S : AddSubgroup (Fin n → ℂ) :=
    { carrier := {x | ∃ D : Divisor ℂ F, Divisor.degree D = 0 ∧ abelJacobiDiv bb P₀ D - x ∈ Λ}
      zero_mem' := ⟨0, map_zero _, by simp [Λ.zero_mem]⟩
      add_mem' := by
        rintro x y ⟨D₁, hD₁, hx⟩ ⟨D₂, hD₂, hy⟩
        refine ⟨D₁ + D₂, by rw [map_add, hD₁, hD₂, add_zero], ?_⟩
        rw [map_add]
        convert Λ.add_mem hx hy using 1
        abel
      neg_mem' := by
        rintro x ⟨D, hD, hx⟩
        refine ⟨-D, by rw [map_neg, hD, neg_zero], ?_⟩
        rw [map_neg]
        convert Λ.neg_mem hx using 1
        abel }
  suffices hS : (S : Set (Fin n → ℂ)) = Set.univ by
    have hu : u ∈ (S : Set (Fin n → ℂ)) := hS ▸ Set.mem_univ u
    exact hu
  set v : Place ℂ F → (Fin n → ℂ) := fun P => fun i => ev hgen P (b i) with hv
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' ℂ v
  have hfin : Finite κ := hli.finite
  have hfintype : Fintype κ := Fintype.ofFinite κ
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (v ∘ a)) := by
    rw [hspan, hv, span_ev_eq_top hF' hgen P₀ b]
  let β : Module.Basis κ ℂ (Fin n → ℂ) := Module.Basis.mk hli htop
  have hβ : ∀ k, β k = v (a k) := fun k => by simp [β, Module.Basis.mk_apply]
  choose r hr htar hgood hΦex using fun k => FibreSumProof.exists_ball hF' hgen bb hbreg (a k)
  choose Φ hΦ using fun k i => hΦex k i
  set c : κ → ℂ := fun k => extChartAt 𝓘(ℂ, ℂ) (a k) (a k) with hc
  set loc : κ → (κ → ℂ) → (Fin n → ℂ) := fun k w i => Φ k i (w k) - Φ k i (c k) with hloc
  set G : (κ → ℂ) → (Fin n → ℂ) := fun w => ∑ k, loc k w with hG
  have hGc : G c = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    funext i
    simp [hloc]
  have hderivΦ : ∀ k i, HasStrictDerivAt (Φ k i) (v (a k) i) (c k) := by
    intro k i
    have hd : DifferentiableOn ℂ (Φ k i) (Metric.ball (c k) (r k)) :=
      fun z hz => (hΦ k i z hz).differentiableAt.differentiableWithinAt
    have hA : AnalyticAt ℂ (Φ k i) (c k) :=
      hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr k)))
    have hstrict := hA.hasStrictDerivAt
    rwa [(hΦ k i (c k) (Metric.mem_ball_self (hr k))).deriv] at hstrict
  let e : (κ → ℂ) ≃L[ℂ] (Fin n → ℂ) := β.equivFun.symm.toContinuousLinearEquiv
  have he : ∀ w : κ → ℂ, e w = ∑ k, w k • v (a k) := fun w => by
    simp only [e, LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equivFun_symm_apply, hβ]
  have hGderiv : HasStrictFDerivAt G (e : (κ → ℂ) →L[ℂ] (Fin n → ℂ)) c := by
    rw [hasStrictFDerivAt_pi']
    intro i
    have hsum : HasStrictFDerivAt (fun w : κ → ℂ => ∑ k, (Φ k i (w k) - Φ k i (c k)))
        (∑ k, (ContinuousLinearMap.toSpanSingleton ℂ (v (a k) i)).comp
          (ContinuousLinearMap.proj k)) c := by
      refine HasStrictFDerivAt.fun_sum fun k _ => ?_
      exact ((hderivΦ k i).hasStrictFDerivAt.comp c (hasStrictFDerivAt_apply k c)).sub_const _
    have hfun : (fun w : κ → ℂ => G w i) = fun w => ∑ k, (Φ k i (w k) - Φ k i (c k)) := by
      funext w
      simp [hG, hloc, Finset.sum_apply]
    rw [hfun]
    refine hsum.congr_fderiv ?_
    ext w
    simp [he]
  have hmap := hGderiv.map_nhds_eq_of_equiv
  rw [hGc] at hmap
  set U : Set (κ → ℂ) := Set.pi Set.univ fun k => Metric.ball (c k) (r k) with hU
  have hUc : U ∈ 𝓝 c := set_pi_mem_nhds Set.finite_univ fun k _ => Metric.ball_mem_nhds _ (hr k)
  have hGU : G '' U ∈ 𝓝 (0 : Fin n → ℂ) := by
    rw [← hmap]
    exact Filter.image_mem_map hUc
  have hsub : G '' U ⊆ (S : Set (Fin n → ℂ)) := by
    rintro _ ⟨w, hw, rfl⟩
    have hwk : ∀ k, w k ∈ Metric.ball (c k) (r k) := fun k => hw k (Set.mem_univ k)
    refine ⟨∑ k, (Finsupp.single ((extChartAt 𝓘(ℂ, ℂ) (a k)).symm (w k)) 1 -
      Finsupp.single (a k) 1), ?_, ?_⟩
    · simp [map_sum, map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
    · have hAJ : abelJacobiDiv bb P₀ (∑ k, (Finsupp.single ((extChartAt 𝓘(ℂ, ℂ) (a k)).symm (w k)) 1
          - Finsupp.single (a k) 1)) =
          ∑ k, (abelJacobiVec bb P₀ ((extChartAt 𝓘(ℂ, ℂ) (a k)).symm (w k)) -
            abelJacobiVec bb P₀ (a k)) := by
        simp [map_sum, map_sub, abelJacobiDiv_single]
      rw [hAJ, show G w = ∑ k, loc k w from rfl, ← Finset.sum_sub_distrib]
      refine Λ.sum_mem fun k _ => ?_
      exact FibreSumProof.abelJacobiVec_local hF' hfg hgen hprim (a k)
        (PathConnectedSpace.somePath P₀ (a k)) (htar k) (hgood k) (hΦ k) (hwk k)
  have hopen : IsOpen (S : Set (Fin n → ℂ)) :=
    S.isOpen_of_mem_nhds (Filter.mem_of_superset hGU hsub)
  have hclosed : IsClosed (S : Set (Fin n → ℂ)) := S.isClosed_of_isOpen hopen
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, S.zero_mem⟩

/-- **(C₃) Surjectivity**, in the curve's own vocabulary: every functional on the first-kind
differentials is the Abel–Jacobi value of a degree-zero divisor, up to a period. -/
-- own: the basis-free spelling of the pin's coordinate row; it has no pin node
theorem exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice {F : Type*} [Field F]
    [Algebra ℂ F] [IsFunctionField ℂ F] (P₀ : Place ℂ F) (u : Module.Dual ℂ (FirstKind F)) :
    ∃ D : Divisor ℂ F, Divisor.degree D = 0 ∧ abelJacobi P₀ D - u ∈ periodLattice F := by
  classical
  set b : Module.Basis (Fin (Module.finrank ℂ (FirstKind F))) ℂ (FirstKind F) :=
    firstKindBasis (F := F) with hb
  set u' : Fin (Module.finrank ℂ (FirstKind F)) → ℂ := fun i => u (b i) with hu'
  obtain ⟨D, hD, hmem⟩ :=
    exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice F
      (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) (chartsRead F) b P₀ u'
  refine ⟨D, hD, ?_⟩
  have hinj : Function.Injective (coordinatesOfBasis b) := by
    intro x y hxy
    have h0 : x - y = 0 := by
      refine Module.Basis.ext b (f₁ := x - y) (f₂ := 0) fun i => ?_
      have hi : x (b i) = y (b i) := congrFun hxy i
      simpa using sub_eq_zero.mpr hi
    exact sub_eq_zero.mp h0
  have hcoord : coordinatesOfBasis b (abelJacobi P₀ D - u) =
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D - u' := by
    rw [map_sub]
    congr 1
    funext i
    exact (abelJacobiDiv_apply_basis b P₀ D i).symm
  have hmap : coordinatesOfBasis b (abelJacobi P₀ D - u) ∈
      Submodule.map (coordinatesOfBasis b) (periodLattice F) := by
    rw [map_coordinates_periodLattice b]
    exact hcoord.symm ▸ hmem
  obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp hmap
  exact (hinj hye).symm ▸ hy

end AlgebraicCurve

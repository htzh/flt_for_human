/-
The forward Abel chain, level one: the Abel–Jacobi vector of a differential family is locally a
sum of primitives modulo the path period lattice, and the fibre sum of a simple zero divisor of a
function is constant.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's. Pin sources
wired below.

The rows of this module:

* `exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` — on a ball in the chart at a place,
  the difference `A(Q) − A(P) − (Φ(Q) − Φ(P))` of the Abel–Jacobi vector against a vector of
  primitives of the basis forms lies in the period lattice. This is the local lift of the
  Abel–Jacobi map; it is what makes the map well defined modulo the lattice, and it is the
  starting point of the fibre-sum argument.
* `sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials` — for a function with only simple
  zeros, the sum of the values of `h` over the fibre of `f` vanishes, when `h • Df` is a regular
  differential. The proof is the trace of residues over an alg-closed field: every fibre place is a
  simple pole of `h • Df / g`, the residues add to zero by the residue theorem, and each residue is
  the value of `h` there, the residue field being the base field.

Reused, not re-proved: `Place.ord_neg_of_not_mem`, `Place.mem_of_ord_nonneg` (`Defs/PushPull.lean`);
`Place.isOpen_setOf_mem_toValuationSubring` (`Place/ChartAnalytic.lean`);
`Place.analyticAt_coordChange` (`Place/AnalyticCoord.lean`);
`Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` (`Place/ReadDifferential.lean`);
`PrimitiveAlongProof.differentialCoeff_mem`, `AlgebraicCurve.exists_isPrimitiveAlong_of_mem_regularDifferentials`
(`AbelJacobi/PrimitiveAlong.lean`); `CellPeriods.pathIntegral_{trans,symm}`,
`CellPeriods.isPrimitiveAlong_symm`, `CellPeriods.pathIntegral_eq_of_isPrimitiveAlong`,
`CellPeriods.sub_eq_sub_of_isPrimitiveAlong` (`AbelJacobi/PathPrimitive.lean`);
`dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`),
`essFiniteType_of_transcendental_of_finiteDimensional` (`IsCurveOver/EssFiniteType.lean`).

The chart-reading prelude, the straight-segment prelude, the ball of primitives and the local
Abel–Jacobi rows this module's rows are stated with are homed once, in the unwired prelude module
`AbelJacobi/ChartReading.lean`, and imported; they are not repeated here.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice.lean
spec-pin: Theorems/Thm_AlgebraicCurve_sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials.lean
spec-pin: Theorems/Thm_AlgebraicCurve_eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ChartReading
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PathIntegralCalculus
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PathPrimitive
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
public import FLTForHuman.AlgebraicCurve.Defs.LocalResidue
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluationAlgebra
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
public import FLTForHuman.AlgebraicCurve.Differential.Coefficient
public import FLTForHuman.AlgebraicCurve.Genus.RatFunc
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.LocalResidue.Instance
public import FLTForHuman.AlgebraicCurve.Place.AnalyticCoord
public import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
public import FLTForHuman.AlgebraicCurve.Place.ReadDifferential
public import FLTForHuman.AlgebraicCurve.ResidueTheorem.KFamily
public import FLTForHuman.Analysis.Complex.CircleIntegralOrderNat
public import FLTForHuman.Analysis.Complex.CircleIntegralResidue
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.LocallyPathConnected
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisorUniformizer

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter Set KaehlerDifferential IntermediateField
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

open FibreSumProof in
/-- **The local lift of the Abel–Jacobi map, in the pin's form.**  For a family of regular
differentials and any two places, there is a ball in the chart at the second place on which the
Abel–Jacobi vector minus a vector of primitives is a period. -/
theorem exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F)
    (P₀ P : Place ℂ F) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target ∧
      ∃ Φ : Fin n → ℂ → ℂ,
        (∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          HasDerivAt (Φ i) (P.readDifferential (b i) z) z) ∧
        ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          abelJacobiVec b P₀ ((extChartAt 𝓘(ℂ, ℂ) P).symm z) - abelJacobiVec b P₀ P -
              (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) ∈ pathPeriodLattice b := by
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have hEff : Algebra.EssFiniteType ℂ F :=
      essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  have hprim : ∀ i, PrimOK (b i) := fun i {P Q} γ =>
    exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF (b i) (hb i) γ
  have hpath : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  have hconn : PathConnectedSpace (Place ℂ F) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨r, hr, htar, hgood, hΦex⟩ := exists_ball hF' hgen b hb P
  choose Φ hΦ using hΦex
  refine ⟨r, hr, htar, Φ, hΦ, fun z hz => ?_⟩
  exact abelJacobiVec_local hF' hfg hgen hprim P (PathConnectedSpace.somePath P₀ P) htar hgood hΦ hz

namespace SumFibreTraceProof

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A unit of the valuation subring has order zero. -/
private theorem ord_eq_zero_of_isUnit (v : Place K F) {a : v.toValuationSubring}
    (ha : IsUnit a) : v.ord (a : F) = 0 := by
  have h := v.ord_coe_unit ha.unit
  rwa [IsUnit.unit_spec] at h

/-- At a simple zero of `g` the coefficient `g⁻¹ * e` of `h • D g = e • dCoord`, multiplied
by the uniformizer, has residue the residue of `h`: the chart reading of `h` near the
point. -/
private theorem local_simple_zero [∀ w : Place K F, w.DCoordGenerates]
    [Nontrivial (Ω[F⁄K])]
    (hreg : ∀ (w : Place K F) (u : F), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (D K F u) = 0 ∨ 0 ≤ w.ord (w.differentialCoeff (D K F u)))
    (v : Place K F) {g h e : F} (hg1 : v.ord g = 1) (he : e ∈ v.toValuationSubring)
    (hωe : h • D K F g = e • v.dCoord) :
    ∃ (hh : h ∈ v.toValuationSubring)
      (hm : v.uniformizer * (g⁻¹ * e) ∈ v.toValuationSubring),
      IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * (g⁻¹ * e), hm⟩
        = IsLocalRing.residue v.toValuationSubring ⟨h, hh⟩ := by
  have hπ0 : v.uniformizer ≠ 0 := v.uniformizer_ne_zero
  have hπ1 : v.ord v.uniformizer = 1 := v.ord_uniformizer
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [v.ord_zero] at hg1
    exact zero_ne_one hg1

  set w : F := g * v.uniformizer⁻¹ with hwdef
  have hw0 : w ≠ 0 := mul_ne_zero hg0 (inv_ne_zero hπ0)
  have hw : v.ord w = 0 := by
    rw [hwdef, v.ord_mul hg0 (inv_ne_zero hπ0), v.ord_inv, hg1, hπ1]; norm_num
  have hgw : g = w * v.uniformizer := by rw [hwdef, inv_mul_cancel_right₀ hπ0]
  have wmem : w ∈ v.toValuationSubring := v.mem_toValuationSubring_of_ord_nonneg_alt hw0 hw.ge
  have wunit : IsUnit (⟨w, wmem⟩ : v.toValuationSubring) := v.isUnit_mk_of_ord_eq_zero hw0 hw

  set c : F := v.differentialCoeff (D K F w) with hcdef
  have hregc : c = 0 ∨ 0 ≤ v.ord c := hreg v w hw0 hw
  have hDw : D K F w = c • v.dCoord := (v.differentialCoeff_smul_dCoord _).symm
  have hDg : D K F g = (w + v.uniformizer * c) • v.dCoord := by
    rw [hgw, Derivation.leibniz, hDw, smul_smul, ← v.dCoord_eq, add_smul]
  have ha : v.differentialCoeff (D K F g) = w + v.uniformizer * c :=
    v.differentialCoeff_unique hDg
  have pcmem : v.uniformizer * c ∈ v.toValuationSubring := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, mul_zero]; exact zero_mem _
    · have hc := hregc.resolve_left hc0
      refine v.mem_toValuationSubring_of_ord_nonneg_alt (mul_ne_zero hπ0 hc0) ?_
      rw [v.ord_mul hπ0 hc0, hπ1]; omega
  have pcres : IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * c, pcmem⟩ = 0 := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · have h0 : (⟨v.uniformizer * c, pcmem⟩ : v.toValuationSubring) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        show v.uniformizer * c = 0
        rw [hc0, mul_zero]
      rw [h0, map_zero]
    · have hc := hregc.resolve_left hc0
      refine Place.residue_eq_zero_of_ord_pos v pcmem ?_
      rw [v.ord_mul hπ0 hc0, hπ1]; omega
  have amem : w + v.uniformizer * c ∈ v.toValuationSubring := add_mem wmem pcmem
  have hares : IsLocalRing.residue v.toValuationSubring ⟨w + v.uniformizer * c, amem⟩
      = IsLocalRing.residue v.toValuationSubring ⟨w, wmem⟩ := by
    have hsplit : (⟨w + v.uniformizer * c, amem⟩ : v.toValuationSubring)
        = ⟨w, wmem⟩ + ⟨v.uniformizer * c, pcmem⟩ := by
      apply Subtype.ext
      rw [AddMemClass.coe_add]
    rw [hsplit, map_add, pcres, add_zero]
  have aunit : IsUnit (⟨w + v.uniformizer * c, amem⟩ : v.toValuationSubring) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hares, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact wunit
  have ha0 : w + v.uniformizer * c ≠ 0 := by
    intro h0
    apply aunit.ne_zero
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    exact h0
  have horda : v.ord (w + v.uniformizer * c) = 0 := by

    have h' := ord_eq_zero_of_isUnit v aunit
    exact h'

  have hcoef1 : v.differentialCoeff (h • D K F g) = e := v.differentialCoeff_unique hωe
  have hcoef2 : v.differentialCoeff (h • D K F g) = h * (w + v.uniformizer * c) := by
    rw [v.differentialCoeff_smul, ha]
  have heq : h * (w + v.uniformizer * c) = e := hcoef2.symm.trans hcoef1

  have hh : h ∈ v.toValuationSubring := by
    rcases eq_or_ne h 0 with hh0 | hh0
    · rw [hh0]; exact zero_mem _
    · have he0 : e ≠ 0 := by rw [← heq]; exact mul_ne_zero hh0 ha0
      have horde : 0 ≤ v.ord e := (Place.mem_iff_ord_nonneg v he0).mp he
      refine (Place.mem_iff_ord_nonneg v hh0).mpr ?_
      have hord := congrArg v.ord heq
      rw [v.ord_mul hh0 ha0, horda, add_zero] at hord
      rw [hord]; exact horde

  have hwinv_mem : w⁻¹ ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_ord_nonneg_alt (inv_ne_zero hw0) (by rw [v.ord_inv, hw, neg_zero])
  have hπge : v.uniformizer * (g⁻¹ * e) = w⁻¹ * e := by
    rw [hgw, mul_inv, mul_comm w⁻¹, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
  have hm : v.uniformizer * (g⁻¹ * e) ∈ v.toValuationSubring := by
    rw [hπge]; exact mul_mem hwinv_mem he
  refine ⟨hh, hm, ?_⟩

  have hXW : (⟨v.uniformizer * (g⁻¹ * e), hm⟩ : v.toValuationSubring) * ⟨w, wmem⟩
      = ⟨h, hh⟩ * ⟨w + v.uniformizer * c, amem⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    show v.uniformizer * (g⁻¹ * e) * w = h * (w + v.uniformizer * c)
    rw [heq, hπge, mul_comm w⁻¹ e, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
  have hres := congrArg (IsLocalRing.residue v.toValuationSubring) hXW
  rw [map_mul, map_mul, hares] at hres
  exact mul_right_cancel₀ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr wunit) hres

/-- The trace sum of the residue theorem over `K`, in the form the fibre computation
consumes: summing the `K`-traces of the canonical local residues of `a * coefficient`. -/
private theorem finsum_trace_res_eq_zero [IsAlgClosed K]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] [IsCurveOver K F] [HasCanonicalLocalResidueKStar K F]
    {η : Ω[F⁄K]} (hη : η ≠ 0) (a : F) :
    ∑ᶠ v : Place K F, Algebra.trace K v.ResidueField
        ((HasCanonicalLocalResidueKStar.dataKStar v).res (a * v.differentialCoeff η)) = 0 := by
  classical
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite (RatFunc K) F
  have : IsCurveOver K (RatFunc K) := AlgebraicCurve.isCurveOver_ratFunc K
  have : FiniteDimensional (IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)))
      (RatFunc K) := by
    refine Module.Finite.of_surjective
      (Algebra.linearMap (IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)))
        (RatFunc K)) fun y => ?_
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [RatFunc.adjoin_X]
    exact IntermediateField.mem_top
  have : Algebra.EssFiniteType K (RatFunc K) :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional
      (RatFunc.transcendental_X (K := K)) inferInstance
  have : ∀ u : Place K (RatFunc K), u.DCoordGenerates :=
    AlgebraicCurve.dCoordGenerates_of_isCurveOver
  have hRT : ResidueTheoremK K F := AlgebraicCurve.residueTheoremK_of_isAlgClosed
  have h := hRT HasCanonicalLocalResidueKStar.dataKStar hη a
  rw [weilOfKaehlerK_apply] at h
  refine Eq.trans (finsum_congr fun v => ?_) h
  rw [kaehlerResidueTermKFam_apply]
  rfl

/-- The fibre computation: the trace sum of `finsum_trace_res_eq_zero` is supported in the
simple-zero fibre `Z`, where each term is `v.evalAt h`. -/
private theorem main [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (f h : F) (hω : h • D K F f ∈ regularDifferentials K F) (t : K)
    (hsimple : ∀ v : Place K F,
      0 < v.ord (f - algebraMap K F t) → v.ord (f - algebraMap K F t) = 1)
    (Z : Finset (Place K F)) (hZ : ∀ v : Place K F, v ∈ Z ↔ 0 < v.ord (f - algebraMap K F t)) :
    ∑ v ∈ Z, v.evalAt h = 0 := by
  classical
  set g : F := f - algebraMap K F t with hgdef

  rcases eq_or_ne g 0 with hg0 | hg0
  · have hZe : Z = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have hpos := (hZ v).mp hv
      rw [hg0, v.ord_zero] at hpos
      exact lt_irrefl _ hpos
    rw [hZe, Finset.sum_empty]
  obtain ⟨x, hx, hfd⟩ := hfg
  have := hfd

  have : Algebra.EssFiniteType K F :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  have : ∀ w : Place K F, w.DCoordGenerates :=
    AlgebraicCurve.dCoordGenerates_of_isCurveOver
  have hreg := AlgebraicCurve.localUnitDerivativeRegular_of_isCurveOver (K := K) (F' := F)
  have hrat : ∀ v : Place K F, v.IsRational := fun v => Place.isRational_of_isCurveOver v

  have hDg : D K F g = D K F f := by
    rw [hgdef, map_sub, Derivation.map_algebraMap, sub_zero]
  have hωv : ∀ v : Place K F, ∃ e ∈ v.toValuationSubring, h • D K F g = e • v.dCoord := by
    intro v
    rw [hDg]
    exact (mem_regularDifferentials_iff.mp hω) v
  choose e he hωe using hωv
  have hcoef : ∀ v : Place K F, v.differentialCoeff (h • D K F f) = e v := fun v =>
    v.differentialCoeff_unique (by rw [← hDg]; exact hωe v)
  have hZ1 : ∀ v ∈ Z, v.ord g = 1 := fun v hv => hsimple v ((hZ v).mp hv)
  have hloc : ∀ v ∈ Z, ∃ (hh : h ∈ v.toValuationSubring)
      (hm : v.uniformizer * (g⁻¹ * e v) ∈ v.toValuationSubring),
      IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * (g⁻¹ * e v), hm⟩
        = IsLocalRing.residue v.toValuationSubring ⟨h, hh⟩ :=
    fun v hv => local_simple_zero hreg v (hZ1 v hv) (he v) (hωe v)
  by_cases hω0 : h • D K F f = 0
  ·
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hh, hm, hres⟩ := hloc v hv
    have he0 : e v = 0 := by rw [← hcoef v, hω0, v.differentialCoeff_zero]
    have hres0 : IsLocalRing.residue v.toValuationSubring ⟨h, hh⟩ = 0 := by
      rw [← hres]
      have h0 : (⟨v.uniformizer * (g⁻¹ * e v), hm⟩ : v.toValuationSubring) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        show v.uniformizer * (g⁻¹ * e v) = 0
        rw [he0, mul_zero, mul_zero]
      rw [h0, map_zero]
    rw [v.evalAt_of_mem hh, hres0, ← map_zero (algebraMap K v.ResidueField),
      v.residueInv_algebraMap]
  ·
    have : HasCanonicalDivisor (K := K) (F := F) :=
      AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver

    have : Algebra.IsSeparable K⟮x⟯ F := inferInstance
    set ex : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x hx with hex
    let : Algebra (RatFunc K) F := ((algebraMap K⟮x⟯ F).comp ex.toAlgHom.toRingHom).toAlgebra
    have hsq : RingHom.comp (algebraMap (RatFunc K) F) (ex.symm.toRingEquiv : K⟮x⟯ →+* RatFunc K)
        = RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap K⟮x⟯ F) := by
      refine RingHom.ext fun a => ?_
      show algebraMap K⟮x⟯ F (ex (ex.symm a)) = algebraMap K⟮x⟯ F a
      rw [ex.apply_symm_apply]
    have : IsScalarTower K (RatFunc K) F :=
      IsScalarTower.of_algebraMap_eq fun a => by
        show algebraMap K F a = algebraMap K⟮x⟯ F (ex (algebraMap K (RatFunc K) a))
        rw [ex.commutes, ← IsScalarTower.algebraMap_apply]
    have : Module.Finite (RatFunc K) F :=
      Module.Finite.of_equiv_equiv ex.symm.toRingEquiv (RingEquiv.refl F) hsq
    have : Algebra.IsSeparable (RatFunc K) F :=
      Algebra.IsSeparable.of_equiv_equiv ex.symm.toRingEquiv (RingEquiv.refl F) hsq

    let : HasCanonicalLocalResidueKStar K F :=
      ⟨fun v => Classical.choice ((AlgebraicCurve.hasCanonicalLocalResidueK K F).exists_data v)⟩
    set Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK :=
      HasCanonicalLocalResidueKStar.dataKStar with hRfam
    have hsum := finsum_trace_res_eq_zero (K := K) (F := F) hω0 g⁻¹

    set T : Place K F → K := fun v => Algebra.trace K v.ResidueField
      ((Rfam v).res (g⁻¹ * v.differentialCoeff (h • D K F f))) with hT
    change ∑ᶠ v, T v = 0 at hsum
    have hT_out : ∀ v : Place K F, v ∉ Z → T v = 0 := by
      intro v hv
      have hord : v.ord g ≤ 0 := by
        by_contra hcon
        push Not at hcon
        exact hv ((hZ v).mpr hcon)
      have hmem : g⁻¹ * e v ∈ v.toValuationSubring :=
        mul_mem (v.mem_toValuationSubring_of_ord_nonneg_alt (inv_ne_zero hg0)
          (by rw [v.ord_inv]; omega)) (he v)
      show Algebra.trace K v.ResidueField
        ((Rfam v).res (g⁻¹ * v.differentialCoeff (h • D K F f))) = 0
      rw [hcoef v, (Rfam v).res_of_mem _ hmem, map_zero]
    have hT_in : ∀ v ∈ Z, T v = v.evalAt h := by
      intro v hv
      obtain ⟨hh, hm, hres⟩ := hloc v hv
      show Algebra.trace K v.ResidueField
        ((Rfam v).res (g⁻¹ * v.differentialCoeff (h • D K F f))) = v.evalAt h
      rw [hcoef v, (Rfam v).res_simplePole _ hm, hres, ← v.algebraMap_evalAt (hrat v) hh,
        Algebra.trace_algebraMap,
        show Module.finrank K v.ResidueField = 1 from IsCurveOver.deg_eq_one_of_isAlgClosed v,
        one_smul]
    have hsupp : Function.support T ⊆ ↑Z := by
      intro v hv
      by_contra hcon
      exact hv (hT_out v hcon)
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun v hv => (hT_in v hv).symm

end SumFibreTraceProof

/-- The fibre sum of `evalAt` of a regular differential vanishes. -/
theorem sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials
    (K F : Type*) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (f h : F) (hω : h • KaehlerDifferential.D K F f ∈ regularDifferentials K F)
    (t : K)
    (hsimple : ∀ v : Place K F,
      0 < v.ord (f - algebraMap K F t) → v.ord (f - algebraMap K F t) = 1)
    (Z : Finset (Place K F)) (hZ : ∀ v : Place K F, v ∈ Z ↔ 0 < v.ord (f - algebraMap K F t)) :
    ∑ v ∈ Z, v.evalAt h = 0 :=
  SumFibreTraceProof.main hfg f h hω t hsimple Z hZ


/-! ## The fibre sum is locally constant -/

open FibreSumProof in
/-- **The Abel–Jacobi class of a fibre divisor is locally constant.**  For a function `f` and the
divisor `Z t` of its fibre over `t`, the Abel–Jacobi vector of `Z t` modulo the period lattice is
locally constant in `t`. -/
theorem eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Fin n → ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (f : F) (Z : ℂ → Divisor ℂ F)
    (hZ : ∀ (t : ℂ) (v : Place ℂ F), Z t v = max (v.ord (f - algebraMap ℂ F t)) 0)
    (t₀ : ℂ) :
    ∀ᶠ t in 𝓝 t₀,
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ (Z t) -
          abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ (Z t₀) ∈
        pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
  classical
  set bb : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hbbdef
  set Λ := pathPeriodLattice bb with hΛ

  by_cases hfc : ∃ a : ℂ, f = algebraMap ℂ F a
  · obtain ⟨a, rfl⟩ := hfc
    have hZ0 : ∀ t, Z t = 0 := fun t => by
      ext v
      rw [hZ t v, ← map_sub, Place.ord_algebraMap_base]
      simp
    exact Filter.Eventually.of_forall fun t => by simp [hZ0, Λ.zero_mem]
  push Not at hfc

  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have hEff : Algebra.EssFiniteType ℂ F :=
      essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  have hN : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  have hbb : ∀ i, bb i ∈ regularDifferentials ℂ F := fun i => (b i).2
  have hne : ∀ t : ℂ, f - algebraMap ℂ F t ≠ 0 := fun t h0 => hfc t (sub_eq_zero.1 h0)

  have hD : KaehlerDifferential.D ℂ F f ≠ 0 := D_ne_zero hF' hgen hfg P₀ hfc
  have hcoef : ∀ i, ∃ hi : F, hi • KaehlerDifferential.D ℂ F f = bb i := fun i =>
    (finrank_eq_one_iff_of_nonzero' _ hD).1 IsCurveOver.finrank_kaehler (bb i)
  choose h hh' using hcoef
  have hh : ∀ i, bb i = h i • KaehlerDifferential.D ℂ F f := fun i => (hh' i).symm
  have hhreg : ∀ i, h i • KaehlerDifferential.D ℂ F f ∈ regularDifferentials ℂ F := fun i => by
    rw [← hh i]; exact hbb i

  set Z₀ : Finset (Place ℂ F) := (Z t₀).support with hZ₀def
  have hsupp : ∀ (t : ℂ) (w : Place ℂ F),
      w ∈ (Z t).support ↔ 0 < w.ord (f - algebraMap ℂ F t) := by
    intro t w
    rw [Finsupp.mem_support_iff, hZ t w]
    omega
  have hZ₀ : ∀ v, v ∈ Z₀ ↔ 0 < v.ord (f - algebraMap ℂ F t₀) := hsupp t₀
  obtain ⟨O, hO, hOdisj⟩ := (Z₀ : Set (Place ℂ F)).toFinite.t2_separation

  have hloc : ∀ v : Place ℂ F, ∃ ρ : ℝ, ∃ Φ : Fin n → ℂ → ℂ, 0 < ρ ∧ (v ∈ Z₀ →
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ ⊆ (extChartAt 𝓘(ℂ, ℂ) v).target ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O v ∧
          f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring) ∧
      (∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        HasDerivAt (Φ i) (v.readDifferential (bb i) z) z) ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        abelJacobiVec bb P₀ ((extChartAt 𝓘(ℂ, ℂ) v).symm z) - abelJacobiVec bb P₀ v -
            (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) v v)) ∈ pathPeriodLattice bb) ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ, AnalyticAt ℂ (v.chartRead f) z) ∧
      v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v v) = t₀ ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ, z ≠ extChartAt 𝓘(ℂ, ℂ) v v →
        v.chartRead f z ≠ t₀ ∧ deriv (v.chartRead f) z ≠ 0 ∧
          ∀ i, v.readDifferential (bb i) z =
            v.chartRead (h i) z * deriv (v.chartRead f) z)) := by
    intro v
    by_cases hv : v ∈ Z₀
    · obtain ⟨ρ, Φ, hρ, hrest⟩ := local_data hF' hfg bb hbb P₀ h hh hfc t₀ v ((hZ₀ v).1 hv)
        (O v) (hO v).2 (hO v).1
      exact ⟨ρ, Φ, hρ, fun _ => hrest⟩
    · exact ⟨1, fun _ _ => 0, one_pos, fun h' => absurd h' hv⟩
  choose ρ Φ hρ hLD using hloc
  have htar : ∀ v ∈ Z₀, Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) ⊆
      (extChartAt 𝓘(ℂ, ℂ) v).target := fun v hv => (hLD v hv).1
  have hOf : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O v ∧
        f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := fun v hv => (hLD v hv).2.1
  have hΦd : ∀ v ∈ Z₀, ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      HasDerivAt (Φ v i) (v.readDifferential (bb i) z) z := fun v hv => (hLD v hv).2.2.1
  have hAJloc : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      abelJacobiVec bb P₀ ((extChartAt 𝓘(ℂ, ℂ) v).symm z) - abelJacobiVec bb P₀ v -
        (fun i => Φ v i z - Φ v i (extChartAt 𝓘(ℂ, ℂ) v v)) ∈ pathPeriodLattice bb :=
    fun v hv => (hLD v hv).2.2.2.1
  have hRan : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      AnalyticAt ℂ (v.chartRead f) z := fun v hv => (hLD v hv).2.2.2.2.1
  have hRc : ∀ v ∈ Z₀, v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v v) = t₀ :=
    fun v hv => (hLD v hv).2.2.2.2.2.1
  have hpunct : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      z ≠ extChartAt 𝓘(ℂ, ℂ) v v →
        v.chartRead f z ≠ t₀ ∧ deriv (v.chartRead f) z ≠ 0 ∧
          ∀ i, v.readDifferential (bb i) z = v.chartRead (h i) z * deriv (v.chartRead f) z :=
    fun v hv => (hLD v hv).2.2.2.2.2.2

  have hΦan : ∀ v ∈ Z₀, ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      AnalyticAt ℂ (Φ v i) z := by
    intro v hv i z hz
    have hd : DifferentiableOn ℂ (Φ v i) (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v)) :=
      fun y hy => (hΦd v hv i y hy).differentiableAt.differentiableWithinAt
    exact hd.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hΨan : ∀ v ∈ Z₀, ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      AnalyticAt ℂ (v.readDifferential (bb i)) z := by
    intro v hv i z hz
    have h1 : AnalyticAt ℂ (deriv (Φ v i)) z := (hΦan v hv i z hz).deriv
    refine h1.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact (hΦd v hv i y hy).deriv

  set r : Place ℂ F → ℝ := fun v => ρ v / 2 with hrdef
  have hr : ∀ v, 0 < r v := fun v => by simp only [hrdef]; linarith [hρ v]
  have hrρ : ∀ v, r v < ρ v := fun v => by simp only [hrdef]; linarith [hρ v]
  have hcb : ∀ v, Metric.closedBall (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ⊆
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) := fun v =>
    Metric.closedBall_subset_ball (hrρ v)
  have hbb' : ∀ v, Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ⊆
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) := fun v =>
    Metric.ball_subset_ball (hrρ v).le
  have hsph : ∀ v, Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ⊆
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) := fun v =>
    Metric.sphere_subset_closedBall.trans (hcb v)
  have hsph_ne : ∀ v, ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
      z ≠ extChartAt 𝓘(ℂ, ℂ) v v := fun v z hz => Metric.ne_of_mem_sphere hz (hr v).ne'
  set Dv : Place ℂ F → Set (Place ℂ F) := fun v =>
    (extChartAt 𝓘(ℂ, ℂ) v).source ∩
      extChartAt 𝓘(ℂ, ℂ) v ⁻¹' Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) with hDvdef
  have hDo : ∀ v ∈ Z₀, IsOpen (Dv v) := fun v _ =>
    isOpen_extChartAt_preimage' (I := 𝓘(ℂ, ℂ)) v Metric.isOpen_ball
  have hDv : ∀ v ∈ Z₀, v ∈ Dv v := fun v _ =>
    ⟨mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v, Metric.mem_ball_self (hr v)⟩
  obtain ⟨ε₁, hε₁, hzeros⟩ := exists_eps_zeros_subset hF' t₀ (hne t₀) Z₀ hZ₀ Dv hDo hDv
  have hcirc : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ Z₀, ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
      v.chartRead f z ≠ t := by
    refine (Filter.eventually_all_finset Z₀).2 fun v hv => ?_
    refine eventually_forall_sphere_ne (fun z hz => (hRan v hv z (hsph v hz)).continuousAt
      |>.continuousWithinAt) fun z hz => (hpunct v hv z (hsph v hz) (hsph_ne v z hz)).1
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (Metric.ball_mem_nhds t₀ hε₁) hcirc)
  have hε₁' : ∀ t ∈ Metric.ball t₀ ε, dist t t₀ < ε₁ := fun t ht => Metric.mem_ball.1 (hεball ht).1
  have hcirc' : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀,
      ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v), v.chartRead f z ≠ t :=
    fun t ht => (hεball ht).2

  have hH1 : ∀ (v : Place ℂ F) (t : ℂ), ∃ Zf : Finset ℂ, v ∈ Z₀ → t ∈ Metric.ball t₀ ε →
      (∀ a, a ∈ Zf ↔ a ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ∧ v.chartRead f a = t) ∧
      (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          (fun _ => (1 : ℂ)) z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * 1 ∧
      ∀ i, (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * Φ v i a := by
    intro v t
    by_cases hv : v ∈ Z₀
    · by_cases ht : t ∈ Metric.ball t₀ ε
      · have hRcl : ∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
            AnalyticAt ℂ (v.chartRead f) z := fun z hz => hRan v hv z (hcb v hz)
        obtain ⟨Zf, hZf, hint⟩ :=
          Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt (G := fun _ => (1 : ℂ))
            (hr v) hRcl (fun z _ => analyticAt_const) (hcirc' t ht v hv)
        refine ⟨Zf, fun _ _ => ⟨hZf, hint, fun i => ?_⟩⟩
        obtain ⟨Zf', hZf', hint'⟩ :=
          Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt (G := Φ v i)
            (hr v) hRcl (fun z hz => hΦan v hv i z (hcb v hz)) (hcirc' t ht v hv)
        have hZZ : Zf' = Zf := Finset.ext fun a => (hZf' a).trans (hZf a).symm
        rw [hint', hZZ]
      · exact ⟨∅, fun _ h' => absurd h' ht⟩
    · exact ⟨∅, fun h' => absurd h' hv⟩
  choose Zf hZfP using hH1
  have hZf : ∀ v ∈ Z₀, ∀ t ∈ Metric.ball t₀ ε, ∀ a,
      a ∈ Zf v t ↔ a ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ∧ v.chartRead f a = t :=
    fun v hv t ht => (hZfP v t hv ht).1
  have hI0 : ∀ v ∈ Z₀, ∀ t ∈ Metric.ball t₀ ε,
      (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          (fun _ => (1 : ℂ)) z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf v t, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * 1 :=
    fun v hv t ht => (hZfP v t hv ht).2.1
  have hIΦ : ∀ v ∈ Z₀, ∀ t ∈ Metric.ball t₀ ε, ∀ i,
      (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf v t, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * Φ v i a :=
    fun v hv t ht => (hZfP v t hv ht).2.2

  set A : Place ℂ F → (Fin n → ℂ) := fun v => abelJacobiVec bb P₀ v with hAdef
  set Φc : Place ℂ F → (Fin n → ℂ) := fun v i => Φ v i (extChartAt 𝓘(ℂ, ℂ) v v) with hΦcdef
  set m : Place ℂ F → ℂ → ℂ → ℕ := fun v t a =>
    analyticOrderNatAt (fun z => v.chartRead f z - t) a with hmdef
  set sy : Place ℂ F → ℂ → Place ℂ F := fun v a => (extChartAt 𝓘(ℂ, ℂ) v).symm a with hsydef

  have hfibA : ∀ t ∈ Metric.ball t₀ ε, ∀ w : Place ℂ F, 0 < w.ord (f - algebraMap ℂ F t) →
      ∃ v ∈ Z₀, w ∈ (extChartAt 𝓘(ℂ, ℂ) v).source ∧
        extChartAt 𝓘(ℂ, ℂ) v w ∈ Zf v t ∧
        (w.ord (f - algebraMap ℂ F t) : ℤ) = m v t (extChartAt 𝓘(ℂ, ℂ) v w) := by
    intro t ht w hw
    obtain ⟨v, hv, hwD⟩ := hzeros t (hε₁' t ht) w hw
    obtain ⟨hwsrc, hwball⟩ := hwD
    have hwball' : extChartAt 𝓘(ℂ, ℂ) v w ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) := hwball
    have hfw : f ∈ w.toValuationSubring := by
      have := (hOf v hv _ (hbb' v hwball')).2
      rwa [(extChartAt 𝓘(ℂ, ℂ) v).left_inv hwsrc] at this
    obtain ⟨-, hord⟩ := ord_eq_analyticOrderNatAt hF' v w hwsrc hfw t (hne t)
    have hmpos : 0 < m v t (extChartAt 𝓘(ℂ, ℂ) v w) := by
      have := hw
      rw [hord] at this
      exact_mod_cast this
    have hRa : v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v w) = t := by
      have := apply_eq_zero_of_analyticOrderNatAt_ne_zero hmpos.ne'
      exact sub_eq_zero.1 this
    exact ⟨v, hv, hwsrc, (hZf v hv t ht _).2 ⟨hwball', hRa⟩, hord⟩
  have hfibB : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ a ∈ Zf v t,
      sy v a ∈ (extChartAt 𝓘(ℂ, ℂ) v).source ∧ extChartAt 𝓘(ℂ, ℂ) v (sy v a) = a ∧
      a ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ∧ v.chartRead f a = t ∧
      0 < (sy v a).ord (f - algebraMap ℂ F t) ∧
      ((sy v a).ord (f - algebraMap ℂ F t) : ℤ) = m v t a := by
    intro t ht v hv a ha
    obtain ⟨haball, hRa⟩ := (hZf v hv t ht a).1 ha
    have hatar : a ∈ (extChartAt 𝓘(ℂ, ℂ) v).target := htar v hv (hbb' v haball)
    have hsrc : sy v a ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := (extChartAt 𝓘(ℂ, ℂ) v).map_target hatar
    have hφa : extChartAt 𝓘(ℂ, ℂ) v (sy v a) = a := (extChartAt 𝓘(ℂ, ℂ) v).right_inv hatar
    have hfw : f ∈ (sy v a).toValuationSubring := (hOf v hv a (hbb' v haball)).2
    obtain ⟨htop, hord⟩ := ord_eq_analyticOrderNatAt hF' v (sy v a) hsrc hfw t (hne t)
    rw [hφa] at htop hord
    have hmne : m v t a ≠ 0 := by
      have han : AnalyticAt ℂ (fun z => v.chartRead f z - t) a :=
        (hRan v hv a (hbb' v haball)).sub analyticAt_const
      have hne0 : analyticOrderAt (fun z => v.chartRead f z - t) a ≠ 0 := by
        rw [ne_eq, han.analyticOrderAt_eq_zero]
        simp [hRa]
      simp only [hmdef, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
      exact ⟨hne0, htop⟩
    refine ⟨hsrc, hφa, haball, hRa, ?_, hord⟩
    rw [hord]
    exact_mod_cast Nat.pos_of_ne_zero hmne

  have hsurj : ∀ t ∈ Metric.ball t₀ ε, ∀ w ∈ (Z t).support,
      ∃ v ∈ Z₀, ∃ a ∈ Zf v t, sy v a = w := by
    intro t ht w hw
    obtain ⟨v, hv, hwsrc, ha, -⟩ := hfibA t ht w ((hsupp t w).1 hw)
    exact ⟨v, hv, _, ha, (extChartAt 𝓘(ℂ, ℂ) v).left_inv hwsrc⟩
  have hmem : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ a ∈ Zf v t, sy v a ∈ (Z t).support := by
    intro t ht v hv a ha
    exact (hsupp t _).2 (hfibB t ht v hv a ha).2.2.2.2.1
  have hinj : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ v' ∈ Z₀, ∀ a ∈ Zf v t, ∀ a' ∈ Zf v' t,
      sy v a = sy v' a' → v = v' ∧ a = a' := by
    intro t ht v hv v' hv' a ha a' ha' heq
    obtain ⟨-, hφa, haball, -⟩ := hfibB t ht v hv a ha
    obtain ⟨-, hφa', haball', -⟩ := hfibB t ht v' hv' a' ha'
    have hO1 : sy v a ∈ O v := (hOf v hv a (hbb' v haball)).1
    have hO2 : sy v' a' ∈ O v' := (hOf v' hv' a' (hbb' v' haball')).1
    have hvv : v = v' := by
      by_contra hne'
      have hdisj := hOdisj (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hv') hne'
      rw [← heq] at hO2
      exact Set.disjoint_left.1 hdisj hO1 hO2
    subst hvv
    exact ⟨rfl, by rw [← hφa, ← hφa', heq]⟩
  have hmult : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ a ∈ Zf v t,
      (Z t) (sy v a) = (m v t a : ℤ) := by
    intro t ht v hv a ha
    obtain ⟨-, -, -, -, hpos, hord⟩ := hfibB t ht v hv a ha
    rw [hZ, hord, max_eq_left]
    exact_mod_cast Nat.zero_le _

  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set k : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹ with hkdef
  set L : ℂ → (Fin n → ℂ) := fun t => ∑ v ∈ Z₀,
      ((k * ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          (fun _ => (1 : ℂ)) z * deriv (v.chartRead f) z / (v.chartRead f z - t)) • (A v - Φc v) +
        k • fun i => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - t)) with hLdef
  set L' : ℂ → (Fin n → ℂ) := fun t => ∑ v ∈ Z₀,
      ((k * ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          deriv (fun _ => (1 : ℂ)) z / (v.chartRead f z - t)) • (A v - Φc v) +
        k • fun i => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          deriv (Φ v i) z / (v.chartRead f z - t)) with hL'def

  have hAJL : ∀ t ∈ Metric.ball t₀ ε, abelJacobiDiv bb P₀ (Z t) - L t ∈ Λ := by
    intro t ht
    have hAJ : abelJacobiDiv bb P₀ (Z t) =
        ∑ v ∈ Z₀, ∑ a ∈ Zf v t, (m v t a : ℂ) • A (sy v a) := by
      rw [abelJacobiDiv_apply, Finsupp.sum,
        sum_eq_sum_sum (Z t).support Z₀ (fun v => Zf v t) sy (hsurj t ht) (hmem t ht) (hinj t ht)]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun a ha => ?_
      rw [hmult t ht v hv a ha, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    have hL : L t = ∑ v ∈ Z₀, ((∑ a ∈ Zf v t, (m v t a : ℂ)) • (A v - Φc v) +
        fun i => ∑ a ∈ Zf v t, (m v t a : ℂ) * Φ v i a) := by
      simp only [hLdef]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hI0 v hv t ht]
      congr 1
      · congr 1
        rw [← mul_assoc, hkdef, inv_mul_cancel₀ h2pi, one_mul]
        simp only [mul_one]
        rfl
      · funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hIΦ v hv t ht i, ← mul_assoc, hkdef, inv_mul_cancel₀ h2pi, one_mul]
    rw [hAJ, hL, ← Finset.sum_sub_distrib]
    refine Λ.sum_mem fun v hv => ?_
    have hterm : ∑ a ∈ Zf v t, (m v t a : ℂ) • A (sy v a) -
        ((∑ a ∈ Zf v t, (m v t a : ℂ)) • (A v - Φc v) +
          fun i => ∑ a ∈ Zf v t, (m v t a : ℂ) * Φ v i a) =
        ∑ a ∈ Zf v t, (m v t a : ℂ) • (A (sy v a) - A v - ((fun i => Φ v i a) - Φc v)) := by
      have hfun : (fun i => ∑ a ∈ Zf v t, (m v t a : ℂ) * Φ v i a) =
          ∑ a ∈ Zf v t, (m v t a : ℂ) • (fun i => Φ v i a) := by
        funext i
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hfun, Finset.sum_smul]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hterm]
    refine Λ.sum_mem fun a ha => ?_
    obtain ⟨-, -, haball, -⟩ := hfibB t ht v hv a ha
    rw [Nat.cast_smul_eq_nsmul ℂ, ← natCast_zsmul]
    exact Λ.smul_mem _ (hAJloc v hv a (hbb' v haball))

  have hLder : ∀ t ∈ Metric.ball t₀ ε, HasDerivAt L (L' t) t := by
    intro t ht
    simp only [hLdef, hL'def]
    refine HasDerivAt.fun_sum fun v hv => ?_
    have hsphR : ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
        AnalyticAt ℂ (v.chartRead f) z := fun z hz => hRan v hv z (hsph v hz)
    have hB0 := Complex.hasDerivAt_circleIntegral_mul_deriv_div_sub (G := fun _ => (1 : ℂ))
      (hr v) hsphR (fun z _ => analyticAt_const) (hcirc' t ht v hv)
    have hBi : ∀ i, HasDerivAt (fun s => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - s))
        (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v), deriv (Φ v i) z / (v.chartRead f z - t)) t :=
      fun i => Complex.hasDerivAt_circleIntegral_mul_deriv_div_sub (hr v) hsphR
        (fun z hz => hΦan v hv i z (hsph v hz)) (hcirc' t ht v hv)
    exact ((hB0.const_mul k).smul_const _).add
      (HasDerivAt.const_smul k (hasDerivAt_pi.2 fun i => hBi i))

  have hLder0 : ∀ t ∈ Metric.ball t₀ ε, t ≠ t₀ → L' t = 0 := by
    intro t ht htne
    have hJ0 : ∀ v : Place ℂ F, (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
        deriv (fun _ : ℂ => (1 : ℂ)) z / (v.chartRead f z - t)) = 0 := fun v => by
      simp [circleIntegral]

    have hsimpleZ : ∀ v ∈ Z₀, ∀ a ∈ Zf v t, a ≠ extChartAt 𝓘(ℂ, ℂ) v v ∧
        deriv (v.chartRead f) a ≠ 0 ∧
        ∀ i, v.readDifferential (bb i) a = v.chartRead (h i) a * deriv (v.chartRead f) a := by
      intro v hv a ha
      obtain ⟨-, -, haball, hRa, -⟩ := hfibB t ht v hv a ha
      have hac : a ≠ extChartAt 𝓘(ℂ, ℂ) v v := fun h0 => htne (by rw [← hRa, h0, hRc v hv])
      exact ⟨hac, (hpunct v hv a (hbb' v haball) hac).2⟩
    have hJ : ∀ v ∈ Z₀, ∀ i, (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
        deriv (Φ v i) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I * ∑ a ∈ Zf v t, (sy v a).evalAt (h i) := by
      intro v hv i
      have h1 : (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          deriv (Φ v i) z / (v.chartRead f z - t)) =
          ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
            v.readDifferential (bb i) z / (v.chartRead f z - t) := by
        refine circleIntegral.integral_congr (hr v).le fun z hz => ?_
        simp only [(hΦd v hv i z (hsph v hz)).deriv]
      rw [h1, circleIntegral_div_sub_eq_sum (hr v) (fun z hz => hRan v hv z (hcb v hz))
        (fun z hz => hΨan v hv i z (hcb v hz)) (hcirc' t ht v hv) (Zf v t) (hZf v hv t ht)
        (fun a ha => (hsimpleZ v hv a ha).2.1)]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨-, hda, hread⟩ := hsimpleZ v hv a ha
      rw [hread i, mul_div_cancel_right₀ _ hda, Place.chartRead_apply]

    have hsimple : ∀ w : Place ℂ F, 0 < w.ord (f - algebraMap ℂ F t) →
        w.ord (f - algebraMap ℂ F t) = 1 := by
      intro w hw
      obtain ⟨v, hv, hwsrc, ha, hord⟩ := hfibA t ht w hw
      obtain ⟨-, hda, -⟩ := hsimpleZ v hv _ ha
      obtain ⟨-, -, haball, hRa, -⟩ := hfibB t ht v hv _ ha
      have h1 : analyticOrderAt (fun z => v.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) v w) = 1 := by
        have := (hRan v hv _ (hbb' v haball)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hda
        rwa [hRa] at this
      have hm1 : m v t (extChartAt 𝓘(ℂ, ℂ) v w) = 1 := by
        simp only [hmdef, analyticOrderNatAt, h1, ENat.toNat_one]
      rw [hord, hm1, Nat.cast_one]
    have htrace : ∀ i, ∑ w ∈ (Z t).support, w.evalAt (h i) = 0 := fun i =>
      AlgebraicCurve.sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials ℂ F hfg f (h i)
        (hhreg i) t hsimple (Z t).support (hsupp t)

    have hv_eq : ∀ v ∈ Z₀,
        ((k * ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
            deriv (fun _ => (1 : ℂ)) z / (v.chartRead f z - t)) • (A v - Φc v) +
          k • fun i => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
            deriv (Φ v i) z / (v.chartRead f z - t)) =
        fun i => ∑ a ∈ Zf v t, (sy v a).evalAt (h i) := by
      intro v hv
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ0 v, hJ v hv i, mul_zero, zero_mul,
        zero_add]
      rw [← mul_assoc, hkdef, inv_mul_cancel₀ h2pi, one_mul]
    simp only [hL'def]
    rw [Finset.sum_congr rfl hv_eq]
    funext i
    rw [Finset.sum_apply, Pi.zero_apply,
      ← sum_eq_sum_sum (Z t).support Z₀ (fun v => Zf v t) sy (hsurj t ht) (hmem t ht) (hinj t ht)
        (fun w => w.evalAt (h i))]
    exact htrace i

  have hLconst : ∀ t ∈ Metric.ball t₀ ε, L t = L t₀ :=
    eq_of_hasDerivAt_zero_off_center hLder hLder0
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  have h1 := hAJL t ht
  have h0 := hAJL t₀ (Metric.mem_ball_self hε)
  have hEq : abelJacobiDiv bb P₀ (Z t) - abelJacobiDiv bb P₀ (Z t₀) =
      (abelJacobiDiv bb P₀ (Z t) - L t) - (abelJacobiDiv bb P₀ (Z t₀) - L t₀) := by
    rw [hLconst t ht]; abel
  rw [hEq]
  exact Λ.sub_mem h1 h0

end AlgebraicCurve

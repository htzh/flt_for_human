/-
The correspondence acts on the Abel–Jacobi map through its matrix: the period lattice is stable under
the matrix of the correspondence on the basis of regular differentials, and the Abel–Jacobi vector of
the corresponding divisor differs from the matrix multiple of the Abel–Jacobi vector of the divisor
by a period.

The statement is transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); the proof body follows the pin's `S_` file.  The
pin's private engine — the locally constant difference of two primitives with the same derivative,
the finiteness of the places where a function is not integral, the reading of a sum of differentials,
and the primitivity of a finite sum of primitive forms — stays private here, as the pin keeps it
below its headline.  The period rows of the two balls (`CorrespondenceBall`, `CorrespondenceBallDiv`),
the chart-reading block (`AbelJacobi/ChartReading.lean`, namespace `AlgebraicCurve.FibreSumProof`)
and the local-constancy row (`AbelJacobi/ForwardAbel.lean`) are imported, not copied.

spec-pin: Theorems/Thm_AlgebraicCurve_abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice.lean   -- comparable copy
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ChartReading
public import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondenceBall
public import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondenceBallDiv
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ForwardAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
public import FLTForHuman.AlgebraicCurve.Differential.CorrespondenceRegular
public import FLTForHuman.AlgebraicCurve.Differential.FreeAlgebraLift
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

open scoped ContDiff Manifold Topology

namespace AlgebraicCurve

namespace CorrespondenceVecProof

section Analysis

/-- Two functions with the same derivative on a ball differ there by a constant. -/
private theorem sub_eq_sub_of_hasDerivAt_eq {f g : ℂ → ℂ} {f' : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ z ∈ Metric.ball c r, HasDerivAt f (f' z) z)
    (hg : ∀ z ∈ Metric.ball c r, HasDerivAt g (f' z) z)
    {z w : ℂ} (hz : z ∈ Metric.ball c r) (hw : w ∈ Metric.ball c r) :
    f z - g z = f w - g w := by
  have hdiff : DifferentiableOn ℂ (fun x => f x - g x) (Metric.ball c r) := fun x hx =>
    ((hf x hx).sub (hg x hx)).differentiableAt.differentiableWithinAt
  have hder : Set.EqOn (deriv fun x => f x - g x) 0 (Metric.ball c r) := fun x hx => by
    have := ((hf x hx).sub (hg x hx)).deriv
    simp at this
    exact this
  exact IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball c r).isPreconnected
    hdiff hder hz hw

end Analysis

section Algebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A non-unit non-zero element of the valuation ring has positive order. -/
private theorem ord_pos_of_not_isUnit (v : Place K F) {a : v.toValuationSubring} (ha : a ≠ 0)
    (hu : ¬IsUnit a) : 0 < v.ord (a : F) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hn : n ≠ 0 := by
    rintro rfl
    exact hu (by rw [pow_zero, mul_one]; exact u.isUnit)
  have hcoe : (((u : v.toValuationSubring) * π ^ n : v.toValuationSubring) : F) =
      ((u : v.toValuationSubring) : F) * (π : F) ^ (n : ℤ) := by
    rw [zpow_natCast, Subring.coe_mul, SubmonoidClass.coe_pow]
  rw [hcoe, v.ord_unit_smul_zpow u hπ]
  exact_mod_cast Nat.pos_of_ne_zero hn

/-- Only finitely many places give a non-zero function a negative order, so only finitely many
places fail to contain it in their valuation ring. -/
private theorem finite_setOf_not_mem [HasPrincipalDivisors K F] (f : F) :
    {w : Place K F | f ∉ w.toValuationSubring}.Finite := by
  by_cases hf0 : f = 0
  · subst hf0
    convert Set.finite_empty
    ext w
    simp
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  refine (D.support.finite_toSet).subset fun w hw => ?_
  have h := Place.ord_neg_of_not_mem w hw
  rw [← hD w] at h
  simpa [Finsupp.mem_support_iff] using h.ne

/-- The value of a finite sum of constants times integral functions. -/
private theorem evalAt_sum_algebraMap_mul (w : Place K F) (hw : w.IsRational) {ι : Type*}
    (s : Finset ι) (c : ι → K) (h : ι → F) (hh : ∀ i ∈ s, h i ∈ w.toValuationSubring) :
    w.evalAt (∑ i ∈ s, algebraMap K F (c i) * h i) = ∑ i ∈ s, c i * w.evalAt (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Place.evalAt_zero]
  | insert a s ha ih =>
      have hs : ∀ i ∈ s, h i ∈ w.toValuationSubring := fun i hi => hh i (Finset.mem_insert_of_mem hi)
      have hsum : (∑ i ∈ s, algebraMap K F (c i) * h i) ∈ w.toValuationSubring :=
        Subring.sum_mem _ fun i hi => mul_mem (w.algebraMap_mem' _) (hs i hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Place.evalAt_add w hw (mul_mem (w.algebraMap_mem' _) (hh a (Finset.mem_insert_self a s)))
          hsum,
        Place.evalAt_mul w hw (w.algebraMap_mem' _) (hh a (Finset.mem_insert_self a s)),
        Place.evalAt_algebraMap, ih hs]

/-- The reading of a finite sum of differentials at a place is the sum of the readings. -/
private theorem differentialCoeff_sum_smul (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    {ι : Type*} (s : Finset ι) (c : ι → K) (η : ι → Ω[F⁄K]) :
    v.differentialCoeff (∑ i ∈ s, c i • η i) =
      ∑ i ∈ s, algebraMap K F (c i) * v.differentialCoeff (η i) := by
  apply v.differentialCoeff_unique
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, v.differentialCoeff_smul_dCoord, algebraMap_smul]

end Algebra

section Charts

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]

/-- Near the centre of the chart, a finite family of functions integral at the centre stays
integral. -/
private theorem eventually_forall_mem {ι : Type*} [Finite ι] (P : Place ℂ F) (h : ι → F)
    (hh : ∀ i, h i ∈ P.toValuationSubring) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) P P),
      ∀ i, h i ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring := by
  have hc : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P) :=
    continuousAt_extChartAt_symm P
  have hopen : IsOpen (⋂ i, {w : Place ℂ F | h i ∈ w.toValuationSubring}) :=
    isOpen_iInter_of_finite fun i => PrimitiveAlongProof.isOpen_setOf_mem (h i)
  have hmem : (⋂ i, {w : Place ℂ F | h i ∈ w.toValuationSubring}) ∈
      𝓝 ((extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P)) := by
    rw [extChartAt_to_inv]
    exact hopen.mem_nhds (Set.mem_iInter.2 hh)
  filter_upwards [hc.preimage_mem_nhds hmem] with z hz
  exact fun i => Set.mem_iInter.1 hz i

omit [T2Space (Place ℂ F)] in

/-- The reading of a finite sum of differentials in the chart at a place. -/
private theorem readDifferential_sum_smul (P : Place ℂ F) [P.DCoordGenerates] {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (η : ι → Ω[F⁄ℂ]) {z : ℂ}
    (hz : ∀ i ∈ s, P.differentialCoeff (η i) ∈
      ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring) :
    P.readDifferential (∑ i ∈ s, c i • η i) z = ∑ i ∈ s, c i * P.readDifferential (η i) z := by
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  set Q : Place ℂ F := (extChartAt 𝓘(ℂ, ℂ) P).symm z with hQ
  have hQrat : Q.IsRational := Place.isRational_of_isCurveOver (K := ℂ) Q
  simp only [Place.readDifferential_apply, Place.chartRead_apply]
  rw [differentialCoeff_sum_smul, ← hQ, evalAt_sum_algebraMap_mul Q hQrat s c _ hz,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Charts

section Primitives

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]

/-- A finite sum of primitive forms along a path is primitive, with the summed primitives. -/
private theorem isPrimitiveAlong_sum_smul (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (η : ι → Ω[F⁄ℂ])
    (hη : ∀ i, η i ∈ regularDifferentials ℂ F) {P Q : Place ℂ F} (γ : Path P Q)
    (g : ι → unitInterval → ℂ) (hg : ∀ i, IsPrimitiveAlong (η i) γ (g i)) :
    IsPrimitiveAlong (∑ i, c i • η i) γ (fun t => ∑ i, c i * g i t) := by
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  intro t₀
  have hgen₀ := hgen (γ t₀)
  choose Φ hΦ hgΦ using fun i => hg i t₀
  refine ⟨fun z => ∑ i, c i * Φ i z, ?_, ?_⟩
  · have hgood := eventually_forall_mem (γ t₀) (fun i => (γ t₀).differentialCoeff (η i))
      (fun i => PrimitiveAlongProof.differentialCoeff_mem (hη i) (γ t₀))
    filter_upwards [Filter.eventually_all.2 hΦ, hgood] with z hz hz'
    rw [readDifferential_sum_smul (γ t₀) Finset.univ c η (fun i _ => hz' i)]
    exact HasDerivAt.fun_sum fun i _ => (hz i).const_mul (c i)
  · filter_upwards [Filter.eventually_all.2 hgΦ] with t ht
    simp only [ht]

end Primitives

section Main

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) (⊤ : WithTop ℕ∞) (Place ℂ F)] [CompactSpace (Place ℂ F)]
variable [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]

/-- The additive endomorphism of `ℂ ^ n` given by right multiplication by a matrix. -/
private def vecMulHom {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →+ (Fin n → ℂ) :=
  AddMonoidHom.mk' (fun u => Matrix.vecMul u S) fun x y => Matrix.add_vecMul S x y

private theorem vecMulHom_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    vecMulHom S u = Matrix.vecMul u S := rfl

end Main

end CorrespondenceVecProof

open CorrespondenceVecProof in

/-- **The correspondence commutes with the Abel–Jacobi map up to a period.**  For a basis `b` of the
regular differentials and the matrix `S` of the correspondence on that basis, the period lattice is
stable under `S`, and for a divisor of degree zero the Abel–Jacobi vector of the corresponding
divisor differs from the matrix multiple of the Abel–Jacobi vector by a period.  Statement from
`Theorems/Thm_AlgebraicCurve_abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice.lean`;
proof after the pin's `S_` file: the difference is locally constant on a connected space, the local
statements being the two ball rows and the reading of a sum of differentials. -/
theorem abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice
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
    (F' : Type*) [Field F'] [Algebra ℂ F'] [HasPrincipalDivisors ℂ F']
    (φ ψ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong ℂ ψ)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : ∀ j : Fin n, Differential.correspondence φ ψ (b j : Ω[F⁄ℂ]) =
      ∑ k : Fin n, S k j • (b k : Ω[F⁄ℂ])) :
    (∀ u ∈ pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])),
        Matrix.vecMul u S ∈ pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ]))) ∧
    ∀ D : Divisor ℂ F, Divisor.degree D = 0 →
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ (Divisor.correspondence φ ψ hφ hψ D) -
          Matrix.vecMul (abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D) S ∈
        pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
  classical
  set bΩ : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hbΩ
  have hb : ∀ i, bΩ i ∈ regularDifferentials ℂ F := fun i => (b i).2
  set T : Divisor ℂ F →+ Divisor ℂ F := Divisor.correspondence φ ψ hφ hψ with hT
  set TΩ : Ω[F⁄ℂ] →ₗ[ℂ] Ω[F⁄ℂ] := Differential.correspondence φ ψ with hTΩ
  set AJ : Divisor ℂ F →+ (Fin n → ℂ) := abelJacobiDiv bΩ P₀ with hAJ
  set Λ : Submodule ℤ (Fin n → ℂ) := pathPeriodLattice bΩ with hΛ
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have : IsCurveOver ℂ F' := by
    obtain ⟨x, hx, hxfin⟩ := hfg
    let instAlgebraF : Algebra F F' := algebraAlong ψ
    have hst : IsScalarTower ℂ F F' := isScalarTower_along ψ
    have hfin' : Module.Finite F F' := hfin
    set Kx : IntermediateField ℂ F := IntermediateField.adjoin ℂ ({x} : Set F) with hKx
    set y : F' := ψ x with hy_def
    set Ky : IntermediateField ℂ F' := IntermediateField.adjoin ℂ ({y} : Set F') with hKy
    have hy : Transcendental ℂ y := fun h =>
      hx ((isAlgebraic_algHom_iff ψ ψ.toRingHom.injective).mp h)
    have hmap : ∀ z ∈ Kx, ψ z ∈ Ky := by
      intro z hz
      have hKxy : Kx.map ψ = Ky := by
        rw [hKx, IntermediateField.adjoin_map, Set.image_singleton]
      rw [← hKxy]
      exact ⟨z, hz, rfl⟩
    let f : Kx →+* Ky := ψ.toRingHom.restrict Kx Ky hmap
    let instAlgKxF : Algebra Kx F' := ((algebraMap F F').comp (algebraMap Kx F)).toAlgebra
    have hstK : IsScalarTower Kx F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hfinK : Module.Finite Kx F' := Module.Finite.trans F F'
    let instAlgKxKy : Algebra Kx Ky := f.toAlgebra
    have hstKy : IsScalarTower Kx Ky F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hfd : FiniteDimensional Ky F' := Module.Finite.of_restrictScalars_finite Kx Ky F'
    have hsep : Algebra.IsSeparable Ky F' := by
      have : FiniteDimensional Ky F' := hfd
      infer_instance
    exact isCurveOver_of_transcendental hy hfd hsep
  have hTb : ∀ j, TΩ (bΩ j) ∈ regularDifferentials ℂ F := fun j =>
    Differential.correspondence_mem_regularDifferentials ℂ F F' hfg φ ψ hφ hψ hfin (hb j)
  have hprim : ∀ i, FibreSumProof.PrimOK (bΩ i) := fun i {P Q} γ =>
    exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF (bΩ i) (hb i) γ
  have hprimT : ∀ j, FibreSumProof.PrimOK (TΩ (bΩ j)) := fun j {P Q} γ =>
    exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF _ (hTb j) γ
  have hS' : ∀ j, TΩ (bΩ j) = ∑ k, S k j • bΩ k := hS
  have hlocal : ∀ P : Place ℂ F, ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target ∧
      ∃ (G Φ : Fin n → ℂ → ℂ),
        (∀ j, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          HasDerivAt (G j) (P.readDifferential (TΩ (bΩ j)) z) z) ∧
        (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          AJ (T (Finsupp.single ((extChartAt 𝓘(ℂ, ℂ) P).symm z) 1)) - AJ (T (Finsupp.single P 1)) -
            (fun j => G j z - G j (extChartAt 𝓘(ℂ, ℂ) P P)) ∈ Λ) ∧
        (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          abelJacobiVec bΩ P₀ ((extChartAt 𝓘(ℂ, ℂ) P).symm z) - abelJacobiVec bΩ P₀ P -
            (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) ∈ Λ) ∧
        (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r, ∀ j,
          G j z - ∑ i, S i j * Φ i z =
            G j (extChartAt 𝓘(ℂ, ℂ) P P) - ∑ i, S i j * Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) := by
    intro P
    have hgenP := hgen P
    obtain ⟨r₁, hr₁, htar₁, G, hG, hGAJ⟩ :=
      exists_ball_abelJacobiDiv_correspondence_sub_sub_mem_pathPeriodLattice F hfg hF F' φ ψ
        hφ hψ hfin bΩ hb P₀ P
    obtain ⟨r₂, hr₂, -, Φ, hΦ, hΦAJ⟩ :=
      exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice F hfg hF bΩ hb P₀ P
    obtain ⟨r₃, hr₃, hgood⟩ : ∃ r₃ : ℝ, 0 < r₃ ∧
        ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r₃,
          ∀ i, P.differentialCoeff (bΩ i) ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring :=
      Metric.eventually_nhds_iff_ball.1 (eventually_forall_mem P (fun i => P.differentialCoeff (bΩ i))
        (fun i => PrimitiveAlongProof.differentialCoeff_mem (hb i) P))
    set r := min r₁ (min r₂ r₃) with hr
    have hrpos : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
    have hb₁ : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆
        Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hb₂ : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆
        Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have hb₃ : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆
        Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨r, hrpos, hb₁.trans htar₁, G, Φ, fun j z hz => hG j z (hb₁ hz),
      fun z hz => hGAJ z (hb₁ hz), fun z hz => hΦAJ z (hb₂ hz), fun z hz j => ?_⟩
    have hc : extChartAt 𝓘(ℂ, ℂ) P P ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r :=
      Metric.mem_ball_self hrpos
    refine sub_eq_sub_of_hasDerivAt_eq (f' := fun w => P.readDifferential (TΩ (bΩ j)) w)
      (g := fun w => ∑ i, S i j * Φ i w) (fun w hw => hG j w (hb₁ hw)) (fun w hw => ?_) hz hc
    have hread : P.readDifferential (TΩ (bΩ j)) w =
        ∑ i, S i j * P.readDifferential (bΩ i) w := by
      rw [hS', readDifferential_sum_smul P Finset.univ (fun k => S k j) bΩ
        (fun i _ => hgood w (hb₃ hw) i)]
    show HasDerivAt (fun w => ∑ i, S i j * Φ i w) (P.readDifferential (TΩ (bΩ j)) w) w
    rw [hread]
    exact HasDerivAt.fun_sum fun i _ => (hΦ i w (hb₂ hw)).const_mul (S i j)
  have hpart1 : ∀ u ∈ Λ, Matrix.vecMul u S ∈ Λ := by
    intro u hu
    induction hu using Submodule.span_induction with
    | zero => rw [Matrix.zero_vecMul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact Submodule.add_mem _ hx hy
    | smul m x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ m hx
    | mem x hx =>
      obtain ⟨P, γ, rfl⟩ := hx
      choose g hg using fun i => (hprim i γ).1
      choose k hk using fun j => (hprimT j γ).1
      have hk' : ∀ j, IsPrimitiveAlong (TΩ (bΩ j)) γ (fun t => ∑ i, S i j * g i t) := fun j => by
        rw [hS']
        exact isPrimitiveAlong_sum_smul hgen (fun i => S i j) bΩ hb γ g hg
      have hkS : (fun j => k j 1 - k j 0) = Matrix.vecMul (fun i => pathIntegral (bΩ i) γ) S := by
        funext j
        have h := (hprimT j γ).2 _ _ (hk j) (hk' j) 1
        simp only [Matrix.vecMul, dotProduct, FibreSumProof.pathIntegral_eq (hprim _) (hg _)]
        have : k j 1 - k j 0 = ∑ i, S i j * g i 1 - ∑ i, S i j * g i 0 := by
          linear_combination h
        rw [this, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hkΛ : (fun j => k j 1 - k j 0) ∈ Λ := by
        set E : unitInterval → (Fin n → ℂ) := fun t =>
          AJ (T (Finsupp.single (γ t) 1)) - fun j => k j t with hE
        have hchain : ∀ t₀ : unitInterval, ∀ᶠ t in 𝓝 t₀, E t - E t₀ ∈ Λ.toAddSubgroup := by
          intro t₀
          set Q : Place ℂ F := γ t₀ with hQ
          obtain ⟨r, hr, htar, G, Φ, hG, hGAJ, -, -⟩ := hlocal Q
          choose Ψ hΨ hkΨ using fun j => hk j t₀
          simp only [← hQ] at hΨ hkΨ
          obtain ⟨ρ, hρ, hρr, hΨ'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ j, ∀ w ∈ Metric.ball
              (extChartAt 𝓘(ℂ, ℂ) Q Q) ρ, HasDerivAt (Ψ j) (Q.readDifferential (TΩ (bΩ j)) w) w := by
            have hall := Filter.eventually_all.2 hΨ
            obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := Metric.eventually_nhds_iff_ball.1 hall
            exact ⟨min ρ₀ r, lt_min hρ₀ hr, min_le_right _ _, fun j w hw =>
              hρ₀' w (Metric.ball_subset_ball (min_le_left _ _) hw) j⟩
          have hcst : ∀ j, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) Q Q) ρ,
              G j w - Ψ j w = G j (extChartAt 𝓘(ℂ, ℂ) Q Q) - Ψ j (extChartAt 𝓘(ℂ, ℂ) Q Q) :=
            fun j w hw => sub_eq_sub_of_hasDerivAt_eq
              (fun w' hw' => hG j w' (Metric.ball_subset_ball hρr hw')) (hΨ' j) hw
              (Metric.mem_ball_self hρ)
          have hsrc : ∀ᶠ t in 𝓝 t₀, γ t ∈ (extChartAt 𝓘(ℂ, ℂ) Q).source := by
            apply γ.continuous.continuousAt.preimage_mem_nhds
            rw [← hQ]
            exact (isOpen_extChartAt_source Q).mem_nhds (mem_extChartAt_source Q)
          have hball : ∀ᶠ t in 𝓝 t₀, extChartAt 𝓘(ℂ, ℂ) Q (γ t) ∈
              Metric.ball (extChartAt 𝓘(ℂ, ℂ) Q Q) ρ := by
            have hc : ContinuousAt (fun t => extChartAt 𝓘(ℂ, ℂ) Q (γ t)) t₀ := by
              refine (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) Q).comp_of_eq
                γ.continuous.continuousAt ?_
              rw [hQ]
            apply hc.preimage_mem_nhds
            rw [← hQ]
            exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
          have hkt₀ : ∀ j, k j t₀ = Ψ j (extChartAt 𝓘(ℂ, ℂ) Q Q) := fun j => by
            have h := ((Filter.eventually_all.2 hkΨ).self_of_nhds : _) j
            rw [h, ← hQ]
          filter_upwards [hsrc, hball, Filter.eventually_all.2 hkΨ] with t ht hbt hkt
          set z : ℂ := extChartAt 𝓘(ℂ, ℂ) Q (γ t) with hz
          have hγt : (extChartAt 𝓘(ℂ, ℂ) Q).symm z = γ t := (extChartAt 𝓘(ℂ, ℂ) Q).left_inv ht
          have h1 := hGAJ z (Metric.ball_subset_ball hρr hbt)
          rw [hγt] at h1
          have hk_eq : ((fun j => k j t) - fun j => k j t₀) =
              fun j => G j z - G j (extChartAt 𝓘(ℂ, ℂ) Q Q) := by
            funext j
            simp only [Pi.sub_apply, hkt j, hkt₀ j]
            have := hcst j z hbt
            linear_combination -this
          have hEt : E t - E t₀ = AJ (T (Finsupp.single (γ t) 1)) - AJ (T (Finsupp.single Q 1)) -
              ((fun j => k j t) - fun j => k j t₀) := by
            simp only [hE]
            rw [← hQ]
            abel
          show E t - E t₀ ∈ Λ
          rw [hEt, hk_eq]
          exact h1
        have h := AbelNecessityProof.sub_mem_of_eventually_sub_mem Λ.toAddSubgroup E hchain 1 0
        have hE10 : E 1 - E 0 = -(fun j => k j 1 - k j 0) := by
          simp only [hE, γ.source, γ.target]
          funext j
          simp only [Pi.sub_apply, Pi.neg_apply]
          ring
        rw [hE10] at h
        simpa using Λ.toAddSubgroup.neg_mem h
      rw [hkS] at hkΛ
      exact hkΛ
  refine ⟨hpart1, ?_⟩
  set δ : Divisor ℂ F →+ (Fin n → ℂ) := AJ.comp T - (vecMulHom S).comp AJ with hδ
  have hδapply : ∀ D, δ D = AJ (T D) - Matrix.vecMul (AJ D) S := fun D => rfl
  set f : Place ℂ F → (Fin n → ℂ) := fun Q => δ (Finsupp.single Q 1) with hf
  have hAJsingle : ∀ Q, AJ (Finsupp.single Q 1) = abelJacobiVec bΩ P₀ Q := fun Q => by
    simp only [hAJ, abelJacobiDiv_single, one_smul]
  have hfloc : ∀ P : Place ℂ F, ∀ᶠ Q in 𝓝 P, f Q - f P ∈ Λ.toAddSubgroup := by
    intro P
    obtain ⟨r, hr, htar, G, Φ, -, hGAJ, hΦAJ, hcst⟩ := hlocal P
    have hsrc : ∀ᶠ Q in 𝓝 P, Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source :=
      (isOpen_extChartAt_source P).mem_nhds (mem_extChartAt_source P)
    have hball : ∀ᶠ Q in 𝓝 P,
        extChartAt 𝓘(ℂ, ℂ) P Q ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r :=
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) P).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    filter_upwards [hsrc, hball] with Q hQ hzQ
    set z : ℂ := extChartAt 𝓘(ℂ, ℂ) P Q with hz
    have hQz : (extChartAt 𝓘(ℂ, ℂ) P).symm z = Q := (extChartAt 𝓘(ℂ, ℂ) P).left_inv hQ
    have h1 := hGAJ z hzQ
    have h2 := hΦAJ z hzQ
    have h3 := hpart1 _ h2
    rw [hQz] at h1 h2 h3
    have hlast : (fun j => G j z - G j (extChartAt 𝓘(ℂ, ℂ) P P)) -
        Matrix.vecMul (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) S = 0 := by
      funext j
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.vecMul, dotProduct]
      have := hcst z hzQ j
      have e : ∑ x, (Φ x z - Φ x (extChartAt 𝓘(ℂ, ℂ) P P)) * S x j =
          ∑ i, S i j * Φ i z - ∑ i, S i j * Φ i (extChartAt 𝓘(ℂ, ℂ) P P) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      linear_combination this
    show f Q - f P ∈ Λ
    have key : f Q - f P =
        (AJ (T (Finsupp.single Q 1)) - AJ (T (Finsupp.single P 1)) -
            fun j => G j z - G j (extChartAt 𝓘(ℂ, ℂ) P P)) -
          Matrix.vecMul (abelJacobiVec bΩ P₀ Q - abelJacobiVec bΩ P₀ P -
            fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) S +
          ((fun j => G j z - G j (extChartAt 𝓘(ℂ, ℂ) P P)) -
            Matrix.vecMul (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) S) := by
      simp only [hf, hδapply, hAJsingle, Matrix.sub_vecMul]
      abel
    rw [key, hlast, add_zero]
    exact Λ.sub_mem h1 h3
  have hpre : PreconnectedSpace (Place ℂ F) := inferInstance
  have hfglob : ∀ Q, f Q - f P₀ ∈ Λ := fun Q =>
    AbelNecessityProof.sub_mem_of_eventually_sub_mem Λ.toAddSubgroup f hfloc Q P₀
  have hδdiff : ∀ Q, δ (Finsupp.single Q 1 - Finsupp.single P₀ 1) ∈ Λ := fun Q => by
    rw [map_sub]; exact hfglob Q
  have hdeg : ∀ D : Divisor ℂ F, D.degree = D.sum fun _ m => m := by
    intro D
    induction D using Finsupp.induction with
    | zero => simp
    | single_add v m D' hv hm ih =>
        rw [map_add, Divisor.degree_single,
          IsCurveOver.forall_deg_eq_one_of_isAlgClosed (K := ℂ) v,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, ih]
        simp
  intro D hD
  have hDsum : D = D.sum fun v m => m • (Finsupp.single v 1 - Finsupp.single P₀ 1) := by
    have h1 : (D.sum fun v m => m • (Finsupp.single v 1 - Finsupp.single P₀ 1)) =
        (D.sum fun v m => Finsupp.single v m) - (D.sum fun _ m => m) • Finsupp.single P₀ 1 := by
      simp only [Finsupp.sum, smul_sub, Finsupp.smul_single_one, Finset.sum_sub_distrib,
        Finset.sum_smul]
    rw [h1, Finsupp.sum_single, ← hdeg D, hD, zero_smul, sub_zero]
  show δ D ∈ Λ
  rw [hDsum, map_finsuppSum]
  apply Submodule.finsuppSum_mem
  intro v _
  rw [map_zsmul]
  exact Λ.smul_mem _ (hδdiff v)

end AlgebraicCurve

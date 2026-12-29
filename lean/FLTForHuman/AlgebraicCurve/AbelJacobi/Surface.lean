/-
The surface and the period theory of a one-variable function field over `ℂ`, from the field datum
alone.

**The input.** One proposition, `IsFunctionField ℂ F`: a transcendental generator whose intermediate
field has finite degree over `ℂ`. Everything else is derived. Over `ℂ` — perfect and algebraically
closed — that datum gives

* `Algebra.EssFiniteType ℂ F`, from the finite dimension of the simple subextension;
* `IsCurveOver ℂ F`, from a transcendental generator over a perfect field;
* `HasCanonicalDivisor ℂ F`, from the curve axioms over a perfect field;
* the surface: a `Place.RiemannSurfaceGlue.ParamData F`, with its topology, charts, complex-manifold
  structure, compactness, Hausdorffness, connectedness, path connectedness and chart reading as
  projection theorems.

So the interface's eight-instance premise bundle is one `Prop` plus one construction. A consumer
supplies the field datum the pin assumes and nothing else.

**Why instances.** The definitions below have `Path` — hence the topology — in their argument types,
so the surface has to be an instance or every signature must spell `@Path (Place ℂ F) P.topology`.
The choice is coherent and `rfl`-stable, because the datum is a proposition: `surface_irrel` and
`periodLattice_irrel` record that two proofs of `IsFunctionField ℂ F` give the same surface and the
same lattice.

**The calculus.** `pathIntegral_add`, `pathIntegral_smul`, `pathIntegral_trans` and
`ordDifferential_nonneg_of_mem_regularDifferentials` are the integral's laws at this surface. Their
hypotheses are regularity along the path; the ported laws additionally need the chart reading and a
primitive, both supplied here by the surface.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.PathIntegralCalculus
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PathPrimitive
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ReciprocityRaw
public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.Place.ChartedSpace
public import FLTForHuman.AlgebraicCurve.Place.PathConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F]

/-! ## The field datum and what it derives -/

/-- A one-variable function field over `K`.  The interface's only input. -/
class IsFunctionField (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] : Prop where
  exists_transcendental : ∃ x : F, Transcendental K x ∧
    FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F

instance instEssFiniteType [IsFunctionField ℂ F] : Algebra.EssFiniteType ℂ F := by
  obtain ⟨x, hx, hfd⟩ := IsFunctionField.exists_transcendental (K := ℂ) (F := F)
  exact essFiniteType_of_transcendental_of_finiteDimensional hx hfd

instance instIsCurveOver [IsFunctionField ℂ F] : IsCurveOver ℂ F := by
  obtain ⟨x, hx, hfd⟩ := IsFunctionField.exists_transcendental (K := ℂ) (F := F)
  exact isCurveOver_of_transcendental_of_perfectField hx hfd

instance instHasCanonicalDivisor [IsFunctionField ℂ F] : HasCanonicalDivisor (K := ℂ) (F := F) :=
  hasCanonicalDivisor_of_isCurveOver (K := ℂ) (F := F)

/-! ## The surface -/

/-- The chart data of the place space, chosen once. -/
noncomputable def surface (F : Type*) [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] :
    Place.RiemannSurfaceGlue.ParamData F :=
  Classical.choice (Place.RiemannSurfaceGlue.nonempty_paramData (F := F)
    (IsFunctionField.exists_transcendental (K := ℂ) (F := F)))

noncomputable instance instTopologicalSpace [IsFunctionField ℂ F] : TopologicalSpace (Place ℂ F) :=
  (surface F).topology

noncomputable instance instChartedSpace [IsFunctionField ℂ F] : ChartedSpace ℂ (Place ℂ F) :=
  (surface F).charted

instance instIsManifold [IsFunctionField ℂ F] : IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F) :=
  (surface F).isManifold

instance instT2Space [IsFunctionField ℂ F] : T2Space (Place ℂ F) :=
  (surface F).t2Space

instance instCompactSpace [IsFunctionField ℂ F] : CompactSpace (Place ℂ F) :=
  (surface F).compactSpace (IsFunctionField.exists_transcendental (K := ℂ) (F := F))

instance instConnectedSpace [IsFunctionField ℂ F] : ConnectedSpace (Place ℂ F) :=
  (surface F).connectedSpace (IsFunctionField.exists_transcendental (K := ℂ) (F := F))

instance instPathConnectedSpace [IsFunctionField ℂ F] : PathConnectedSpace (Place ℂ F) :=
  Place.pathConnectedSpace

/-- The chart reading: in every chart, a nonzero function reads as a meromorphic function whose
meromorphic order at the image of the place is the order of the place. -/
class ChartsReadOrd (F : Type*) [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)]
    [ChartedSpace ℂ (Place ℂ F)] : Prop where
  reads : ∀ (f : F), f ≠ 0 → ∀ (v : Place ℂ F),
    MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) ∧
    meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)

instance instChartsReadOrd [IsFunctionField ℂ F] : ChartsReadOrd F :=
  ⟨(surface F).orderClause⟩

/-- The chart reading as an explicit hypothesis, the form the ported calculus takes it in. -/
theorem chartsRead (F : Type*) [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] :
    ∀ (f : F), f ≠ 0 → ∀ (v : Place ℂ F),
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ) :=
  (surface F).orderClause

/-- The surface does not depend on the proof of the field datum. -/
theorem surface_irrel (i₁ i₂ : IsFunctionField ℂ F) :
    @surface F _ _ i₁ = @surface F _ _ i₂ := rfl

/-! ## The integral's calculus -/

variable [IsFunctionField ℂ F]

/-- A primitive exists along a path of regular order. -/
theorem exists_isPrimitiveAlong {P Q : Place ℂ F} (γ : Path P Q) {θ : Ω[F⁄ℂ]}
    (hθ : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential θ) :
    ∃ g, IsPrimitiveAlong θ γ g :=
  (exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg F
    (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) (chartsRead F) θ γ hθ).1

/-- **The path integral is additive in the form.** -/
theorem pathIntegral_add {P Q : Place ℂ F} (γ : Path P Q) (u w : Ω[F⁄ℂ])
    (hu : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u)
    (hw : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential w) :
    pathIntegral (u + w) γ = pathIntegral u γ + pathIntegral w γ :=
  CellPeriods.pathIntegral_add (hF := chartsRead F) hu hw (exists_isPrimitiveAlong γ hu)
    (exists_isPrimitiveAlong γ hw)

/-- **The path integral is homogeneous.** -/
theorem pathIntegral_smul {P Q : Place ℂ F} (γ : Path P Q) (c : ℂ) (u : Ω[F⁄ℂ])
    (hu : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u) :
    pathIntegral (c • u) γ = c * pathIntegral u γ :=
  CellPeriods.pathIntegral_smul (hF := chartsRead F) hu c (exists_isPrimitiveAlong γ hu)

/-- **The path integral is additive in the path.** -/
theorem pathIntegral_trans {P Q R : Place ℂ F} (u : Ω[F⁄ℂ]) (γ : Path P Q) (δ : Path Q R)
    (hγ : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u)
    (hδ : ∀ t : unitInterval, 0 ≤ (δ t).ordDifferential u) :
    pathIntegral u (γ.trans δ) = pathIntegral u γ + pathIntegral u δ :=
  CellPeriods.pathIntegral_trans (exists_isPrimitiveAlong γ hγ) (exists_isPrimitiveAlong δ hδ)

/-- **A first-kind differential is regular at every place.** -/
theorem ordDifferential_nonneg_of_mem_regularDifferentials {u : Ω[F⁄ℂ]}
    (hu : u ∈ regularDifferentials ℂ F) (v : Place ℂ F) : 0 ≤ v.ordDifferential u :=
  CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials hu v

/-! ## The period vocabulary -/

/-- The first-kind differentials `H⁰(X, Ω¹)`. -/
abbrev FirstKind (F : Type*) [Field F] [Algebra ℂ F] := ↥(regularDifferentials ℂ F)

/-- The period of a first-kind differential along a path, as a linear functional. -/
def periodAlong {P Q : Place ℂ F} (γ : Path P Q) : Module.Dual ℂ (FirstKind F) where
  toFun u := pathIntegral (u : Ω[F⁄ℂ]) γ
  map_add' u w := pathIntegral_add γ (u : Ω[F⁄ℂ]) w
    (fun t => ordDifferential_nonneg_of_mem_regularDifferentials u.2 (γ t))
    (fun t => ordDifferential_nonneg_of_mem_regularDifferentials w.2 (γ t))
  map_smul' c u := by
    simpa using pathIntegral_smul γ c (u : Ω[F⁄ℂ])
      (fun t => ordDifferential_nonneg_of_mem_regularDifferentials u.2 (γ t))

/-- **The period lattice**: the `ℤ`-span of the periods of loops. -/
def periodLattice (F : Type*) [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] :
    Submodule ℤ (Module.Dual ℂ (FirstKind F)) :=
  Submodule.span ℤ (Set.range fun γ : (Σ P : Place ℂ F, Path P P) => periodAlong γ.2)

/-- The Abel–Jacobi value of a point: the integral of a first-kind differential along a path from the
base point. -/
def abelJacobiPoint (P₀ P : Place ℂ F) : Module.Dual ℂ (FirstKind F) :=
  periodAlong (Classical.choice (Place.nonempty_path P₀ P))

/-- **The Abel–Jacobi map** on divisors, valued in the dual of the first-kind differentials. -/
def abelJacobi (P₀ : Place ℂ F) : Divisor ℂ F →+ Module.Dual ℂ (FirstKind F) :=
  Finsupp.liftAddHom fun P => zmultiplesHom (Module.Dual ℂ (FirstKind F)) (abelJacobiPoint P₀ P)

/-- A third-kind form for a divisor `D`: at worst simple poles, and the residue at `v` is the
coefficient of `D` at `v`. -/
def IsThirdKind (u : Ω[F⁄ℂ]) (D : Divisor ℂ F) : Prop :=
  ∀ v : Place ℂ F, -1 ≤ v.ordDifferential u ∧
    Place.evalAt v (v.dCoordFn * v.differentialCoeff u) = (D v : ℂ)

omit [IsFunctionField ℂ F] in
/-- The period lattice does not depend on the proof of the field datum. -/
theorem periodLattice_irrel (i₁ i₂ : IsFunctionField ℂ F) :
    @periodLattice F _ _ i₁ = @periodLattice F _ _ i₂ := rfl

end AlgebraicCurve

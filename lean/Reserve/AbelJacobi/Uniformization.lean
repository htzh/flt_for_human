/-
# The Abel–Jacobi interface

A statement-level sketch of the complex-analytic Jacobian layer of a curve, in one
vocabulary: the period datum, the criterion `principal ↔ period`, the uniformization
`Pic⁰ ≅ V*/Λ`, its arithmetic consequences, the correspondence layer, the modular
instance, and the bridge between the two instances.

Every proof is `sorry`. This module is not a port and carries no `spec-pin:` wire: it is
the shape the port's Abel–Jacobi statements should take, written to the standard of
`lean/topics/refactor.md` —

* **no proof-step premises**: every theorem says one mathematical thing. Hypotheses are
  the data and the mathematics (a curve, a compact Riemann surface structure, a
  correspondence with the norm formula), never a lemma that a proof happens to need;
* **shape follows the math**: the objects are the ones of the mathematics — the
  first-kind differentials, the period lattice as the `ℤ`-span of loop periods, the
  Abel–Jacobi map on divisors, the quotient by the lattice, correspondences, the
  segment period of a cusp form — and the theorems are the statements about them;
* **one vocabulary**: there is one period lattice (`periodLattice`, and `periodLatticeOf`
  at a modular curve, identified by the bridge of §7), one Abel–Jacobi map (`abelJacobi`),
  one criterion (`(C₀)`–`(C₃)` of §2), one correspondence (`Correspondence` of §5). The
  pin's coordinate spellings — `Fin g → ℂ`-valued vectors, the `_complex` twins,
  existentially packaged lattices — are presentations, and appear only as the lemmas
  that produce them.

The hypothesis bundle of the interface is a compact connected Riemann surface structure
on the places, in which the reading of a nonzero function has order `ord_v`; it is carried
explicitly by the definitions of §1 (so every statement about the period lattice has it)
and produced wholesale by the ported `exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex`.

**Scope: what is here and what is not.** The Abel–Jacobi obligation is the criterion in
both directions, the lattice, the functoriality of `abelJacobi` under correspondences, and
the arithmetic clauses `(T)`, `(D)`, `(F)`, `(C)`; all of it is stated, and every operator
clause of the modular mouth is an instance of the functoriality identity
`abelJacobi_correspondence`. Outside the segment, and matching `math/032` §1.5 item for
item, are three things: the existence of the diamond automorphism (ported —
`ModularCurve/XH/Inputs.lean` proves the whole input bundle, so nothing is owed), the
descent from `ℂ` to an arbitrary algebraically closed field of characteristic zero together
with the constant-field invariance of the torsion (also ported, and what carries
`(T) (D) (F) (C)` to the pin's generality), and what the reduction of the curve mod `ℓ` does
to the operators — the congruence identifying the arithmetic Frobenius with the Hecke
operator, and the inertia action on the torsion (not ported, owed, and a theory of
reduction rather than of Abel–Jacobi).

That "the Hecke, diamond and conjugation correspondences act on `V` as `heckeTLinH`,
`heckeULinH`, `diamondLinH` and by the `J`-conjugation" is *not* on that list: it is this
module's own `abelJacobi_correspondence` read at those correspondences, i.e. the segment's
work, and it is the one identity the modular side still owes. What the port does have is
that those correspondences exist with their finiteness and norm data.

Not stated below, and deliberately: Riemann's bilinear relation, and with it the symplectic
basis of `H₁` that it needs. `math/032` §3.9 calls a symplectic basis a *presentation* of the
one lattice, and the vocabulary here carries no intersection pairing to present it with; its
one use, the normalization of a third-kind form by the lattice, is stated as
`exists_regular_sub_period_mem_two_pi_I_mul`.

Mathematics: `math/032-abel-jacobi-interface.md`, which states and traces every
statement below. Where a statement here is already in the tree the docstring names the
ported theorem it rests on, so that the missing mathematics is visible at a glance; the
imports of the `Period*`, `Parabolic*` and `ComplexPlaceDictionary*` modules are those
ported inputs.
-/

import FLTForHuman.AlgebraicCurve.Defs.Divisor
import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.Correspondence
import FLTForHuman.AlgebraicCurve.Differential.PushPull
import FLTForHuman.AlgebraicCurve.Differential.CorrespondenceRegular
import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
import FLTForHuman.AlgebraicCurve.Place.ChartedSpace
import FLTForHuman.AlgebraicCurve.Pic0.Torsion
import FLTForHuman.AlgebraicCurve.WeilExchange.WeilReciprocity
import FLTForHuman.Elliptic.TateModule
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive
import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
import FLTForHuman.ModularCurve.Period.PeriodLatticeSpan
import FLTForHuman.ModularCurve.Period.PeriodLatticeRank
import FLTForHuman.ModularCurve.Period.HeckeStability
import FLTForHuman.ModularCurve.Period.PeriodMapHecke
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryPoint
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
import FLTForHuman.ModularCurve.Defs.ArithmeticGalois
import FLTForHuman.ModularCurve.XH.FunctionField
import FLTForHuman.ModularCurve.XH.Operators
import FLTForHuman.ModularCurve.XH.Inputs
import FLTForHuman.GaloisRep.Defs.ComplexConjugation
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularCurve.X1.RegularDifferentialsCuspForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

set_option autoImplicit false

noncomputable section

open AlgebraicCurve KaehlerDifferential
open Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace AbelJacobi

/-! ## 1. The period datum

The curve side of the interface. Over `ℂ` the places of `F` are the points of a compact
connected Riemann surface, the first-kind differentials are the regular differentials,
and the period lattice is the `ℤ`-span of the periods of loops. Nothing here uses a
basis: a basis of the differentials is a *presentation* of the lattice (`periodMatrix`).
-/

/-- The first-kind differentials `H⁰(X, Ω¹)`, as a vector space over the base field. -/
abbrev FirstKind (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] :=
  ↥(regularDifferentials K F)

section Curve

/-- The finite one-variable-function-field hypothesis carried by the pin's curve
statements. It is explicit because constant-field descent consumes the datum, not merely
its existence through instance search. -/
def IsFunctionField (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] : Prop :=
  ∃ x : F, Transcendental K x ∧
    FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F

/-- The algebraic hypotheses of the general curve interface. The chart/order clause does
not replace the curve axioms: primitive existence and the differential calculus consume both. -/
class CurveData (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] : Prop where
  hfg : IsFunctionField ℂ F
  isCurveOver : IsCurveOver ℂ F
  hasCanonicalDivisor : HasCanonicalDivisor (K := ℂ) (F := F)

attribute [instance] CurveData.isCurveOver CurveData.hasCanonicalDivisor

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [CurveData F]

/-- The charts are the charts of the curve: the reading of a nonzero function at a place is
meromorphic there, of order `v.ord`. -/
class HasCurveCharts (F : Type*) [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)]
    [ChartedSpace ℂ (Place ℂ F)] : Prop where
  meromorphic : ∀ (f : F) (v : Place ℂ F), f ≠ 0 →
    MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) ∧
    meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)

/-- Additivity of the path integral in the form, for forms regular along the path. The
regularity hypothesis is not cosmetic: `pathIntegral` is `0` when no primitive exists along the
path, so the identity without it is false (take `u` with a pole on `γ` and `w = -u + v` with `v`
regular). The pin's own row, `AlgebraicCurve.pathIntegral_finset_sum_smul`, carries the same
hypothesis. -/
theorem pathIntegral_add {P Q : Place ℂ F} (γ : Path P Q) (u w : Ω[F⁄ℂ])
    (hu : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u)
    (hw : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential w) :
    pathIntegral (u + w) γ = pathIntegral u γ + pathIntegral w γ := sorry

/-- Homogeneity of the path integral in the form, regular along the path (same reason). -/
theorem pathIntegral_smul {P Q : Place ℂ F} (γ : Path P Q) (c : ℂ) (u : Ω[F⁄ℂ])
    (hu : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u) :
    pathIntegral (c • u) γ = c * pathIntegral u γ := sorry

/-- A first-kind differential is regular at every place: its order there is non-negative, which
is what makes the path-integral calculus apply to it. -/
theorem ordDifferential_nonneg_of_mem_regularDifferentials {u : Ω[F⁄ℂ]}
    (hu : u ∈ regularDifferentials ℂ F) (v : Place ℂ F) : 0 ≤ v.ordDifferential u := sorry

/-- The period of a first-kind differential along a path, as a linear functional. The two
linearity fields hold because a first-kind differential is regular everywhere, so the
path-integral calculus applies (`pathIntegral_add`, `pathIntegral_smul`). Under `CurveData`
the pin's `exists_isPrimitiveAlong_of_mem_regularDifferentials` supplies the required primitive
existence and uniqueness inputs; that surface-integral development is owed here. -/
def periodAlong {P Q : Place ℂ F} (γ : Path P Q) : Module.Dual ℂ (FirstKind ℂ F) where
  toFun u := pathIntegral (u : Ω[F⁄ℂ]) γ
  map_add' := fun u w => pathIntegral_add γ (u : Ω[F⁄ℂ]) w
    (fun t => ordDifferential_nonneg_of_mem_regularDifferentials u.2 (γ t))
    (fun t => ordDifferential_nonneg_of_mem_regularDifferentials w.2 (γ t))
  map_smul' := fun c u => by
    simpa using pathIntegral_smul γ c (u : Ω[F⁄ℂ])
      (fun t => ordDifferential_nonneg_of_mem_regularDifferentials u.2 (γ t))

/-- **The period lattice**: the `ℤ`-span of the periods of loops. Basis-free: it is the
image of `H₁(X, ℤ)` under the period pairing, written with loops in place of cycles. -/
def periodLattice (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [CurveData F] [HasCurveCharts F] :
    Submodule ℤ (Module.Dual ℂ (FirstKind ℂ F)) :=
  Submodule.span ℤ (Set.range fun γ : (Σ P : Place ℂ F, Path P P) => periodAlong γ.2)

/-- A basis of the first-kind differentials, in coordinates: the map
`u ↦ (fun i => u (b i))` from the dual to `Fin n → ℂ`. -/
def coordinatesOfBasis {n : ℕ} (b : Module.Basis (Fin n) ℂ (FirstKind ℂ F)) :
    Module.Dual ℂ (FirstKind ℂ F) →ₗ[ℤ] (Fin n → ℂ) where
  toFun u := fun i => u (b i)
  map_add' u w := by funext i; simp
  map_smul' m u := by funext i; simp

/-- **The period matrix**: the period lattice in the coordinates of a basis. A
presentation of the lattice, not a second lattice. -/
def periodMatrix [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (FirstKind ℂ F)) :
    Submodule ℤ (Fin n → ℂ) :=
  Submodule.map (coordinatesOfBasis b) (periodLattice F)

/-- The Abel–Jacobi value of a point, as a functional: the integral of a first-kind
differential along a path from the base point. -/
def abelJacobiPoint [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F]
    (P₀ P : Place ℂ F) : Module.Dual ℂ (FirstKind ℂ F) := by
  classical
  exact if h : Nonempty (Path P₀ P) then periodAlong (Classical.choice h) else 0

/-- **The Abel–Jacobi map** on degree-zero divisors, valued in the dual of the
first-kind differentials. Additive in the divisor by construction; it descends to
divisor classes exactly by `(C₀)` of §2. -/
def abelJacobi [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F]
    (P₀ : Place ℂ F) : Divisor ℂ F →+ Module.Dual ℂ (FirstKind ℂ F) :=
  Finsupp.liftAddHom fun P => zmultiplesHom (Module.Dual ℂ (FirstKind ℂ F)) (abelJacobiPoint P₀ P)

/-- The Abel–Jacobi map modulo the period lattice. It is well defined on divisor classes
by `(C₀)`, injective by `(C₁)` and surjective by `(C₃)`. -/
def abelJacobiClass [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F]
    (P₀ : Place ℂ F) :
    Divisor ℂ F →+ (Module.Dual ℂ (FirstKind ℂ F) ⧸ periodLattice F) :=
  (Submodule.mkQ (periodLattice F)).toAddMonoidHom.comp (abelJacobi P₀)

/-- A third-kind form for a divisor `D`: at worst simple poles, and the residue at `v` is
the coefficient of `D` at `v`. -/
def IsThirdKind [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F] (u : Ω[F⁄ℂ]) (D : Divisor ℂ F) : Prop :=
  ∀ v : Place ℂ F, -1 ≤ v.ordDifferential u ∧
    Place.evalAt v (v.dCoordFn * v.differentialCoeff u) = (D v : ℂ)

/-- The divisor of a nonzero function, as a divisor of degree zero. The values are
determined (`v.ord f`), so the choice is immaterial. -/
def divisorOf (f : F) (hf : f ≠ 0) : Divisor ℂ F :=
  (HasPrincipalDivisors.exists_divisor f hf).choose

theorem divisorOf_apply (f : F) (hf : f ≠ 0) (v : Place ℂ F) : divisorOf f hf v = v.ord f :=
  (HasPrincipalDivisors.exists_divisor f hf).choose_spec.1 v

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
  [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F]

/-! ## 2. The interface

Four clauses of the canonical uniformization at a curve over `ℂ`: the criterion in both
directions, the lattice, and surjectivity. -/

/-- **(C₀) Forward Abel.** The divisor of a function has a period for its Abel–Jacobi
value: the logarithmic derivative of `f` is a third-kind form whose periods are
multiples of `2πi`. -/
theorem abelJacobi_divisorOf_mem_periodLattice (P₀ : Place ℂ F) (f : F) (hf : f ≠ 0) :
    abelJacobi P₀ (divisorOf f hf) ∈ periodLattice F := sorry

/-- **(C₁) Converse Abel.** A degree-zero divisor whose Abel–Jacobi value is a period is
principal. Both developments prove this by exponentiating a third-kind form; §4 is the
surface engine, §6 the `ℍ` engine. -/
theorem isPrincipal_of_mem_periodLattice (P₀ : Place ℂ F) (D : Divisor ℂ F)
    (hD : Divisor.degree D = 0) (h : abelJacobi P₀ D ∈ periodLattice F) :
    D.IsPrincipal := sorry

/-- **(C₃) Surjectivity.** Every functional on the first-kind differentials is the
Abel–Jacobi value of a degree-zero divisor, modulo the lattice. The proof uses local inversion
at a frame and the additive-subgroup-with-interior argument (`math/032` §4.4). -/
theorem exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice (P₀ : Place ℂ F)
    (u : Module.Dual ℂ (FirstKind ℂ F)) :
    ∃ D : Divisor ℂ F, Divisor.degree D = 0 ∧ abelJacobi P₀ D - u ∈ periodLattice F := sorry

/-- **The criterion, on divisor classes**: the kernel of the Abel–Jacobi map on `Pic⁰` is
trivial, i.e. the map is injective. With **(C₀)** this is `(C₁)`. -/
theorem abelJacobiClass_eq_zero_iff (P₀ : Place ℂ F) (D : Divisor.degZero (K := ℂ) (F := F)) :
    abelJacobiClass P₀ D = 0 ↔ Divisor.IsPrincipal (D : Divisor ℂ F) := sorry

/-- **(C₂) The lattice is free of finite rank.** -/
theorem periodLattice_free : Module.Free ℤ (periodLattice F) := sorry

/-- **(C₂) It is finitely generated.** Kept separate from the rank equation: the latter is
not by itself a finite-generation assumption for a lattice-algebra consumer. -/
theorem periodLattice_finite : Module.Finite ℤ (periodLattice F) := sorry

/-- **(C₂) Its rank is `2g`.** -/
theorem periodLattice_finrank [HasCanonicalDivisor (K := ℂ) (F := F)] :
    Module.finrank ℤ (periodLattice F) = 2 * genus ℂ F := sorry

/-- **(C₂) It spans over `ℝ`**, i.e. it is a lattice in the real vector space `V*`. -/
theorem periodLattice_realSpan :
    Submodule.span ℝ ((periodLattice F : Set (Module.Dual ℂ (FirstKind ℂ F)))) = ⊤ := sorry

/-- **(U) The uniformization.** `V*/Λ` is the Jacobian. -/
theorem nonempty_pic0_equiv_quotient_periodLattice :
    Nonempty (Pic0 ℂ F ≃+ (Module.Dual ℂ (FirstKind ℂ F) ⧸ periodLattice F)) := sorry

/-! ## 3. The arithmetic consequences of the interface

Once `(U)` holds, the torsion, the divisibility, the order and the cotangent faithfulness
of `Pic⁰` are algebra. The lemmas are stated here in their uniform forms; §8 states the
consumers' own forms. -/

/-- The torsion of a quotient by a lattice: `#(V/Λ)[n] = n ^ rank Λ`. -/
theorem natCard_torsion_quotient_eq_pow_finrank [HasCanonicalDivisor (K := ℂ) (F := F)]
    (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (Module.Dual ℂ (FirstKind ℂ F) ⧸ periodLattice F) (n : ℤ)) =
      n ^ Module.finrank ℤ (periodLattice F) := sorry

/-- **(T) The order of the `n`-torsion.** -/
theorem natCard_torsion_eq_pow_genus [HasCanonicalDivisor (K := ℂ) (F := F)]
    (n : ℕ) (hn : n ≠ 0) : Nat.card (Pic0.torsion ℂ F n) = n ^ (2 * genus ℂ F) := sorry

/-- **(D) Divisibility.** A complex torus is a divisible group. -/
theorem exists_nsmul_eq_of_uniformization (n : ℕ) (hn : n ≠ 0) (x : Pic0 ℂ F) :
    ∃ y : Pic0 ℂ F, n • y = x := sorry

/-- **(F) Finiteness of the torsion.** -/
theorem finite_torsion [HasCanonicalDivisor (K := ℂ) (F := F)] (n : ℕ) (hn : n ≠ 0) :
    Finite {c : Pic0 ℂ F // n • c = 0} := sorry

/-- Multiplication by `n` is onto with finite kernel and the kernel has `n ^ 2g` elements;
the two together give `Pic⁰[n] ≅ (ℤ/n)^{2g}`. -/
theorem nonempty_torsion_equiv_zmod [HasCanonicalDivisor (K := ℂ) (F := F)]
    (n : ℕ) (hn : n ≠ 0) :
    Nonempty (Pic0.torsion ℂ F n ≃+ (Fin (2 * genus ℂ F) → ZMod n)) := sorry

/-! ## 4. The engine on a compact Riemann surface

The general-side proof of the criterion. One construction — a third-kind form, its
normalization by the lattice, and exponentiation — and one identity inside the
normalization, Riemann's bilinear relation.

Riemann's bilinear relation is *not* stated here as a separate theorem: it needs the
symplectic basis of `H₁(X, ℤ)`, which the vocabulary does not carry. Its one use is the
normalization below: `AJ(D) ∈ Λ` says that `2πi·AJ(D)` is the symplectic pairing with an
integral vector, the period space is Lagrangian, and so the period vector of a third-kind
form can be moved onto the integral structure. The fullness of the lattice (§2) is not a
bilinear relation: it is the maximum-modulus argument on the primitive.
-/

/-- Third-kind forms exist for every divisor of degree zero: the only obstruction to
prescribed residues is their sum. Riemann–Roch supplies the rest. -/
theorem exists_isThirdKind (D : Divisor ℂ F) (hD : Divisor.degree D = 0) :
    ∃ u : Ω[F⁄ℂ], IsThirdKind u D := sorry

/-- **The integral's calculus, concatenation.** The path integral is additive in the path, for
a form regular along both pieces (same reason as `pathIntegral_add`). With `pathIntegral_add`
and `pathIntegral_smul` these three are the whole calculus the interface uses; the pin's own
`pathIntegral_finset_sum_smul` carries the same regularity hypothesis, and nothing about chart
changes is needed. -/
theorem pathIntegral_trans {P Q R : Place ℂ F} (u : Ω[F⁄ℂ]) (γ : Path P Q) (δ : Path Q R)
    (hγ : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u)
    (hδ : ∀ t : unitInterval, 0 ≤ (δ t).ordDifferential u) :
    pathIntegral u (γ.trans δ) = pathIntegral u γ + pathIntegral u δ := sorry

/-- **The normalization step.** If the Abel–Jacobi value of `D` is a period, then a
third-kind form for `D` can be corrected by a first-kind form so that all its periods
become integral multiples of `2πi`. This is where the lattice is used, and where
Riemann's bilinear relation enters: `AJ(D) ∈ Λ` puts the period vector of the form on
the integral structure. -/
theorem exists_regular_sub_period_mem_two_pi_I_mul (P₀ : Place ℂ F) (D : Divisor ℂ F)
    (hD : Divisor.degree D = 0) (u : Ω[F⁄ℂ]) (hu : IsThirdKind u D)
    (h : abelJacobi P₀ D ∈ periodLattice F) :
    ∃ z ∈ regularDifferentials ℂ F, ∀ (P : Place ℂ F) (γ : Path P P),
      (∀ t : unitInterval, D (γ t) = 0) →
        ∃ m : ℤ, pathIntegral (u - z) γ = 2 * Real.pi * Complex.I * m := sorry

/-- **Exponentiation.** A third-kind form whose periods are integral multiples of `2πi`
exponentiates to a function with the given divisor. -/
theorem isPrincipal_of_isThirdKind_period (D : Divisor ℂ F) (u : Ω[F⁄ℂ])
    (hu : IsThirdKind u D)
    (hper : ∀ (P : Place ℂ F) (γ : Path P P), (∀ t : unitInterval, D (γ t) = 0) →
      ∃ m : ℤ, pathIntegral u γ = 2 * Real.pi * Complex.I * m) :
    D.IsPrincipal := sorry

end Curve

/-! ## 5. Correspondences

A correspondence is two maps `F → F'` with the finiteness and norm data: `pull` is the
map along which divisors are pulled back and forms traced, `push` the map along which
divisors are pushed forward and forms pulled back. The two actions on `Ω` and on `Pic⁰`
are transposes of each other, and that is the whole content of cotangent faithfulness.
-/

variable (K : Type*) [Field K]

/-- A correspondence `F → F'`: the two maps and their finiteness and norm data. The
source curve assumptions are carried separately by the actions below, so that their use by the
differential regularity theorem is explicit. -/
structure Correspondence (F F' : Type*) [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F'] where
  /-- the map along which divisors are pulled back and forms traced -/
  pull : F →ₐ[K] F'
  /-- the map along which divisors are pushed forward and forms pulled back -/
  push : F →ₐ[K] F'
  pull_integral : pull.toRingHom.IsIntegral
  push_integral : push.toRingHom.IsIntegral
  /-- the fundamental identity, i.e. `pull` is a morphism of curves -/
  fundamental : FundamentalIdentityAlong K pull pull_integral
  /-- `push` is finite -/
  finite : FiniteAlong K push
  /-- the norm formula for `push` -/
  norm : NormFormulaAlong K push finite

namespace Correspondence

variable {K} {F F' : Type*} [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [HasPrincipalDivisors K F']

/-- The action on divisors: pull back, then push forward. -/
def divisor (C : Correspondence K F F') : Divisor K F →+ Divisor K F :=
  (AlgebraicCurve.Divisor.pushforwardAlong C.push C.push_integral).comp
    (AlgebraicCurve.Divisor.pullbackAlong C.pull C.pull_integral)

/-- The action on differentials: pull back along `push`, then trace along the finite map
`pull`. This is the transpose of the divisor action. -/
def onDifferential (C : Correspondence K F F') : Ω[F⁄K] →ₗ[K] Ω[F⁄K] :=
  (AlgebraicCurve.Differential.traceAlong C.pull).comp
    (AlgebraicCurve.Differential.pullbackAlong C.push)

theorem divisor_mem_degZero (C : Correspondence K F F') {D : Divisor K F}
    (hD : Divisor.degree D = 0) : Divisor.degree (C.divisor D) = 0 := sorry

theorem isPrincipal_divisor (C : Correspondence K F F') {D : Divisor K F}
    (hD : D.IsPrincipal) : (C.divisor D).IsPrincipal := sorry

theorem mem_firstKind [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (C : Correspondence K F F') (hfg : IsFunctionField K F) {u : Ω[F⁄K]}
    (hu : u ∈ regularDifferentials K F) :
    C.onDifferential u ∈ regularDifferentials K F := by
  have : IsCurveOver K F' := isCurveOver_along hfg C.push C.finite
  simpa only [onDifferential, LinearMap.comp_apply, Differential.correspondence_apply]
    using Differential.correspondence_mem_regularDifferentials K F F' hfg
      C.pull C.push C.pull_integral C.push_integral C.finite hu

/-- The divisor action restricted to degree-zero divisors. -/
def divisorDegZero (C : Correspondence K F F') :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F) :=
  (C.divisor.domRestrict (Divisor.degZero (K := K) (F := F))).codRestrict _
    (fun D => C.divisor_mem_degZero D.2)

/-- The action on divisor classes: the correspondence endomorphism of `Pic⁰`. -/
def onPic0 (C : Correspondence K F F') : Pic0 K F →ₗ[ℤ] Pic0 K F :=
  (QuotientAddGroup.map _ _ (C.divisorDegZero) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact C.isPrincipal_divisor hD)).toIntLinearMap

/-- The action on the first-kind differentials, `K`-linearly so that its dual acts on the
period functionals. -/
def onFirstKind [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (C : Correspondence K F F') (hfg : IsFunctionField K F) : FirstKind K F →ₗ[K] FirstKind K F where
  toFun u := ⟨C.onDifferential (u : Ω[F⁄K]), C.mem_firstKind hfg u.2⟩
  map_add' u w := by
    apply Subtype.ext
    simp
  map_smul' c u := by
    apply Subtype.ext
    simp

end Correspondence

section ChangeOfVariables

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [CurveData F]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
  [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [HasCurveCharts F]
variable {F' : Type*} [Field F'] [Algebra ℂ F'] [HasPrincipalDivisors ℂ F']

/-- **The change-of-variables identity for correspondences.** The Abel–Jacobi map
intertwines the divisor action of a correspondence with the transpose of its action on
the first-kind differentials, up to a period. This is the one functoriality the interface
needs: every operator clause of **(M)** is this identity with the correspondence's action
on cusp forms supplied. -/
theorem abelJacobi_correspondence (C : Correspondence ℂ F F') (P₀ : Place ℂ F)
    (D : Divisor ℂ F) (hD : Divisor.degree D = 0) :
    (∀ l ∈ periodLattice F,
      (C.onFirstKind (CurveData.hfg (F := F))).dualMap l ∈ periodLattice F) ∧
    ∃ l ∈ periodLattice F, ∀ u : FirstKind ℂ F,
      abelJacobi P₀ (C.divisor D) u =
        abelJacobi P₀ D (C.onFirstKind (CurveData.hfg (F := F)) u) + l u := sorry

end ChangeOfVariables

section FreeAlgebra

variable {𝕂 : Type*} [Field 𝕂] {F : Type*} [Field F] [Algebra 𝕂 F]
variable {ι : Type*} {F' : ι → Type*} [∀ i, Field (F' i)] [∀ i, Algebra 𝕂 (F' i)]
  [∀ i, HasPrincipalDivisors 𝕂 (F' i)]

/-- A word in correspondences acting on the first-kind differentials. The word order is
reversed, because taking transposes is an anti-homomorphism. -/
def correspondenceActionFirstKind [IsAlgClosed 𝕂] [CharZero 𝕂] [IsCurveOver 𝕂 F]
    (hfg : IsFunctionField 𝕂 F)
    (C : ∀ i, Correspondence 𝕂 F (F' i)) (p : FreeAlgebra ℤ ι) : Module.End ℤ (FirstKind 𝕂 F) :=
  MulOpposite.unop ((FreeAlgebra.lift ℤ fun i =>
    MulOpposite.op (((C i).onFirstKind hfg).restrictScalars ℤ : Module.End ℤ (FirstKind 𝕂 F))) p)

/-- The same word acting on `Pic⁰`, in the pin's direct word order. Only the differential
action is reversed, because transposition is the anti-homomorphism. -/
def correspondenceActionPic0 (C : ∀ i, Correspondence 𝕂 F (F' i))
    (p : FreeAlgebra ℤ ι) : Module.End ℤ (Pic0 𝕂 F) :=
  FreeAlgebra.lift ℤ (fun i => (C i).onPic0) p

/-- **(C) Cotangent faithfulness.** A word in correspondences that kills every first-kind
differential kills `Pic⁰`: on a torus an endomorphism is determined by its action on the
cotangent space, and the two actions above are transposes. The hypotheses are the pin's: an
algebraically closed field of characteristic zero, `F` a curve over it of the transcendental
type, and the correspondences' finiteness and norm data. Without them `Pic⁰` is not a torus and
the statement has no content. -/
theorem correspondenceAction_eq_zero_of_firstKind_action_eq_zero
    [IsAlgClosed 𝕂] [CharZero 𝕂] [IsCurveOver 𝕂 F]
    (hfg : IsFunctionField 𝕂 F)
    (C : ∀ i, Correspondence 𝕂 F (F' i)) (p : FreeAlgebra ℤ ι)
    (h : correspondenceActionFirstKind hfg C p = 0) :
    correspondenceActionPic0 C p = 0 := sorry

end FreeAlgebra

/-! ## 6. The modular instance

At `X_H(M)` the period datum is concrete: the carrier is the weight-two cusp forms, the
lattice is the `ℤ`-span of the segment periods `∫_I^{γI} f`, and the criterion is Abel's
theorem for a modular curve. The `ℍ` engine proves it by a third-kind form on `ℍ` with a
character, exponentiation, and a cusp form whose periods are the inverse character;
`GAGA` transports the invariant function to the `q`-expansion field.
-/

section Modular

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The complex function field of `X_H(M)`. -/
abbrev XH : Type := ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))

/-- The weight-two cusp forms on `Γ_H(M)`. -/
abbrev SH : Type := CuspForm (CohCarrier.GammaH M H) 2

/-- **The modular period lattice**: the `ℤ`-span of the segment periods of the deck group.
Ported as `ModularCurve.periodLatticeOf`. -/
abbrev ΛH : Submodule ℤ (Module.Dual ℂ (SH M H)) :=
  ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)

variable {M H}

/-- **The `ℍ` engine, step 1: a third-kind form for the divisor upstairs.** A weight-two form on
`ℍ`, `Γ_H(M)`-invariant, with exponential decay at every cusp, and at each `τ` a simple pole whose
residue is the pushed-forward coefficient `e_τ · c̃(pt τ)` — a pole only where that coefficient is
nonzero. This is the pin's
`ComplexPlaceDictionaryOf.exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH`, unported. -/
theorem exists_slashInvariant_residue_eq
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ u : UpperHalfPlane → ℂ,
      (∀ γ ∈ CohCarrier.GammaH M H, u ∣[(2 : ℤ)] γ = u) ∧
      (∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        Asymptotics.IsBigO UpperHalfPlane.atImInfty
          (u ∣[(2 : ℤ)] σ) fun τ : UpperHalfPlane => Real.exp (-δ * τ.im)) ∧
      ∀ τ : UpperHalfPlane, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        (∀ᶠ z in 𝓝[≠] (τ : ℂ), u (UpperHalfPlane.ofComplex z) =
          (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : ℂ) / (z - τ) + g z) ∧
        ((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) = 0 → u τ = g τ) := sorry

/-- **The `ℍ` engine, step 2: exponentiation.** A weight-two invariant form with integral
residues and cusp decay exponentiates to a meromorphic function with the prescribed orders, nonzero
finite limits at every cusp, and a multiplier `χ : Γ_H(M) → ℂ`. This is where the character of the
engine comes from — the form itself is invariant. The pin's
`ComplexPlaceDictionaryOf.exists_meromorphic_mul_eq_of_thirdKind`, unported. -/
theorem exists_meromorphic_mul_eq_of_thirdKind
    (m : UpperHalfPlane → ℤ) (u : UpperHalfPlane → ℂ)
    (hΓ : ∀ γ ∈ CohCarrier.GammaH M H, u ∣[(2 : ℤ)] γ = u)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
      Asymptotics.IsBigO UpperHalfPlane.atImInfty
        (u ∣[(2 : ℤ)] σ) fun τ : UpperHalfPlane => Real.exp (-δ * τ.im))
    (hres : ∀ τ : UpperHalfPlane, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      (∀ᶠ z in 𝓝[≠] (τ : ℂ), u (UpperHalfPlane.ofComplex z) = (m τ : ℂ) / (z - τ) + g z) ∧
      (m τ = 0 → u τ = g τ)) :
    ∃ (F : UpperHalfPlane → ℂ) (χ : CohCarrier.GammaH M H → ℂ),
      (∀ τ : UpperHalfPlane, MeromorphicAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : CohCarrier.GammaH M H) (τ : UpperHalfPlane),
        F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun w : UpperHalfPlane => F (σ • w)) UpperHalfPlane.atImInfty (𝓝 L)) ∧
      ∀ τ : UpperHalfPlane,
        meromorphicOrderAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ) =
          (m τ : WithTop ℤ) := sorry

/-- **The `ℍ` engine, step 3: the multiplier is a period exponential.** If the period functional
of the divisor upstairs is a lattice element, the multiplier of step 2 is killed by a cusp form:
`χ(γ) · exp(period_γ f) = 1`. The hypothesis is the form of step 2 (`F`, `χ`, its orders), so the
statement is about the multiplier that actually arises, not about an arbitrary character. The pin's
`…exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH`, unported. -/
theorem exists_cuspForm_mul_exp_periodOf_eq_one
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H)
    (F : UpperHalfPlane → ℂ) (χ : CohCarrier.GammaH M H → ℂ)
    (hF : ∀ τ : UpperHalfPlane, MeromorphicAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : CohCarrier.GammaH M H) (τ : UpperHalfPlane),
      F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun w : UpperHalfPlane => F (σ • w)) UpperHalfPlane.atImInfty (𝓝 L))
    (hord : ∀ τ : UpperHalfPlane,
      meromorphicOrderAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ) =
        (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) :
    ∃ f : SH M H, ∀ γ : CohCarrier.GammaH M H,
      χ γ * Complex.exp (ModularCurve.periodOf (CohCarrier.GammaH M H) γ f) = 1 := sorry

/-- **GAGA for `X_H(M)`.** A `Γ_H(M)`-invariant meromorphic function on `ℍ` with finite
nonzero limits at the cusps is the realization of an element of the `q`-expansion field. -/
theorem exists_realizeOf_eventuallyEq_of_meromorphic (u : UpperHalfPlane → ℂ)
    (hu : ∀ τ : UpperHalfPlane, MeromorphicAt (fun z : ℂ => u (UpperHalfPlane.ofComplex z)) (τ : ℂ))
    (hinv : ∀ (γ : CohCarrier.GammaH M H) (τ : UpperHalfPlane),
      u ((γ : SL(2, ℤ)) • τ) = u τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun w : UpperHalfPlane => u (σ • w)) UpperHalfPlane.atImInfty (𝓝 L)) :
    ∃ x : XH M H, ∀ τ : UpperHalfPlane,
      u =ᶠ[𝓝[≠] τ]
        (fun w : UpperHalfPlane => ModularCurve.realizeOf (CohCarrier.GammaH M H)
          (x : LaurentSeries ℂ) w) := sorry

/-- **The criterion at `X_H(M)`, forward.** -/
theorem abelJacobi_mem_periodLatticeOf_of_isPrincipal
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hc : Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H := sorry

/-- **The criterion at `X_H(M)`, converse** — Abel's theorem for a modular curve. -/
theorem isPrincipal_of_periodAlongOf_mem_periodLatticeOf
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := sorry

/-- **Surjectivity at `X_H(M)`**: the segment periods span the dual, so every functional on
the cusp forms is an Abel–Jacobi value modulo the lattice. This is the ported spanning
statement `ModularCurve.addSubgroupClosure_range_periodAlongOf_eq_top`. -/
theorem exists_periodAlongOf_sub_mem_periodLatticeOf
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (u : Module.Dual ℂ (SH M H)) :
    ∃ c : UpperHalfPlane →₀ ℤ,
      Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 ∧
      (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
        UpperHalfPlane.I τ) - u ∈ ΛH M H := sorry

/-- **(M) The modular uniformization.** `Pic⁰(X_H) ≅ S₂(Γ_H)*/Λ_Γ`. -/
theorem nonempty_pic0_equiv_quotient_periodLatticeOf :
    Nonempty (Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) := sorry

/-- **(M), Hecke equivariance for `T_ℓ`, of a specified map.** This is a property of the
canonical Abel–Jacobi map, not a theorem about an arbitrary additive equivalence. -/
def heckeEquivariant_periodLatticeOf (v : Pic0 ℂ (XH M H) →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (z : Pic0 ℂ (XH M H)) (u : Module.Dual ℂ (SH M H)),
    v z = Submodule.Quotient.mk u →
      v ((haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        ModularCurve.heckeOperatorHAlong ℂ M H ℓ) z) =
        Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap u)

/-- **(M), Hecke equivariance for `U_q`, of a specified map.** -/
def heckeEquivariant_of_dvd (v : Pic0 ℂ (XH M H) →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (q : ℕ) (hq : q.Prime), q ∣ M →
    ∀ (z : Pic0 ℂ (XH M H)) (u : Module.Dual ℂ (SH M H)),
      v z = Submodule.Quotient.mk u →
        v ((haveI : NeZero q := ⟨hq.ne_zero⟩;
          ModularCurve.heckeOperatorHAlong ℂ M H q) z) =
          Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap u)

/-- **(M), the complex diamond clause.** Every `ℂ`-automorphism with the diamond's
`q`-expansion law is carried to the transposed diamond operator. -/
def diamondEquivariant_periodLatticeOf (v : Pic0 ℂ (XH M H) →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (d : (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H),
    (∀ (k : ℤ) (f g : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
      (pf pg : PowerSeries ℤ) (hf : ModularCurve.IsIntegralQExp f pf)
      (hg : ModularCurve.IsIntegralQExp g pg) (hg0 : ModularCurve.intSeriesC ℚ pg ≠ 0)
      (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
        ((γ 0 0 : ℤ) : ZMod M) = (d : ZMod M) →
        ((σ ⟨ModularCurve.coeffEmb ℂ (ModularCurve.intSeriesC ℚ pf /
              ModularCurve.intSeriesC ℚ pg),
            ModularCurve.coeffEmb_mem_laurentBaseChange ℂ
              (ModularCurve.div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ : XH M H) :
            LaurentSeries ℂ) *
          HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1
            (⇑g ∣[k] (γ : GL (Fin 2) ℝ))) =
        HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1
          (⇑f ∣[k] (γ : GL (Fin 2) ℝ)))) →
    ∀ (z : Pic0 ℂ (XH M H)) (u : Module.Dual ℂ (SH M H)),
      v z = Submodule.Quotient.mk u →
        v (AlgebraicCurve.SemilinearAut.ofAlgAut σ • z) =
          Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap u)

/-- **(M), conjugation equivariance of a specified map at `ℂ`.** -/
def complexConjEquivariant (v : Pic0 ℂ (XH M H) →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (z : Pic0 ℂ (XH M H)) (u u' : Module.Dual ℂ (SH M H)),
    (∀ f g : SH M H,
      (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
        u' g = -starRingEnd ℂ (u f)) →
    v z = Submodule.Quotient.mk u →
      v (complexConjAlgEquiv • z) = Submodule.Quotient.mk u'

/-- **Stability of the lattice under the conjugation pairing.** If `u` is a period and
`u'` is the `J`-conjugate of `u` — the transpose of `f ↦ conj (f ∘ J)` — then `u'` is a
period. This is the fourth of the pin's stability hypotheses, and the only one the port
does not have. -/
theorem mem_periodLatticeOf_of_forall_eq_neg_conj (u u' : Module.Dual ℂ (SH M H))
    (hconj : ∀ f g : SH M H,
      (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
        u' g = -starRingEnd ℂ (u f))
    (hu : u ∈ ΛH M H) : u' ∈ ΛH M H := sorry

/-- **(M), the complete complex mouth.** One additive bijection carries all four operator
clauses. Splitting the clauses into definitions does not quantify their proofs over arbitrary
bijections. -/
theorem exists_equivariant_pic0_quotient_periodLatticeOf
    (hinC : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.HeckeInputsHAlong ℂ M H ℓ) :
    ∃ v : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H),
      Function.Bijective v ∧ heckeEquivariant_periodLatticeOf v ∧
        heckeEquivariant_of_dvd v ∧ diamondEquivariant_periodLatticeOf v ∧
        complexConjEquivariant v := sorry

/-- The pin's injectivity row, including the operator compatibilities promised by its name. -/
theorem exists_injective_addMonoidHom_pic0_quotient_periodLatticeOf
    (hinC : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.HeckeInputsHAlong ℂ M H ℓ) :
    ∃ v : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H),
      Function.Injective v ∧ heckeEquivariant_periodLatticeOf v ∧
        heckeEquivariant_of_dvd v ∧ diamondEquivariant_periodLatticeOf v ∧
        complexConjEquivariant v := sorry

/-! ### The arithmetic model over `ℚ̄`

The pin's rows that carry the operators to the Tate module are stated over `ℚ̄`, on
`J_H(M) = Pic⁰(ℚ̄, ℚ̄·F₀)`. Their operators are the port's: `diamondHBar` for the diamond,
the Galois action of `complexConjugation` for the conjugation. The **A–J** content of
those clauses is `abelJacobi_correspondence` of §5 together with the identification of each
correspondence's action on cusp forms. Only the existence of the diamond automorphism is outside
A–J; the port supplies it through `ModularCurve/XH/Inputs.lean`, whose import is added here.
-/

section ArithmeticModel

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- Hecke equivariance at `ℚ̄`, `T_ℓ`, of a specified map. -/
def heckeEquivariant_JH {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (u : ModularCurve.JH M H →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (x : ModularCurve.JH M H) (φ : Module.Dual ℂ (SH M H)),
    u x = Submodule.Quotient.mk φ →
      u ((haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M H ℓ) x) =
        Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)

/-- Hecke equivariance at `ℚ̄`, `U_q`, of a specified map. -/
def heckeEquivariant_JH_of_dvd {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (u : ModularCurve.JH M H →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (q : ℕ) (hq : q.Prime), q ∣ M →
    ∀ (x : ModularCurve.JH M H) (φ : Module.Dual ℂ (SH M H)),
      u x = Submodule.Quotient.mk φ →
        u ((haveI : NeZero q := ⟨hq.ne_zero⟩;
          ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M H q) x) =
          Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap φ)

/-- **Diamond equivariance** of a specified map. -/
def diamondEquivariant_JH {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (u : ModularCurve.JH M H →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (d : (ZMod M)ˣ) (x : ModularCurve.JH M H) (φ : Module.Dual ℂ (SH M H)),
    u x = Submodule.Quotient.mk φ →
      u (ModularCurve.diamondHBar M H d x) =
        Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap φ)

/-- **Conjugation equivariance** of a specified map. -/
def complexConjEquivariant_JH {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (u : ModularCurve.JH M H →+
    (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) : Prop :=
  ∀ (x : ModularCurve.JH M H) (φ φ' : Module.Dual ℂ (SH M H)),
    (∀ f g : SH M H,
      (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
        φ' g = -starRingEnd ℂ (φ f)) →
    u x = Submodule.Quotient.mk φ →
      u (complexConjugation • x) = Submodule.Quotient.mk φ'

/-- **(M) over `ℚ̄`**: one injective additive map whose range contains every element of
finite additive order, with all four operator clauses. -/
theorem exists_injective_addMonoidHom_JH_quotient_periodLattice
    (hin : ModularCurve.HeckeDiamondInputsHAll M H) :
    ∃ u : ModularCurve.JH M H →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H),
      Function.Injective u ∧
        (∀ y : Module.Dual ℂ (SH M H) ⧸ ΛH M H, IsOfFinAddOrder y → y ∈ u.range) ∧
        heckeEquivariant_JH u ∧ heckeEquivariant_JH_of_dvd u ∧
        diamondEquivariant_JH u ∧ complexConjEquivariant_JH u := sorry

variable {M H}

/-- **The Hecke-equivariant Tate identification at `ℚ̄`.** The operator clause is stated in
the pin's period-functional coordinates, so it says precisely how `tateGenOpH` acts on the
lattice side rather than merely asserting that some linear equivalence exists. -/
theorem exists_heckeEquivariant_tateModule_tensor_periodLattice_JH
    (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
    (hin : ModularCurve.HeckeDiamondInputsHAll M H) :
    ∃ e : TateModule p (ModularCurve.JH M H) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] ΛH M H),
      ∀ (g : CohCarrier.Gen M S) (ψ : CohCarrier.H1 M H ℤ_[p]),
        ψ ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p] →
        ∀ (χ χ' : ΛH M H →ₗ[ℤ] ℤ_[p]),
          (∀ δ : CohCarrier.GammaH M H,
            χ ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              ψ (Additive.ofMul δ)) →
          (∀ δ : CohCarrier.GammaH M H,
            χ' ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              CohCarrier.opFamily M H S ℤ_[p] g ψ (Additive.ofMul δ)) →
          ∀ x : TateModule p (ModularCurve.JH M H),
            χ'.liftBaseChange ℤ_[p] (e x) =
              χ.liftBaseChange ℤ_[p] (e (ModularCurve.tateGenOpH M H S p g x)) := sorry

/-- The same identification, with the complex-conjugation clause as well. -/
theorem exists_heckeEquivariant_tateModule_tensor_periodLattice_JH_charInvolution
    (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
    (hin : ModularCurve.HeckeDiamondInputsHAll M H) :
    ∃ e : TateModule p (ModularCurve.JH M H) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] ΛH M H),
      (∀ (g : CohCarrier.Gen M S) (ψ : CohCarrier.H1 M H ℤ_[p]),
        ψ ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p] →
        ∀ (χ χ' : ΛH M H →ₗ[ℤ] ℤ_[p]),
          (∀ δ : CohCarrier.GammaH M H,
            χ ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              ψ (Additive.ofMul δ)) →
          (∀ δ : CohCarrier.GammaH M H,
            χ' ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              CohCarrier.opFamily M H S ℤ_[p] g ψ (Additive.ofMul δ)) →
          ∀ x : TateModule p (ModularCurve.JH M H),
            χ'.liftBaseChange ℤ_[p] (e x) =
              χ.liftBaseChange ℤ_[p] (e (ModularCurve.tateGenOpH M H S p g x))) ∧
      (∀ (ψ : CohCarrier.H1 M H ℤ_[p]),
        ψ ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M H) ℤ_[p] →
        ∀ (χ χ' : ΛH M H →ₗ[ℤ] ℤ_[p]),
          (∀ δ : CohCarrier.GammaH M H,
            χ ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              ψ (Additive.ofMul δ)) →
          (∀ δ : CohCarrier.GammaH M H,
            χ' ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) δ,
              ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M H) δ⟩ =
              CohCarrier.charInvolution M H ℤ_[p] ℤ_[p] ψ (Additive.ofMul δ)) →
          ∀ x : TateModule p (ModularCurve.JH M H),
            χ'.liftBaseChange ℤ_[p] (e x) =
              χ.liftBaseChange ℤ_[p]
                (e (ModularCurve.JH.tateGaloisRep M H p complexConjugation x))) := sorry

end ArithmeticModel

/-- **Torsion finiteness at `X_H(M)`** — the pin's `finite_torsion_*` node. -/
theorem finite_torsion_xH (n : ℕ) (hn : n ≠ 0) :
    Finite {c : Pic0 ℂ (XH M H) // n • c = 0} := sorry

/-- **The torsion order at `X_H(M)`**, with `2g` read as `2 dim S₂`: no genus. -/
theorem natCard_torsion_xH (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Pic0.torsion ℂ (XH M H) n) = n ^ (2 * Module.finrank ℂ (SH M H)) := sorry

end Modular

/-! ## 7. The bridge between the two instances

The cusp forms of `Γ_H(M)` are the first-kind differentials of `X_H(M)`, and the
dictionary carries projected segments to path integrals modulo periods. The modular period
lattice and the Abel–Jacobi map are therefore identified with their curve counterparts. Two
presentations of one object, not two objects.
-/

section Bridge

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable [TopologicalSpace (Place ℂ (XH M H))] [ChartedSpace ℂ (Place ℂ (XH M H))]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ (XH M H))] [CompactSpace (Place ℂ (XH M H))]
  [T2Space (Place ℂ (XH M H))] [ConnectedSpace (Place ℂ (XH M H))]
  [HasCurveCharts (XH M H)] [CurveData (XH M H)]

/-- **Segment compatibility of the differential dictionary.** Every projected segment has
its path integral carried to the modular segment integral, modulo periods. Requiring this for
paths, not merely equality of the two lattices, is what determines the Abel–Jacobi map. -/
def SegmentCompatible {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    [TopologicalSpace (Place ℂ (XH M H))] [ChartedSpace ℂ (Place ℂ (XH M H))]
    [CurveData (XH M H)]
    (Φ : SH M H ≃ₗ[ℂ] FirstKind ℂ (XH M H))
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H)) : Prop :=
  ∀ (τ₀ τ₁ : UpperHalfPlane) (γ : Path (D.pt τ₀) (D.pt τ₁)),
    ∃ l ∈ ΛH M H, ∀ f : SH M H,
      pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) γ =
        ModularCurve.periodAlongOf (CohCarrier.GammaH M H) τ₀ τ₁ f + l f

/-- **The bridge.** There is a differential dictionary with the segment-equals-loop
identity. Its consequences are equality of the period lattices and identification of the
Abel–Jacobi maps; lattice equality alone is not a sufficient bridge hypothesis. -/
theorem exists_segmentCompatible_dual_map_periodLattice_eq
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H)) :
    ∃ Φ : SH M H ≃ₗ[ℂ] FirstKind ℂ (XH M H), SegmentCompatible Φ D ∧
      Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ) (periodLattice (XH M H)) =
        ΛH M H := sorry

/-- **The bridge, at the level of the maps.** For a segment-compatible dictionary, the
curve's Abel–Jacobi value of the divisor `Σ τ ↦ c τ` upstairs is the segment functional
`Σ c τ • per(I, τ)`, modulo a period. -/
theorem abelJacobi_mapDomain_eq
    (Φ : SH M H ≃ₗ[ℂ] FirstKind ℂ (XH M H))
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hΦ : SegmentCompatible Φ D)
    (c : UpperHalfPlane →₀ ℤ) :
    ∃ l ∈ ΛH M H, ∀ f : SH M H,
      (abelJacobi (D.pt UpperHalfPlane.I)
          (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) (Φ f) =
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
          UpperHalfPlane.I τ) f + l f := sorry

end Bridge

/-! ## 8. The consumers

The statements of the pin's rows, at the generality at which the pin states them: over an
algebraically closed field of characteristic zero, and over `ℂ` where the row is the
complex twin. The proofs go through the complex case and constant-field descent, which is
ported; the interface they consume is §2–§7.
-/

section Consumers

variable (K : Type) (F : Type) [Field K] [Field F] [Algebra K F]

/-- The pin's `AbelJacobiCard`: the `pⁿ`-torsion of `Pic⁰` has order `p ^ (2 g n)`. -/
def AbelJacobiCard (p g : ℕ) : Prop :=
  ∀ n : ℕ, Nat.card (Pic0.torsion K F (p ^ n)) = p ^ (2 * g * n)

section CharacteristicZero
variable [IsAlgClosed K] [CharZero K] [IsCurveOver K F]

/-- **The torsion-order hub.** `#Pic⁰[pⁿ] = p ^ (2 g n)` at an arbitrary curve. -/
theorem abelJacobiCard_of_uniformization (hfg : IsFunctionField K F)
    [HasCanonicalDivisor (K := K) (F := F)] (p : ℕ) [Fact p.Prime] :
    AbelJacobiCard K F p (genus K F) := sorry

/-- **Divisibility, in the pin's `ord` form.** The class of `P - Q` is `n`-times a class. -/
theorem exists_natCast_dvd_ord_of_uniformization (hfg : IsFunctionField K F)
    (n : ℕ) (hn : n ≠ 0) (P Q : Place K F) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F,
      (n : ℤ) ∣ v.ord f - (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F) v := sorry

/-- **Divisibility of `Pic⁰`.** -/
theorem exists_nsmul_eq_of_isAlgClosed (hfg : IsFunctionField K F)
    (n : ℕ) (hn : n ≠ 0) (x : Pic0 K F) :
    ∃ y : Pic0 K F, n • y = x := sorry

/-- **Finiteness of the torsion.** -/
theorem finite_torsion_of_uniformization (hfg : IsFunctionField K F) (n : ℕ) (hn : n ≠ 0) :
    Finite {c : Pic0 K F // n • c = 0} := sorry

/-- **The finite-free Tate module.** One statement, two instances (the pin's `J_H` and
`J₁` rows). -/
theorem moduleFinite_and_free_padicInt_tateModule (hfg : IsFunctionField K F)
    (p : ℕ) [Fact p.Prime] :
    Module.Finite ℤ_[p] (TateModule p (Pic0 K F)) ∧ Module.Free ℤ_[p] (TateModule p (Pic0 K F)) :=
  sorry

/-- **The divisorial Weil pairing**, in the pin's full consumer form: `μ_n`-valued,
biadditive, non-degenerate on both sides, compatible with change of level, semilinear for
`SemilinearAut`, adjoint for a correspondence and its transpose, and antisymmetric.
Divisibility supplies non-degeneracy and Weil reciprocity supplies the construction; the
functoriality clauses are part of the same consumer package. -/
theorem exists_weilPairing_of_divisible (hfg : IsFunctionField K F) :
    ∃ e : ℕ → Pic0 K F → Pic0 K F → K,
      (∀ (n : ℕ) (x y : Pic0 K F), 0 < n → (n : ℤ) • x = 0 → (n : ℤ) • y = 0 →
        e n x y ^ n = 1) ∧
      (∀ (n : ℕ) (x x' y : Pic0 K F), 0 < n → (n : ℤ) • x = 0 → (n : ℤ) • x' = 0 →
        (n : ℤ) • y = 0 → e n (x + x') y = e n x y * e n x' y) ∧
      (∀ (n : ℕ) (x y y' : Pic0 K F), 0 < n → (n : ℤ) • x = 0 → (n : ℤ) • y = 0 →
        (n : ℤ) • y' = 0 → e n x (y + y') = e n x y * e n x y') ∧
      (∀ (n : ℕ) (x : Pic0 K F), 0 < n → (n : ℤ) • x = 0 →
        (∀ y : Pic0 K F, (n : ℤ) • y = 0 → e n x y = 1) → x = 0) ∧
      (∀ (n : ℕ) (y : Pic0 K F), 0 < n → (n : ℤ) • y = 0 →
        (∀ x : Pic0 K F, (n : ℤ) • x = 0 → e n x y = 1) → y = 0) ∧
      (∀ (n m : ℕ) (x y : Pic0 K F), 0 < n → 0 < m →
        ((n * m : ℕ) : ℤ) • x = 0 → ((n * m : ℕ) : ℤ) • y = 0 →
        e n ((m : ℤ) • x) ((m : ℤ) • y) = e (n * m) x y ^ m) ∧
      (∀ (n : ℕ) (g : SemilinearAut K F) (x y : Pic0 K F), 0 < n →
        (n : ℤ) • x = 0 → (n : ℤ) • y = 0 →
        e n (g • x) (g • y) = SemilinearAut.baseAut g (e n x y)) ∧
      (∀ (F' : Type*) [Field F'] [Algebra K F'] [HasPrincipalDivisors K F']
        (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
        (hFIφ : FundamentalIdentityAlong K φ hφ) (hfinψ : FiniteAlong K ψ)
        (hNψ : NormFormulaAlong K ψ hfinψ)
        (hFIψ : FundamentalIdentityAlong K ψ hψ) (hfinφ : FiniteAlong K φ)
        (hNφ : NormFormulaAlong K φ hfinφ)
        (n : ℕ) (x y : Pic0 K F), 0 < n → (n : ℤ) • x = 0 → (n : ℤ) • y = 0 →
        e n (Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ x) y =
          e n x (Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ y)) ∧
      (∀ (n : ℕ) (x y : Pic0 K F), 0 < n → (n : ℤ) • x = 0 → (n : ℤ) • y = 0 →
        e n x y * e n y x = 1) := sorry

end CharacteristicZero

section ComplexTwin

variable (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]

/-- **Divisibility, the complex twin** of the pin's row: the `ord` form at `ℂ`. -/
theorem exists_natCast_dvd_ord_complex_of_uniformization (hfg : IsFunctionField ℂ F)
    (n : ℕ) (hn : n ≠ 0) (P Q : Place ℂ F) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place ℂ F,
      (n : ℤ) ∣ v.ord f - (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor ℂ F) v := sorry

/-- **The `p`-torsion count at `ℂ`**: the complex twin of the hub. -/
theorem natCard_torsion_prime_of_uniformization (hfg : IsFunctionField ℂ F)
    [HasCanonicalDivisor (K := ℂ) (F := F)] (p : ℕ) (hp : p.Prime) :
    Nat.card (Pic0.torsion ℂ F p) = p ^ (2 * genus ℂ F) := sorry

end ComplexTwin

end Consumers

end AbelJacobi

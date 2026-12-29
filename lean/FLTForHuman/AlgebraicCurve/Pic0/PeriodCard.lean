/-
# The uniformization at `ℂ`, in coordinates, with the rank of its lattice

The Jacobian of a curve over `ℂ` is a complex torus: the degree-zero divisor classes are the
functionals on the first-kind differentials modulo the period lattice, and the lattice is full of
rank `2g`.  Presented in the coordinates of a basis of the first-kind differentials, that is a
lattice in `Fin g → ℂ` of rank `2 * g`, together with an additive equivalence from `Pic⁰`.

**The route.**  The basis-free uniformization `nonempty_pic0_equiv_quotient_periodLattice` gives the
equivalence and the lattice; `periodLattice_free`, `periodLattice_finite` and
`periodLattice_finrank` give the three `ℤ`-module clauses; and the coordinate change transports all
four along the `ℂ`-linear equivalence `Dual ℂ V ≃ₗ[ℂ] (Fin g → ℂ)` induced by a basis.  Transport
along a linear equivalence preserves freeness, finiteness, the rank and the quotient, so nothing is
re-proved: the content is the basis-free row plus the identification of the genus with the complex
dimension of the first-kind differentials.

Wire: `spec/check_port.py` diffs every public declaration of this module against the pin files
named by the `spec-pin:` lines below.

spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_complex.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_complex.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_genus_complex.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_genus_complex.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_genus.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_genus.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeRank
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Uniformization
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
public import FLTForHuman.AlgebraicCurve.Genus.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldDescent
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldExtensionExists
public import FLTForHuman.LinearAlgebra.TorsionQuotientCard
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve.Pic0

open scoped Manifold ContDiff

/-- **The uniformization at `ℂ` in coordinates.**  There is a free finite-rank `ℤ`-lattice `L` in
`Fin g → ℂ` of rank `2 * g` whose quotient is `Pic⁰`. -/
theorem exists_addEquiv_quotient_submodule_complex
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)] :
    ∃ (L : Submodule ℤ (Fin (genus ℂ F) → ℂ)),
      Module.Free ℤ L ∧ Module.Finite ℤ L ∧
      Module.finrank ℤ L = 2 * genus ℂ F ∧
      Nonempty (Pic0 ℂ F ≃+ (Fin (genus ℂ F) → ℂ) ⧸ L) := by
  classical
  have hff : IsFunctionField ℂ F := ⟨hfg⟩
  obtain ⟨-, hrk⟩ := finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := F)
  have hfree : Module.Free ℤ (periodLattice F) := periodLattice_free
  have hfin : Module.Finite ℤ (periodLattice F) := periodLattice_finite
  have hrank : Module.finrank ℤ (periodLattice F) = 2 * genus ℂ F := periodLattice_finrank
  let b : Module.Basis (Fin (genus ℂ F)) ℂ (FirstKind F) :=
    Module.finBasisOfFinrankEq ℂ (FirstKind F) hrk
  let e : Module.Dual ℂ (FirstKind F) ≃ₗ[ℤ] (Fin (genus ℂ F) → ℂ) :=
    (b.dualBasis.equivFun).restrictScalars ℤ
  let f : Module.Dual ℂ (FirstKind F) →ₗ[ℤ] (Fin (genus ℂ F) → ℂ) := e
  let L : Submodule ℤ (Fin (genus ℂ F) → ℂ) := Submodule.map f (periodLattice F)
  have htrans : ↥(periodLattice F) ≃ₗ[ℤ] ↥L :=
    Submodule.equivMapOfInjective f e.injective (periodLattice F)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · exact Module.Free.of_equiv htrans
  · exact Module.Finite.equiv htrans
  · rw [← htrans.finrank_eq, hrank]
  · obtain ⟨φ⟩ := nonempty_pic0_equiv_quotient_periodLattice (F := F)
    refine ⟨φ.trans (QuotientAddGroup.congr (periodLattice F).toAddSubgroup L.toAddSubgroup
      (e : Module.Dual ℂ (FirstKind F) ≃+ (Fin (genus ℂ F) → ℂ)) ?_)⟩
    rfl

/-- **The order of the `p`-torsion at `ℂ`.**  The count of the torsion of the coordinate lattice
transfers along the uniformization: an additive equivalence matches the `p`-torsion subgroups, and
the torsion of a quotient by a lattice is `p ^ rank`. -/
theorem natCard_torsion_prime_eq_pow_genus_complex
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (Pic0.torsion ℂ F p) = p ^ (2 * genus ℂ F) := by
  obtain ⟨L, hLfree, hLfin, hLrank, ⟨e⟩⟩ := exists_addEquiv_quotient_submodule_complex F hfg
  have hfree : Module.Free ℤ L := hLfree
  have hfin : Module.Finite ℤ L := hLfin
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcount : Nat.card (Submodule.torsionBy ℤ ((Fin (genus ℂ F) → ℂ) ⧸ L) (p : ℤ))
      = p ^ (2 * genus ℂ F) := by
    rw [Submodule.natCard_torsionBy_quotient_eq_pow_finrank (K := ℂ) L p hp, hLrank]
  have htors : ∀ x : Pic0 ℂ F, (p : ℤ) • x = 0 ↔ (p : ℤ) • e x = 0 := by
    intro x
    constructor
    · intro h
      rw [← map_zsmul, h, map_zero]
    · intro h
      have := e.injective (a₁ := (p : ℤ) • x) (a₂ := 0)
      simp only [map_zsmul, map_zero] at this
      exact this h
  have hequiv : Nat.card (Pic0.torsion ℂ F p)
      = Nat.card (Submodule.torsionBy ℤ ((Fin (genus ℂ F) → ℂ) ⧸ L) (p : ℤ)) := by
    apply Nat.card_eq_of_bijective
      (f := fun x => ⟨e x.1, by
        have hx := x.2
        rw [Pic0.mem_torsion] at hx
        simpa [Submodule.mem_torsionBy_iff] using (htors x.1).mp hx⟩)
    constructor
    · intro a b hab
      ext
      exact e.injective (Subtype.ext_iff.mp hab)
    · intro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := e.surjective y
      refine ⟨⟨x, ?_⟩, ?_⟩
      · rw [Pic0.mem_torsion]
        exact (htors x).mpr (by simpa [Submodule.mem_torsionBy_iff, hx] using hy)
      · simp [hx]
  rw [hequiv, hcount]

/-- **The order of the `p`-torsion at an algebraically closed field of characteristic zero.**
The count descends to a finitely generated constant field and ascends from it to `ℂ`; both steps
preserve the torsion order and the genus. -/
theorem natCard_torsion_prime_eq_pow_genus (K F : Type*) [Field K] [Field F]
    [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (Pic0.torsion K F p) = p ^ (2 * genus K F) := by
  obtain ⟨K₀, F₀, _, _, _, _, _, _, _, _, _, _, _, _, _, hfg₀, hgen⟩ :=
    AlgebraicCurve.exists_constantFieldDescent K F hfg
  have hcz : CharZero K₀ := (algebraMap K₀ K).charZero
  obtain ⟨Fc, _, _, _, _, _, _, _, _, hfgc, hgenc⟩ :=
    AlgebraicCurve.exists_constantFieldExtension K₀ F₀ ℂ hfg₀
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 := AlgebraicCurve.Pic0.natCard_torsion_eq_of_constantFieldExtension
    K₀ F₀ K F hfg₀ hfg hgen p hp
  have h2 := AlgebraicCurve.genus_eq_of_constantFieldExtension_of_isAlgClosed
    K₀ F₀ K F hfg₀ hfg hgen
  have h3 := AlgebraicCurve.Pic0.natCard_torsion_eq_of_constantFieldExtension
    K₀ F₀ ℂ Fc hfg₀ hfgc hgenc p hp
  have h4 := AlgebraicCurve.genus_eq_of_constantFieldExtension_of_isAlgClosed
    K₀ F₀ ℂ Fc hfg₀ hfgc hgenc
  have h5 := natCard_torsion_prime_eq_pow_genus_complex Fc hfgc p
  rw [h1, h2, ← h3, ← h4, h5]

end AlgebraicCurve.Pic0

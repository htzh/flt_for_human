/-
The torsion of `Pic⁰` is finite over an algebraically closed field of characteristic zero.

**The statement.** For a curve `F/K` with `K` algebraically closed of characteristic zero and a
transcendental generator whose simple subextension has finite degree, the `n`-torsion of `Pic⁰`,
`{c // n • c = 0}` for `n ≠ 0`, is finite.

**The route.** The pin descends to a finitely generated constant field `K₀`, extends it to `ℂ`, and
*counts* the torsion at `ℂ` (`p ^ (2g)`). The count is not needed: finiteness at `ℂ` is what the
argument uses, and it follows from the criterion rows the port has. Over `ℂ` the Abel–Jacobi map
descends to the quotient `V*/Λ` by forward Abel `(C₀)` (`abelJacobi_divisorOf_mem_periodLattice`),
is injective by converse Abel `(C₁)` (`isPrincipal_of_mem_periodLattice`), and `Λ` is finitely
generated (`periodLattice_finite`). Hence `n • c = 0` puts the Abel–Jacobi value of a representative
into `(1/n)Λ`, and the `n`-torsion of `V*/Λ` is `(1/n)Λ ⧸ Λ ≅ Λ ⧸ nΛ`, finite because `Λ` is. The
two constant-field `natCard_torsion_eq_of_constantFieldExtension` equalities then carry finiteness
from `ℂ` to the consumer's `K`, and `Nat.finite_of_card_ne_zero` turns the nonvanishing of the order
into finiteness.

**What is used.** Only the landed rows: `(C₀)` (`AbelJacobi/ForwardAbel.lean`), `(C₁)`
(`AbelJacobi/ConverseAbel.lean`), `periodLattice_finite` (`AbelJacobi/PeriodLatticeFinite.lean`),
and the constant-field descent, extension and invariance of the torsion order
(`IsCurveOver/ConstantFieldDescent.lean`, `IsCurveOver/ConstantFieldExtensionExists.lean`,
`Genus/ConstantFieldExtension.lean`). No chart, no basis, no coordinate model, no count.

Wire: `spec/check_port.py` diffs every public declaration of this module against the pin files
named by the `spec-pin:` lines below.

spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_finite_torsion_of_isAlgClosed_of_charZero.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_finite_torsion_of_isAlgClosed_of_charZero.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ConverseAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ForwardAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeFinite
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Genus.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldDescent
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldExtensionExists
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace AlgebraicCurve

/-- The quotient of a finitely generated `ℤ`-module by `n` times itself is finite: the quotient map
is onto a finitely generated module, and every element of `L ⧸ nL` is killed by `n ≠ 0`. -/
private theorem finite_quotient_smul_top {M : Type*} [AddCommGroup M] [Module ℤ M]
    (L : Submodule ℤ M) [Module.Finite ℤ L] (n : ℕ) (hn : n ≠ 0) :
    Finite (L ⧸ ((n : ℤ) • (⊤ : Submodule ℤ L))) := by
  have hfin : Module.Finite ℤ (L ⧸ ((n : ℤ) • (⊤ : Submodule ℤ L))) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have htor : Module.IsTorsion ℤ (L ⧸ ((n : ℤ) • (⊤ : Submodule ℤ L))) := by
    intro x
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn)⟩, ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective ((n : ℤ) • (⊤ : Submodule ℤ L)) x
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul y (n : ℤ) ⊤ Submodule.mem_top
  exact @Module.finite_of_fg_torsion _ _ _ hfin htor

/-- **The torsion of a quotient by a finitely generated lattice is finite.**  A complex vector space
modulo a finitely generated `ℤ`-submodule has finite `n`-torsion for `n ≠ 0`: an element killed by
`n` is the class of a lattice vector divided by `n`, so the `n`-torsion is `(1/n)Λ ⧸ Λ ≅ Λ ⧸ nΛ`,
and the latter is finite. -/
-- own: the finiteness of the torsion of `V*/Λ`; it has no pin node
theorem finite_torsionBy_quotient {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Submodule ℤ M) [Module.Finite ℤ L] (n : ℕ) (hn : n ≠ 0) :
    Finite (Submodule.torsionBy ℤ (M ⧸ L) (n : ℤ)) := by
  classical
  have hfin : Finite (L ⧸ ((n : ℤ) • (⊤ : Submodule ℤ L))) := finite_quotient_smul_top L n hn
  let v : Submodule.torsionBy ℤ (M ⧸ L) (n : ℤ) → M := fun q =>
    (Submodule.Quotient.mk_surjective L (q : M ⧸ L)).choose
  have hv : ∀ q, Submodule.Quotient.mk (v q) = (q : M ⧸ L) := fun q =>
    (Submodule.Quotient.mk_surjective L (q : M ⧸ L)).choose_spec
  have hmem : ∀ q, (n : ℤ) • v q ∈ L := by
    intro q
    have h1 : Submodule.Quotient.mk ((n : ℤ) • v q) = (0 : M ⧸ L) := by
      rw [Submodule.Quotient.mk_smul, hv q]
      exact (Submodule.mem_torsionBy_iff _ _).mp q.2
    exact (Submodule.Quotient.mk_eq_zero (p := L)).mp h1
  let f : Submodule.torsionBy ℤ (M ⧸ L) (n : ℤ) → L ⧸ ((n : ℤ) • (⊤ : Submodule ℤ L)) :=
    fun q => Submodule.Quotient.mk ⟨(n : ℤ) • v q, hmem q⟩
  refine @Finite.of_injective _ _ hfin f ?_
  intro q q' h
  have hsub : (⟨(n : ℤ) • v q, hmem q⟩ : L) - ⟨(n : ℤ) • v q', hmem q'⟩ ∈
      ((n : ℤ) • (⊤ : Submodule ℤ L)) :=
    (Submodule.Quotient.eq ((n : ℤ) • (⊤ : Submodule ℤ L))).mp h
  obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hsub
  have hb' : (n : ℤ) • (b : M) = (n : ℤ) • v q - (n : ℤ) • v q' := by
    simpa using congrArg (Subtype.val) hb
  have hb'' : ((n : ℤ) : ℂ) • (b : M) = ((n : ℤ) : ℂ) • v q - ((n : ℤ) : ℂ) • v q' := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hb']
  have hzero : ((n : ℤ) : ℂ) • ((b : M) - (v q - v q')) = 0 := by
    rw [smul_sub, smul_sub, hb'']
    abel
  have hne : ((n : ℤ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hb0 : (b : M) - (v q - v q') = 0 := by
    rcases (smul_eq_zero.mp hzero) with h | h
    · exact absurd h hne
    · exact h
  have hdiff : v q - v q' ∈ L := by
    have h1 : v q - v q' = (b : M) := (sub_eq_zero.mp hb0).symm
    rw [h1]
    exact b.2
  have hq : (q : M ⧸ L) = (q' : M ⧸ L) := by
    rw [← hv q, ← hv q', Submodule.Quotient.eq]
    exact hdiff
  exact Subtype.ext hq

namespace Pic0

/-- **Finiteness of the torsion over `ℂ`.**  The Abel–Jacobi map descends to `V*/Λ` and is injective
by the two directions of Abel's theorem, so the `n`-torsion of `Pic⁰` sits inside the `n`-torsion
of `V*/Λ`, which is finite because the period lattice is finitely generated. -/
-- own: the finiteness of the torsion at `ℂ`, in place of the pin's count; it has no pin node
theorem finite_torsion_of_isFunctionField {F : Type*} [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] (n : ℕ) (hn : n ≠ 0) : Finite (Pic0.torsion ℂ F n) := by
  classical
  let P₀ : Place ℂ F := Classical.choice (inferInstance : Nonempty (Place ℂ F))
  let H : AddSubgroup (Divisor.degZero (K := ℂ) (F := F)) :=
    Divisor.principal.addSubgroupOf (Divisor.degZero (K := ℂ) (F := F))
  have hmem : ∀ E : Divisor.degZero (K := ℂ) (F := F),
      E ∈ H ↔ abelJacobi P₀ (E : Divisor ℂ F) ∈ periodLattice F := by
    intro E
    rw [AddSubgroup.mem_addSubgroupOf, Divisor.mem_principal]
    exact ⟨fun ⟨f, hf, hE⟩ => by
        have hEq : (E : Divisor ℂ F) = divisorOf f hf := by
          ext v
          rw [divisorOf_apply, hE v]
        rw [hEq]
        exact abelJacobi_divisorOf_mem_periodLattice P₀ f hf,
      fun h => isPrincipal_of_mem_periodLattice P₀ (E : Divisor ℂ F) E.2 h⟩
  let ψ : Pic0 ℂ F →+ (Module.Dual ℂ (FirstKind F) ⧸ periodLattice F) :=
    QuotientAddGroup.lift H ((Submodule.mkQ (periodLattice F)).toAddMonoidHom.comp
      ((abelJacobi P₀).comp (Divisor.degZero (K := ℂ) (F := F)).subtype))
      (fun E hE => (Submodule.Quotient.mk_eq_zero (p := periodLattice F)).mpr ((hmem E).mp hE))
  have hψ : ∀ E : Divisor.degZero (K := ℂ) (F := F),
      ψ (Pic0.mk E) = Submodule.Quotient.mk (abelJacobi P₀ (E : Divisor ℂ F)) := fun E =>
    QuotientAddGroup.lift_mk H _ E
  have hzero : ∀ z : Pic0 ℂ F, ψ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
    have h1 : abelJacobi P₀ (E : Divisor ℂ F) ∈ periodLattice F :=
      (Submodule.Quotient.mk_eq_zero (p := periodLattice F)).mp (by rw [← hψ E]; exact hz)
    have h2 : E ∈ H := (hmem E).mpr h1
    rw [show Pic0.mk E = QuotientAddGroup.mk E from rfl, QuotientAddGroup.eq_zero_iff]
    exact h2
  have hinj : Function.Injective ψ := by
    intro z w hzw
    have hsub : z - w = 0 := hzero _ (by rw [map_sub, hzw, sub_self])
    exact sub_eq_zero.mp hsub
  exact @Finite.of_injective _ _
    (@finite_torsionBy_quotient (Module.Dual ℂ (FirstKind F)) _ _ (periodLattice F)
      (periodLattice_finite (F := F)) n hn)
    (fun c => ⟨ψ c.1, by
      rw [Submodule.mem_torsionBy_iff, ← map_zsmul, Pic0.mem_torsion.mp c.2, map_zero]⟩)
    (fun c c' hcc' => Subtype.ext (hinj (congrArg Subtype.val hcc')))

/-- **The class-level form of the consumer's kernel.**  A class is killed by the `ℕ`-action of `n`
exactly when it lies in the `n`-torsion subgroup the `ℤ`-action defines, so the two finiteness
statements agree. -/
-- own: the pin's `subtypeEquivTorsion`, read as a finiteness transfer
theorem finite_subtype_of_finite_torsion {K F : Type*} [Field K] [Field F] [Algebra K F]
    (n : ℕ) (h : Finite (Pic0.torsion K F n)) : Finite {c : Pic0 K F // n • c = 0} := by
  have := h
  exact Finite.of_equiv _ (Equiv.subtypeEquivRight (p := fun c => n • c = 0)
    (q := fun c => c ∈ Pic0.torsion K F n) fun c => by rw [Pic0.mem_torsion, natCast_zsmul]).symm

/-- **The torsion of `Pic⁰` is finite** over an algebraically closed field of characteristic zero:
descend to a finitely generated constant field, extend to `ℂ`, where the torsion is finite by the
criterion, and transport finiteness back along the constant-field invariance of the torsion order. -/
theorem finite_torsion_of_isAlgClosed_of_charZero
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] (n : ℕ) (hn : n ≠ 0) :
    Finite {c : Pic0 K F // n • c = 0} := by
  obtain ⟨x, hx, hfd⟩ := id hfg
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  obtain ⟨K₀, F₀, _, _, _, _, _, _, _, _, _, _, _, _, _, hfg₀, hgen⟩ :=
    exists_constantFieldDescent K F hfg
  have : CharZero K₀ := (algebraMap K₀ K).charZero
  obtain ⟨Fc, _, _, _, _, _, _, _, _, hfgc, hgenc⟩ :=
    exists_constantFieldExtension K₀ F₀ ℂ hfg₀
  have : IsFunctionField ℂ Fc := ⟨hfgc⟩
  have hK := Pic0.natCard_torsion_eq_of_constantFieldExtension K₀ F₀ K F hfg₀ hfg hgen n hn
  have hC := Pic0.natCard_torsion_eq_of_constantFieldExtension K₀ F₀ ℂ Fc hfg₀ hfgc hgenc n hn
  have hne : Nat.card (Pic0.torsion K F n) ≠ 0 := by
    rw [hK, ← hC]
    exact Nat.card_ne_zero.mpr ⟨⟨0, Submodule.zero_mem _⟩,
      finite_torsion_of_isFunctionField (F := Fc) n hn⟩
  exact finite_subtype_of_finite_torsion n (Nat.finite_of_card_ne_zero hne)

end Pic0

end AlgebraicCurve

/-
The uniformization of `Pic⁰`: the group of degree-zero divisor classes is the dual of the space of
first-kind differentials modulo the period lattice.

The theorem below is an assembly over the three rows of the criterion, and adds no mathematics of its
own.  The forward direction, `abelJacobi_divisorOf_mem_periodLattice`, says that the divisor of a
function has a period for its Abel–Jacobi value; therefore the Abel–Jacobi map of a chosen base point
vanishes on principal divisors of degree zero and descends to the quotient
`Pic⁰ = degZero ⧸ principal`.  The converse direction, `isPrincipal_of_mem_periodLattice`, says that
a degree-zero divisor whose value is a period is principal; therefore the descended map has a trivial
kernel, i.e. it is injective.  Jacobi inversion,
`exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`, says that every functional is the value
of a degree-zero divisor up to a period; therefore the descended map is surjective.  An additive
equivalence between `Pic⁰` and `V*/Λ` is a bijective additive map, and `AddEquiv.ofBijective`
packages it.

The base point of the Abel–Jacobi map is fixed by one choice from the nonemptiness of the place
space, which is an instance of the curve datum `IsFunctionField ℂ F`.  The statement asserts only
that an equivalence exists, so the choice does not enter it: every base point gives a proof of the
same row.  That the descended equivalence itself is independent of the base point is a separate
question and is not used here.

The class-level form of the construction is `abelJacobiClass`, with
`abelJacobiClass_eq_zero_iff` recording that its kernel is exactly the principal divisors; that is the
pair of rows `(C₀)` and `(C₁)` read one level down, on the quotient rather than on its elements.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ConverseAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ForwardAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.JacobiInversion

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- The Abel–Jacobi map modulo the period lattice.  It is well defined on divisor classes by
`(C₀)`, injective by `(C₁)` and surjective by `(C₃)`. -/
-- own: the class-level Abel–Jacobi map; the reserve's uniform definition, with no pin node
def abelJacobiClass (P₀ : Place ℂ F) :
    Divisor ℂ F →+ (Module.Dual ℂ (FirstKind F) ⧸ periodLattice F) :=
  (Submodule.mkQ (periodLattice F)).toAddMonoidHom.comp (abelJacobi P₀)

/-- A principal divisor is the divisor of a function, whose Abel–Jacobi value is a period. -/
private theorem abelJacobi_mem_periodLattice_of_isPrincipal (P₀ : Place ℂ F)
    {D : Divisor ℂ F} (hD : Divisor.IsPrincipal D) : abelJacobi P₀ D ∈ periodLattice F := by
  obtain ⟨f, hf, hDf⟩ := hD
  have hDeq : D = divisorOf f hf := by
    ext v
    rw [divisorOf_apply, hDf v]
  rw [hDeq]
  exact abelJacobi_divisorOf_mem_periodLattice P₀ f hf

/-- **The criterion on divisor classes**: the kernel of the Abel–Jacobi map on `Pic⁰` is trivial,
i.e. a degree-zero divisor class has vanishing Abel–Jacobi value exactly when it is principal. -/
-- own: the reserve's `(C₀)`+`(C₁)` on divisor classes; it has no pin node
theorem abelJacobiClass_eq_zero_iff (P₀ : Place ℂ F)
    (D : Divisor.degZero (K := ℂ) (F := F)) :
    abelJacobiClass P₀ D = 0 ↔ Divisor.IsPrincipal (D : Divisor ℂ F) := by
  have hzero : abelJacobiClass P₀ D = 0 ↔
      abelJacobi P₀ (D : Divisor ℂ F) ∈ periodLattice F := by
    simp [abelJacobiClass]
  rw [hzero]
  exact ⟨fun h => isPrincipal_of_mem_periodLattice P₀ (D : Divisor ℂ F) D.2 h,
    fun h => abelJacobi_mem_periodLattice_of_isPrincipal P₀ h⟩

/-- **(U) The uniformization.**  `V*/Λ` is the Jacobian: the degree-zero divisor classes modulo
principal divisors are the functionals on the first-kind differentials modulo the period lattice. -/
-- own: the uniformization, assembled over the three criterion rows; it has no pin node
theorem nonempty_pic0_equiv_quotient_periodLattice :
    Nonempty (Pic0 ℂ F ≃+ (Module.Dual ℂ (FirstKind F) ⧸ periodLattice F)) := by
  classical
  let P₀ : Place ℂ F := Classical.choice (inferInstance : Nonempty (Place ℂ F))
  let H : AddSubgroup (Divisor.degZero (K := ℂ) (F := F)) :=
    Divisor.principal.addSubgroupOf (Divisor.degZero (K := ℂ) (F := F))
  let φ : Divisor.degZero (K := ℂ) (F := F) →+
      (Module.Dual ℂ (FirstKind F) ⧸ periodLattice F) :=
    (abelJacobiClass P₀).comp (Divisor.degZero (K := ℂ) (F := F)).subtype
  have hφ : ∀ E : Divisor.degZero (K := ℂ) (F := F), φ E = 0 ↔ E ∈ H := by
    intro E
    show abelJacobiClass P₀ (E : Divisor ℂ F) = 0 ↔ E ∈ H
    rw [abelJacobiClass_eq_zero_iff P₀ E]
    exact ⟨fun h => AddSubgroup.mem_addSubgroupOf.mpr (Divisor.mem_principal.mpr h),
      fun h => Divisor.mem_principal.mp (AddSubgroup.mem_addSubgroupOf.mp h)⟩
  have hker : H ≤ φ.ker := fun E hE => (hφ E).mpr hE
  let ψ : Pic0 ℂ F →+ (Module.Dual ℂ (FirstKind F) ⧸ periodLattice F) :=
    QuotientAddGroup.lift H φ hker
  have hψ : ∀ E : Divisor.degZero (K := ℂ) (F := F),
      ψ (QuotientAddGroup.mk E) = φ E := fun E => QuotientAddGroup.lift_mk H hker E
  have hzero : ∀ z : Pic0 ℂ F, ψ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hE : E ∈ H := (hφ E).mp (by rw [← hψ E]; exact hz)
    show QuotientAddGroup.mk E = (0 : Pic0 ℂ F)
    rw [show (0 : Pic0 ℂ F) = QuotientAddGroup.mk (0 : Divisor.degZero (K := ℂ) (F := F))
        from rfl,
      QuotientAddGroup.eq]
    simpa using neg_mem hE
  have hinj : Function.Injective ψ := by
    intro z w hzw
    have hsub : z - w = 0 :=
      hzero (z - w) (by rw [map_sub, hzw, sub_self])
    exact sub_eq_zero.mp hsub
  have hsurj : Function.Surjective ψ := by
    intro u
    obtain ⟨u₀, rfl⟩ := Submodule.Quotient.mk_surjective (p := periodLattice F) u
    obtain ⟨D, hD0, hDmem⟩ :=
      exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice P₀ u₀
    refine ⟨QuotientAddGroup.mk ⟨D, hD0⟩, ?_⟩
    rw [hψ]
    show Submodule.Quotient.mk (abelJacobi P₀ D) = Submodule.Quotient.mk u₀
    exact (Submodule.Quotient.eq (periodLattice F)).mpr hDmem
  exact ⟨AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩

end AlgebraicCurve

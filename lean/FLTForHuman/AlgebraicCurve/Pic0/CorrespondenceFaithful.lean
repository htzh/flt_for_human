/-
The correspondence's free-algebra lift vanishes when its differential lift does.

`AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex`
(323 pin lines) is the `ℂ`-coefficient row: a finite free-algebra combination of correspondences whose
lift kills every regular differential has vanishing `Pic0` lift.  Its companion
`AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322 pin
lines) is the general characteristic-zero row, reduced to the complex one by constant-field
descent: the free-algebra element is first confined to a finite index set, then the correspondence
data are descended to a finitely generated field and base-changed to `ℂ`, where the complex row
applies.

Statement and proof follow the pinned FLT proof (`anthropics/fermats-last-theorem`, `aa2d8b3`).  The
complex row's engine — the restriction of the lift to the subspace of regular differentials, the
vanishing of that restriction, the Hurwitz-style transfer of the period-lattice congruence through
the free algebra — and the general row's reindexing and additive-map equivariance helpers stay
private here, as the pin keeps them below its headlines.  The five rows already ported elsewhere
(`lift_equivariant`, `mkHom`, `mk_eq_zero_iff`, `mkHom_apply` in `Pic0/BaseChange.lean`,
`isCurveOver_along` in `IsCurveOver/Transcendental.lean`) and every premise row are imported, not
copied.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Pic0_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Pic0_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero.lean>

spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex.lean   -- comparable copy
spec-pin: Theorems/Thm_AlgebraicCurve_Pic0_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Pic0_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero.lean   -- comparable copy
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ConverseAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondenceVec
public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
public import FLTForHuman.AlgebraicCurve.Differential.CorrespondenceRegular
public import FLTForHuman.AlgebraicCurve.Differential.CorrespondenceRegularCFE
public import FLTForHuman.AlgebraicCurve.IsCurveOver.BaseChangeCorrespondence
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldDescent
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldExtensionExists
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.Pic0.BaseChange
public import FLTForHuman.AlgebraicCurve.Pic0.BaseChangeDescent
public import FLTForHuman.AlgebraicCurve.Place.ChartedSpace
public import FLTForHuman.AlgebraicCurve.WeilExchange.Transport
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

open scoped Manifold

namespace AlgebraicCurve.Pic0.CorrespondenceFaithfulProof

private def cRes {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (V : Submodule K W)
    {ι : Type*} (T : ι → Module.End K W) (hT : ∀ i, ∀ w ∈ V, T i w ∈ V) (i : ι) :
    (Module.End K V)ᵐᵒᵖ :=
  MulOpposite.op ((T i).restrict (hT i))

private theorem restrict_lift {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (V : Submodule K W) {ι : Type*} (T : ι → Module.End K W) (hT : ∀ i, ∀ w ∈ V, T i w ∈ V)
    (p : FreeAlgebra ℤ ι) (v : V) :
    ((MulOpposite.unop (FreeAlgebra.lift ℤ (cRes V T hT) p) v : V) : W) =
      MulOpposite.unop (FreeAlgebra.lift ℤ (fun i => MulOpposite.op (T i)) p) (v : W) := by
  induction p using FreeAlgebra.induction generalizing v with
  | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
        MulOpposite.algebraMap_apply, MulOpposite.unop_op, eq_intCast, eq_intCast,
        Module.End.intCast_apply, Module.End.intCast_apply, Submodule.coe_smul_of_tower]
  | grade1 i =>
      simp only [FreeAlgebra.lift_ι_apply, cRes, MulOpposite.unop_op, LinearMap.coe_restrict_apply]
  | mul a b ha hb =>
      simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
      simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, Submodule.coe_add, ha, hb]

private theorem lift_cRes_eq_zero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (V : Submodule K W) {ι : Type*} (T : ι → Module.End K W) (hT : ∀ i, ∀ w ∈ V, T i w ∈ V)
    (p : FreeAlgebra ℤ ι)
    (hp : ∀ w ∈ V,
      MulOpposite.unop (FreeAlgebra.lift ℤ (fun i => MulOpposite.op (T i)) p) w = 0) :
    FreeAlgebra.lift ℤ (cRes V T hT) p = 0 := by
  apply MulOpposite.unop_injective
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [restrict_lift V T hT p v, MulOpposite.unop_zero, LinearMap.zero_apply, Submodule.coe_zero]
  exact hp v v.2

private theorem lift_mem {ι A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (T : ι → A →+ A) (hT : ∀ i, ∀ a ∈ H, T i a ∈ H) (q : FreeAlgebra ℤ ι) {a : A} (ha : a ∈ H) :
    FreeAlgebra.lift ℤ (fun i => (T i).toIntLinearMap) q a ∈ H := by
  induction q using FreeAlgebra.induction generalizing a with
  | grade0 r => simpa only [AlgHom.commutes, Module.algebraMap_end_apply] using H.zsmul_mem ha r
  | grade1 i =>
      simpa only [FreeAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap] using hT i a ha
  | mul x y hx hy => simpa only [map_mul, Module.End.mul_apply] using hx (hy ha)
  | add x y hx hy => simpa only [map_add, LinearMap.add_apply] using H.add_mem (hx ha) (hy ha)

private theorem hurwitz_lift {F : Type*} [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    {ι : Type*} {n : ℕ} (b : Fin n → Ω[F⁄ℂ]) (P₀ : Place ℂ F)
    (TD : ι → Divisor ℂ F →+ Divisor ℂ F)
    (hTD0 : ∀ i, ∀ D ∈ Divisor.degZero (K := ℂ) (F := F),
      TD i D ∈ Divisor.degZero (K := ℂ) (F := F))
    (M : FreeAlgebra ℤ ι → Matrix (Fin n) (Fin n) ℂ)
    (hM0 : ∀ r : ℤ, M (algebraMap ℤ _ r) = (r : ℤ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hMadd : ∀ x y, M (x + y) = M x + M y) (hMmul : ∀ x y, M (x * y) = M y * M x)
    (hgen : ∀ i, (∀ u ∈ pathPeriodLattice b,
        Matrix.vecMul u (M (FreeAlgebra.ι ℤ i)) ∈ pathPeriodLattice b) ∧
      ∀ D : Divisor ℂ F, Divisor.degree D = 0 →
        abelJacobiDiv b P₀ (TD i D) -
            Matrix.vecMul (abelJacobiDiv b P₀ D) (M (FreeAlgebra.ι ℤ i)) ∈ pathPeriodLattice b)
    (q : FreeAlgebra ℤ ι) :
    (∀ u ∈ pathPeriodLattice b, Matrix.vecMul u (M q) ∈ pathPeriodLattice b) ∧
      ∀ D : Divisor ℂ F, Divisor.degree D = 0 →
        abelJacobiDiv b P₀ (FreeAlgebra.lift ℤ (fun i => (TD i).toIntLinearMap) q D) -
            Matrix.vecMul (abelJacobiDiv b P₀ D) (M q) ∈ pathPeriodLattice b := by
  classical
  induction q using FreeAlgebra.induction with
  | grade0 r =>
      refine ⟨fun u hu => ?_, fun D _ => ?_⟩
      · rw [hM0, Matrix.vecMul_smul, Matrix.vecMul_one]
        exact Submodule.smul_mem _ r hu
      · rw [hM0, Matrix.vecMul_smul, Matrix.vecMul_one, AlgHom.commutes,
          Module.algebraMap_end_apply, map_zsmul, sub_self]
        exact Submodule.zero_mem _
  | grade1 i =>
      simpa only [FreeAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap] using hgen i
  | add x y hx hy =>
      refine ⟨fun u hu => ?_, fun D hD => ?_⟩
      · rw [hMadd, Matrix.vecMul_add]
        exact Submodule.add_mem _ (hx.1 u hu) (hy.1 u hu)
      · have h := Submodule.add_mem _ (hx.2 D hD) (hy.2 D hD)
        rw [hMadd, Matrix.vecMul_add, map_add, LinearMap.add_apply, map_add]
        convert h using 1
        abel
  | mul x y hx hy =>
      refine ⟨fun u hu => ?_, fun D hD => ?_⟩
      · rw [hMmul, ← Matrix.vecMul_vecMul]
        exact hx.1 _ (hy.1 u hu)
      · rw [hMmul, ← Matrix.vecMul_vecMul, map_mul, Module.End.mul_apply]

        set E := FreeAlgebra.lift ℤ (fun i => (TD i).toIntLinearMap) y D with hE
        have hE0 : Divisor.degree E = 0 := by
          have := lift_mem (Divisor.degZero (K := ℂ) (F := F)) TD hTD0 y
            ((Divisor.mem_degZero (K := ℂ) (F := F)).2 hD)
          exact (Divisor.mem_degZero (K := ℂ) (F := F)).1 this
        have h1 := hx.2 E hE0
        have h2 := hx.1 _ (hy.2 D hD)
        have h := Submodule.add_mem _ h1 h2
        convert h using 1
        rw [Matrix.sub_vecMul]
        abel

private theorem lift_comp_reindex {α β A : Type*} [Semiring A] [Algebra ℤ A] (e : α → β)
    (g : β → A) :
    (FreeAlgebra.lift ℤ g).comp (FreeAlgebra.lift ℤ (fun a => FreeAlgebra.ι ℤ (e a))) =
      FreeAlgebra.lift ℤ (g ∘ e) := by
  apply FreeAlgebra.hom_ext
  funext a
  simp

private theorem lift_reindex_apply {α β A : Type*} [Semiring A] [Algebra ℤ A] (e : α → β)
    (g : β → A) (q : FreeAlgebra ℤ α) :
    FreeAlgebra.lift ℤ g (FreeAlgebra.lift ℤ (fun a => FreeAlgebra.ι ℤ (e a)) q) =
      FreeAlgebra.lift ℤ (g ∘ e) q := by
  rw [← lift_comp_reindex e g]; rfl

private theorem exists_finset_reindex {ι : Type*} (p : FreeAlgebra ℤ ι) :
    ∃ (s : Finset ι) (q : FreeAlgebra ℤ (↥s)),
      FreeAlgebra.lift ℤ (fun j : ↥s => FreeAlgebra.ι ℤ (j : ι)) q = p := by
  classical
  induction p using FreeAlgebra.induction with
  | grade0 r => exact ⟨∅, algebraMap ℤ _ r, by simp⟩
  | grade1 i =>
      exact ⟨{i}, FreeAlgebra.ι ℤ ⟨i, Finset.mem_singleton_self i⟩, by simp⟩
  | mul a b ha hb =>
      obtain ⟨s, qa, rfl⟩ := ha
      obtain ⟨t, qb, rfl⟩ := hb
      refine ⟨s ∪ t,
        FreeAlgebra.lift ℤ (fun j : ↥s => FreeAlgebra.ι ℤ
          (⟨(j : ι), Finset.mem_union_left t j.2⟩ : ↥(s ∪ t))) qa *
        FreeAlgebra.lift ℤ (fun j : ↥t => FreeAlgebra.ι ℤ
          (⟨(j : ι), Finset.mem_union_right s j.2⟩ : ↥(s ∪ t))) qb, ?_⟩
      rw [map_mul, lift_reindex_apply, lift_reindex_apply]
      rfl
  | add a b ha hb =>
      obtain ⟨s, qa, rfl⟩ := ha
      obtain ⟨t, qb, rfl⟩ := hb
      refine ⟨s ∪ t,
        FreeAlgebra.lift ℤ (fun j : ↥s => FreeAlgebra.ι ℤ
          (⟨(j : ι), Finset.mem_union_left t j.2⟩ : ↥(s ∪ t))) qa +
        FreeAlgebra.lift ℤ (fun j : ↥t => FreeAlgebra.ι ℤ
          (⟨(j : ι), Finset.mem_union_right s j.2⟩ : ↥(s ∪ t))) qb, ?_⟩
      rw [map_add, lift_reindex_apply, lift_reindex_apply]
      rfl

private theorem unop_lift_equivariant {ι R R' V W : Type*} [Semiring R] [Semiring R']
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R' W] (f : V →+ W)
    (T : ι → Module.End R V) (S : ι → Module.End R' W) (h : ∀ i v, f (T i v) = S i (f v))
    (q : FreeAlgebra ℤ ι) (v : V) :
    f (MulOpposite.unop (FreeAlgebra.lift ℤ (fun i => MulOpposite.op (T i)) q) v) =
      MulOpposite.unop (FreeAlgebra.lift ℤ (fun i => MulOpposite.op (S i)) q) (f v) := by
  induction q using FreeAlgebra.induction generalizing v with
  | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
        MulOpposite.algebraMap_apply, MulOpposite.unop_op, eq_intCast, eq_intCast,
        Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul]
  | grade1 i =>
      simp only [FreeAlgebra.lift_ι_apply, MulOpposite.unop_op, h]
  | mul a b ha hb =>
      simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
      simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, ha, hb]

private theorem isIntegral_of_finiteAlong {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (hfin : FiniteAlong K φ) :
    φ.toRingHom.IsIntegral := by
  let : Algebra F F' := algebraAlong φ
  have : Module.Finite F F' := hfin
  intro z
  exact (Algebra.IsIntegral.of_finite F F').isIntegral z

end AlgebraicCurve.Pic0.CorrespondenceFaithfulProof

open AlgebraicCurve.Pic0.BaseChange AlgebraicCurve.Pic0.CorrespondenceFaithfulProof in
theorem AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex
    (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    {ι : Type*} (F' : ι → Type*) [∀ i, Field (F' i)] [∀ i, Algebra ℂ (F' i)]
    [∀ i, HasPrincipalDivisors ℂ (F' i)]
    (φ ψ : ∀ i, F →ₐ[ℂ] F' i)
    (hφ : ∀ i, (φ i).toRingHom.IsIntegral) (hψ : ∀ i, (ψ i).toRingHom.IsIntegral)
    (hFI : ∀ i, FundamentalIdentityAlong ℂ (φ i) (hφ i))
    (hfin : ∀ i, FiniteAlong ℂ (ψ i)) (hN : ∀ i, NormFormulaAlong ℂ (ψ i) (hfin i))
    (p : FreeAlgebra ℤ ι)
    (hp : ∀ ω ∈ regularDifferentials ℂ F,
      MulOpposite.unop (FreeAlgebra.lift ℤ
        (fun i => MulOpposite.op (Differential.correspondence (φ i) (ψ i))) p) ω = 0) :
    FreeAlgebra.lift ℤ (fun i =>
      (Pic0.correspondence (φ i) (ψ i) (hφ i) (hψ i) (hFI i) (hfin i) (hN i)).toIntLinearMap) p = 0 := by
  classical

  have : IsFunctionField ℂ F := ⟨hfg⟩
  obtain ⟨x, hx, hxfin⟩ := hfg
  have : Algebra.EssFiniteType ℂ F :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional hx hxfin
  have : HasCanonicalDivisor (K := ℂ) (F := F) :=
    AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver (K := ℂ) (F := F)
  have hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F := ⟨x, hx, hxfin⟩
  set V : Submodule ℂ (Ω[F⁄ℂ]) := regularDifferentials ℂ F with hV
  have : Module.Finite ℂ V :=
    (AlgebraicCurve.finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := F)).1
  set b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V with hb

  obtain ⟨P₀⟩ : Nonempty (Place ℂ F) := inferInstance
  have hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ) := (surface F).orderClause

  set TΩ : ι → Module.End ℂ (Ω[F⁄ℂ]) := fun i => Differential.correspondence (φ i) (ψ i) with hTΩ
  have hT : ∀ i, ∀ ω ∈ V, TΩ i ω ∈ V := fun i ω hω => by
    have : IsCurveOver ℂ (F' i) := isCurveOver_along hfg (ψ i) (hfin i)
    exact AlgebraicCurve.Differential.correspondence_mem_regularDifferentials ℂ F (F' i) hfg (φ i)
      (ψ i) (hφ i) (hψ i) (hfin i) hω

  set R : FreeAlgebra ℤ ι → Module.End ℂ V := fun q =>
    MulOpposite.unop (FreeAlgebra.lift ℤ (cRes V TΩ hT) q) with hR
  set M : FreeAlgebra ℤ ι → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun q => LinearMap.toMatrix b b (R q) with hM
  have hM0 : ∀ r : ℤ, M (algebraMap ℤ _ r) = (r : ℤ) • (1 : Matrix _ _ ℂ) := fun r => by
    simp only [hM, hR]
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Algebra.algebraMap_eq_smul_one, map_zsmul, LinearMap.toMatrix_one]
  have hMadd : ∀ x y, M (x + y) = M x + M y := fun x y => by
    simp only [hM, hR, map_add, MulOpposite.unop_add]
  have hMmul : ∀ x y, M (x * y) = M y * M x := fun x y => by
    simp only [hM, hR, map_mul, MulOpposite.unop_mul, LinearMap.toMatrix_mul]

  set TD : ι → Divisor ℂ F →+ Divisor ℂ F :=
    fun i => Divisor.correspondence (φ i) (ψ i) (hφ i) (hψ i) with hTD
  set TZ : ι → Divisor.degZero (K := ℂ) (F := F) →+ Divisor.degZero (K := ℂ) (F := F) :=
    fun i => Pic0.degZeroCorrespondence (φ i) (ψ i) (hφ i) (hψ i) (hFI i) with hTZ
  set TP : ι → Pic0 ℂ F →+ Pic0 ℂ F := fun i =>
    Pic0.correspondence (φ i) (ψ i) (hφ i) (hψ i) (hFI i) (hfin i) (hN i) with hTP
  have hTD0 : ∀ i, ∀ D ∈ Divisor.degZero (K := ℂ) (F := F),
      TD i D ∈ Divisor.degZero (K := ℂ) (F := F) :=
    fun i D hD => Divisor.correspondence_mem_degZero (φ i) (ψ i) (hφ i) (hψ i) (hFI i) hD

  set bΩ : Fin (Module.finrank ℂ V) → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hbΩ
  have hgen : ∀ i, (∀ u ∈ pathPeriodLattice bΩ,
        Matrix.vecMul u (M (FreeAlgebra.ι ℤ i)) ∈ pathPeriodLattice bΩ) ∧
      ∀ D : Divisor ℂ F, Divisor.degree D = 0 →
        abelJacobiDiv bΩ P₀ (TD i D) -
            Matrix.vecMul (abelJacobiDiv bΩ P₀ D) (M (FreeAlgebra.ι ℤ i)) ∈ pathPeriodLattice bΩ := by
    intro i
    have hS : ∀ j, Differential.correspondence (φ i) (ψ i) (b j : Ω[F⁄ℂ]) =
        ∑ k, M (FreeAlgebra.ι ℤ i) k j • (b k : Ω[F⁄ℂ]) := by
      intro j
      have hMi : M (FreeAlgebra.ι ℤ i) = LinearMap.toMatrix b b ((TΩ i).restrict (hT i)) := by
        simp only [hM, hR, FreeAlgebra.lift_ι_apply, cRes, MulOpposite.unop_op]
      have hrepr := b.sum_repr ((TΩ i).restrict (hT i) (b j))
      have hcoe : (((TΩ i).restrict (hT i) (b j) : V) : Ω[F⁄ℂ]) =
          Differential.correspondence (φ i) (ψ i) (b j : Ω[F⁄ℂ]) := rfl
      rw [← hcoe, ← hrepr]
      simp only [hMi, LinearMap.toMatrix_apply, Submodule.coe_sum, Submodule.coe_smul]
    exact AlgebraicCurve.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice F hfg hF
      (F' i) (φ i) (ψ i) (hφ i) (hψ i) (hfin i) b P₀ (M (FreeAlgebra.ι ℤ i)) hS
  have hHur := hurwitz_lift bΩ P₀ TD hTD0 M hM0 hMadd hMmul hgen p

  have hRp : R p = 0 := by
    simp only [hR]
    rw [lift_cRes_eq_zero V TΩ hT p hp, MulOpposite.unop_zero]
  have hMp : M p = 0 := by simp only [hM]; rw [hRp, map_zero]

  apply LinearMap.ext
  intro c
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective c
  rw [LinearMap.zero_apply]
  have h1 : FreeAlgebra.lift ℤ (fun i => (TP i).toIntLinearMap) p (Pic0.mk D) =
      Pic0.mk (FreeAlgebra.lift ℤ (fun i => (TZ i).toIntLinearMap) p D) := by
    have := lift_equivariant (mkHom (k := ℂ) (L := F)) TZ TP (fun i a => rfl) p D
    simpa only [mkHom_apply] using this.symm
  have h2 : ((FreeAlgebra.lift ℤ (fun i => (TZ i).toIntLinearMap) p D :
      Divisor.degZero (K := ℂ) (F := F)) : Divisor ℂ F) =
      FreeAlgebra.lift ℤ (fun i => (TD i).toIntLinearMap) p (D : Divisor ℂ F) :=
    lift_equivariant (Divisor.degZero (K := ℂ) (F := F)).subtype TZ TD (fun i a => rfl) p D
  rw [h1, mk_eq_zero_iff, h2]
  have hdeg0 : Divisor.degree
      (FreeAlgebra.lift ℤ (fun i => (TD i).toIntLinearMap) p (D : Divisor ℂ F)) = 0 := by
    rw [← h2]; exact (FreeAlgebra.lift ℤ (fun i => (TZ i).toIntLinearMap) p D).2
  have hAJ := hHur.2 (D : Divisor ℂ F) D.2
  rw [hMp, Matrix.vecMul_zero, sub_zero] at hAJ
  exact AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice b P₀ _ hdeg0 hAJ

open AlgebraicCurve.Pic0.CorrespondenceFaithfulProof in
theorem AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    {ι : Type*} (F' : ι → Type*) [∀ i, Field (F' i)] [∀ i, Algebra K (F' i)]
    [∀ i, HasPrincipalDivisors K (F' i)]
    (φ ψ : ∀ i, F →ₐ[K] F' i)
    (hφ : ∀ i, (φ i).toRingHom.IsIntegral) (hψ : ∀ i, (ψ i).toRingHom.IsIntegral)
    (hFI : ∀ i, FundamentalIdentityAlong K (φ i) (hφ i))
    (hfin : ∀ i, FiniteAlong K (ψ i)) (hN : ∀ i, NormFormulaAlong K (ψ i) (hfin i))
    (p : FreeAlgebra ℤ ι)
    (hp : ∀ ω ∈ regularDifferentials K F,
      MulOpposite.unop (FreeAlgebra.lift ℤ
        (fun i => MulOpposite.op (Differential.correspondence (φ i) (ψ i))) p) ω = 0) :
    FreeAlgebra.lift ℤ (fun i =>
      (Pic0.correspondence (φ i) (ψ i) (hφ i) (hψ i) (hFI i) (hfin i) (hN i)).toIntLinearMap) p = 0 := by
  classical

  obtain ⟨s, q, rfl⟩ := exists_finset_reindex p
  rw [lift_reindex_apply]

  have hq : ∀ ω ∈ regularDifferentials K F,
      MulOpposite.unop (FreeAlgebra.lift ℤ
        (fun j : ↥s => MulOpposite.op (Differential.correspondence (φ j) (ψ j))) q) ω = 0 := by
    intro ω hω
    have := hp ω hω
    rwa [lift_reindex_apply] at this

  clear hp

  have : ∀ j : ↥s, IsCurveOver K (F' j) := fun j => isCurveOver_along hfg (ψ j) (hfin j)
  have hfg' : ∀ j : ↥s, ∃ y : F' j, Transcendental K y ∧
      FiniteDimensional (IntermediateField.adjoin K ({y} : Set (F' j))) (F' j) :=
    fun j => AlgebraicCurve.Differential.CorrespondenceRegular.hfg_along (ψ j) (hfin j) hfg

  obtain ⟨K₀, F₀, F'₀, instK₀, instF₀, instF'₀, algK₀K, algK₀ℂ, hK₀ac, hK₀cnt, algK₀F₀, algF₀F,
      algK₀F, towK₀KF, towK₀F₀F, hcurve₀, algK₀F'₀, algF'₀F', algK₀F', towK₀KF', towK₀F'₀F',
      hcurve'₀, φ₀, ψ₀, hfg₀, hgenF, hfg'₀, hgen', hφcomm, hψcomm, hfinφ₀, hfinψ₀⟩ :=
    AlgebraicCurve.exists_constantFieldDescent_correspondence K F hfg (fun j : ↥s => F' j)
      (fun j => φ j) (fun j => ψ j) (fun j => hφ j) (fun j => hfin j)
  have : CharZero K₀ := RingHom.charZero (algebraMap K₀ K)
  have : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap K₀ F₀).injective

  have hφ₀ : ∀ j, (φ₀ j).toRingHom.IsIntegral := fun j => isIntegral_of_finiteAlong (φ₀ j) (hfinφ₀ j)
  have hψ₀ : ∀ j, (ψ₀ j).toRingHom.IsIntegral := fun j => isIntegral_of_finiteAlong (ψ₀ j) (hfinψ₀ j)
  have hsepφ₀ : ∀ j, SeparableAlong K₀ (φ₀ j) := fun j =>
    AlgebraicCurve.separableAlong_of_charZero (φ₀ j) (hφ₀ j)
  have hsepψ₀ : ∀ j, SeparableAlong K₀ (ψ₀ j) := fun j =>
    AlgebraicCurve.separableAlong_of_charZero (ψ₀ j) (hψ₀ j)
  have hFI₀ : ∀ j, FundamentalIdentityAlong K₀ (φ₀ j) (hφ₀ j) := fun j =>
    AlgebraicCurve.fundamentalIdentityAlong (φ₀ j) (hφ₀ j) (hfinφ₀ j) (hsepφ₀ j)
  have hN₀ : ∀ j, NormFormulaAlong K₀ (ψ₀ j) (hfinψ₀ j) := fun j =>
    AlgebraicCurve.normFormulaAlong (ψ₀ j) (hfinψ₀ j) (hsepψ₀ j)

  have : SMulCommClass K F₀ F :=
    ⟨fun k f y => by simp only [Algebra.smul_def]; ring⟩
  have hidint₀ : (AlgHom.id K₀ F₀).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  have hidintK : (AlgHom.id K F).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id

  obtain ⟨-, hinjK, hregK, -⟩ :=
    AlgebraicCurve.Differential.map_correspondence_regularDifferentials_of_constantFieldExtension
      K₀ F₀ hfg₀ F₀ hfg₀ (AlgHom.id K₀ F₀) (AlgHom.id K₀ F₀) hidint₀ hidint₀ K F hfg hgenF F hfg
      hgenF (AlgHom.id K F) (AlgHom.id K F) (fun _ => rfl) (fun _ => rfl) hidintK hidintK

  have hbcK : ∀ (j : ↥s) (ω : Ω[F₀⁄K₀]),
      KaehlerDifferential.map K₀ K F₀ F (Differential.correspondence (φ₀ j) (ψ₀ j) ω) =
        Differential.correspondence (φ j) (ψ j) (KaehlerDifferential.map K₀ K F₀ F ω) := fun j =>
    (AlgebraicCurve.Differential.map_correspondence_regularDifferentials_of_constantFieldExtension
      K₀ F₀ hfg₀ (F'₀ j) (hfg'₀ j) (φ₀ j) (ψ₀ j) (hφ₀ j) (hψ₀ j) K F hfg hgenF (F' j) (hfg' j)
      (hgen' j) (φ j) (ψ j) (hφcomm j) (hψcomm j) (hφ j) (hψ j)).1
  have hq₀ : ∀ ω ∈ regularDifferentials K₀ F₀,
      MulOpposite.unop (FreeAlgebra.lift ℤ
        (fun j : ↥s => MulOpposite.op (Differential.correspondence (φ₀ j) (ψ₀ j))) q) ω = 0 := by
    intro ω hω
    apply hinjK
    rw [map_zero]
    have := unop_lift_equivariant (KaehlerDifferential.map K₀ K F₀ F).toAddMonoidHom
      (fun j : ↥s => Differential.correspondence (φ₀ j) (ψ₀ j))
      (fun j : ↥s => Differential.correspondence (φ j) (ψ j))
      (fun j v => hbcK j v) q ω
    simp only [LinearMap.toAddMonoidHom_coe] at this
    rw [this]
    exact hq _ (hregK ω hω)
  clear hq hbcK hinjK hregK

  obtain ⟨x₀, hx₀, hx₀fin⟩ := hfg₀
  have : Algebra.EssFiniteType K₀ F₀ :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional hx₀ hx₀fin
  have : HasCanonicalDivisor (K := K₀) (F := F₀) :=
    AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver (K := K₀) (F := F₀)
  have hfg₀ : ∃ x : F₀, Transcendental K₀ x ∧
      FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀ := ⟨x₀, hx₀, hx₀fin⟩
  obtain ⟨Fℂ, instFℂ, algℂFℂ, algF₀Fℂ, algK₀Fℂ, towK₀ℂFℂ, towK₀F₀Fℂ, hcurveℂ, hcanℂ, hfgℂ,
      hgenℂ⟩ := AlgebraicCurve.exists_constantFieldExtension K₀ F₀ ℂ hfg₀

  have hbcT := fun j : ↥s =>
    AlgebraicCurve.exists_baseChange_correspondence_of_constantFieldExtension K₀ F₀ hfg₀ (F'₀ j)
      (φ₀ j) (ψ₀ j) (hφ₀ j) (hψ₀ j) (hFI₀ j) (hfinψ₀ j) (hN₀ j) ℂ Fℂ hfgℂ hgenℂ
  choose F'ℂ instF'ℂ algℂF'ℂ algF'₀F'ℂ algK₀F'ℂ towK₀ℂF'ℂ towK₀F'₀F'ℂ hcurve'ℂ φℂ ψℂ hφℂ hψℂ hFIℂ
    hfinℂ hNℂ hrestℂ using hbcT
  have hfg'ℂ : ∀ j, ∃ x' : F'ℂ j, Transcendental ℂ x' ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x'} : Set (F'ℂ j))) (F'ℂ j) :=
    fun j => (hrestℂ j).1
  have hgen'ℂ : ∀ j, IntermediateField.adjoin ℂ (Set.range (algebraMap (F'₀ j) (F'ℂ j))) = ⊤ :=
    fun j => (hrestℂ j).2.1
  have hφcommℂ : ∀ j (f : F₀), φℂ j (algebraMap F₀ Fℂ f) = algebraMap (F'₀ j) (F'ℂ j) (φ₀ j f) :=
    fun j => (hrestℂ j).2.2.1
  have hψcommℂ : ∀ j (f : F₀), ψℂ j (algebraMap F₀ Fℂ f) = algebraMap (F'₀ j) (F'ℂ j) (ψ₀ j f) :=
    fun j => (hrestℂ j).2.2.2.1
  clear hrestℂ

  have : SMulCommClass ℂ F₀ Fℂ :=
    ⟨fun k f y => by simp only [Algebra.smul_def]; ring⟩
  have hidintℂ : (AlgHom.id ℂ Fℂ).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  obtain ⟨-, -, -, hspanℂ⟩ :=
    AlgebraicCurve.Differential.map_correspondence_regularDifferentials_of_constantFieldExtension
      K₀ F₀ hfg₀ F₀ hfg₀ (AlgHom.id K₀ F₀) (AlgHom.id K₀ F₀) hidint₀ hidint₀ ℂ Fℂ hfgℂ hgenℂ Fℂ
      hfgℂ hgenℂ (AlgHom.id ℂ Fℂ) (AlgHom.id ℂ Fℂ) (fun _ => rfl) (fun _ => rfl) hidintℂ hidintℂ
  have hbcℂ : ∀ (j : ↥s) (ω : Ω[F₀⁄K₀]),
      KaehlerDifferential.map K₀ ℂ F₀ Fℂ (Differential.correspondence (φ₀ j) (ψ₀ j) ω) =
        Differential.correspondence (φℂ j) (ψℂ j) (KaehlerDifferential.map K₀ ℂ F₀ Fℂ ω) :=
    fun j =>
    (AlgebraicCurve.Differential.map_correspondence_regularDifferentials_of_constantFieldExtension
      K₀ F₀ hfg₀ (F'₀ j) (hfg'₀ j) (φ₀ j) (ψ₀ j) (hφ₀ j) (hψ₀ j) ℂ Fℂ hfgℂ hgenℂ (F'ℂ j) (hfg'ℂ j)
      (hgen'ℂ j) (φℂ j) (ψℂ j) (hφcommℂ j) (hψcommℂ j) (hφℂ j) (hψℂ j)).1
  have hqℂ : ∀ η ∈ regularDifferentials ℂ Fℂ,
      MulOpposite.unop (FreeAlgebra.lift ℤ
        (fun j : ↥s => MulOpposite.op (Differential.correspondence (φℂ j) (ψℂ j))) q) η = 0 := by
    intro η hη
    set L : Module.End ℂ (Ω[Fℂ⁄ℂ]) := MulOpposite.unop (FreeAlgebra.lift ℤ
        (fun j : ↥s => MulOpposite.op (Differential.correspondence (φℂ j) (ψℂ j))) q) with hL
    suffices hle : Submodule.span ℂ (KaehlerDifferential.map K₀ ℂ F₀ Fℂ ''
        (regularDifferentials K₀ F₀ : Set (Ω[F₀⁄K₀]))) ≤ LinearMap.ker L from
      LinearMap.mem_ker.1 (hle (hspanℂ η hη))
    rw [Submodule.span_le]
    rintro _ ⟨ω, hω, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL]
    have := unop_lift_equivariant (KaehlerDifferential.map K₀ ℂ F₀ Fℂ).toAddMonoidHom
      (fun j : ↥s => Differential.correspondence (φ₀ j) (ψ₀ j))
      (fun j : ↥s => Differential.correspondence (φℂ j) (ψℂ j))
      (fun j v => hbcℂ j v) q ω
    simp only [LinearMap.toAddMonoidHom_coe] at this
    rw [← this, hq₀ ω hω, map_zero]
  clear hbcℂ hspanℂ hq₀

  have : ∀ j, HasPrincipalDivisors ℂ (F'ℂ j) := fun j => IsCurveOver.hasPrincipalDivisors
  have hℂ : FreeAlgebra.lift ℤ (fun j : ↥s =>
      (Pic0.correspondence (φℂ j) (ψℂ j) (hφℂ j) (hψℂ j) (hFIℂ j) (hfinℂ j) (hNℂ j)).toIntLinearMap)
        q = 0 :=
    AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex
      Fℂ hfgℂ (fun j : ↥s => F'ℂ j) φℂ ψℂ hφℂ hψℂ hFIℂ hfinℂ hNℂ q hqℂ

  have : ∀ j, HasPrincipalDivisors K₀ (F'₀ j) := fun j => IsCurveOver.hasPrincipalDivisors
  have h₀ : FreeAlgebra.lift ℤ (fun j : ↥s =>
      (Pic0.correspondence (φ₀ j) (ψ₀ j) (hφ₀ j) (hψ₀ j) (hFI₀ j) (hfinψ₀ j) (hN₀ j)).toIntLinearMap)
        q = 0 :=
    AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_baseChange K₀ F₀ hfg₀
      (fun j : ↥s => F'₀ j) φ₀ ψ₀ hφ₀ hψ₀ hFI₀ hfinψ₀ hN₀ q ℂ Fℂ hfgℂ hgenℂ (fun j : ↥s => F'ℂ j)
      hfg'ℂ hgen'ℂ φℂ ψℂ hφcommℂ hψcommℂ hφℂ hψℂ hFIℂ hfinℂ hNℂ hℂ

  exact AlgebraicCurve.Pic0.freeAlgebra_lift_baseChange_correspondence_eq_zero K₀ F₀ hfg₀
    (fun j : ↥s => F'₀ j) φ₀ ψ₀ hφ₀ hψ₀ hFI₀ hfinψ₀ hN₀ q h₀ K F hfg hgenF (fun j : ↥s => F' j)
    hfg' hgen' (fun j => φ j) (fun j => ψ j) hφcomm hψcomm (fun j => hφ j) (fun j => hψ j)
    (fun j => hFI j) (fun j => hfin j) (fun j => hN j)

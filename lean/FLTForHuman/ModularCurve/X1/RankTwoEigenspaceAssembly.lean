/-
Reusable alternate-WP3 assembly lemmas: O-lattices inside a Galois-stable
rank-two eigenspace `W₀` of the rational Tate module, together with the
quadratic/determinant-to-charpoly packaging.

This module is deliberately independent of the mechanical rank-two port
(`rationalRankTwoNebentypus_family` and the mechanical row-727 modules).  It
provides the abstract lattice skeleton and the Frobenius packaging used by the
alternate construction; no pin row carries these exact statements.
-/
module

public import FLTForHuman.GaloisRep.Defs.Adic
public import FLTForHuman.Algebra.CharpolyOfQuadratic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace ModularCurve

namespace AlternateRankTwo

section Lattice

variable {R O K T V : Type*}
  [CommRing R] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra R O]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup T] [Module R T]

/-- The `O`-lattice `L_O = span_O ι(T)` inside the `K`-space `V`. -/
def latticeOf (ι : T →+ V) : Submodule O V :=
  Submodule.span O (Set.range ι)

/-- The intersection `V_O = L_O ∩ W₀` as an `O`-lattice in `W₀`. -/
def periodLattice (W : Submodule K V) (ι : T →+ V) : Submodule O W :=
  { carrier := { w : W | (w : V) ∈ latticeOf (O := O) ι }
    zero_mem' := by
      change (0 : V) ∈ latticeOf (O := O) ι
      exact Submodule.zero_mem _
    add_mem' := by
      intro w₁ w₂ h₁ h₂
      change (w₁ : V) + (w₂ : V) ∈ latticeOf (O := O) ι
      exact add_mem h₁ h₂
    smul_mem' := by
      intro o w hw
      have hcoeeq : ((o • w : W) : V) = algebraMap O K o • (w : V) := by
        rw [Submodule.coe_smul_of_tower]
        exact (IsScalarTower.algebraMap_smul K o (w : V)).symm
      change ((o • w : W) : V) ∈ latticeOf (O := O) ι
      rw [hcoeeq, IsScalarTower.algebraMap_smul]
      exact Submodule.smul_mem _ o hw }

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem latticeOf_finite (ι : T →+ V)
    (hι_smul : ∀ (r : R) (x : T), ι (r • x) = algebraMap R O r • ι x)
    [Module.Finite R T] : Module.Finite O (latticeOf (O := O) ι) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := T)
  have hsub : Set.range ι ⊆
      Submodule.span O (ι '' (S : Set T)) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span R (S : Set T) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
        rw [hι_smul]
        exact Submodule.smul_mem _ _ hy
  rw [Module.Finite.iff_fg, Submodule.fg_def]
  refine ⟨ι '' (S : Set T), S.finite_toSet.image _, le_antisymm ?_ ?_⟩
  · exact Submodule.span_mono (Set.image_subset_range _ _)
  · exact Submodule.span_le.mpr hsub

omit [IsFractionRing O K] in
theorem periodLattice_finite (W : Submodule K V) (ι : T →+ V)
    (hι_smul : ∀ (r : R) (x : T), ι (r • x) = algebraMap R O r • ι x)
    [Module.Finite R T] : Module.Finite O (periodLattice (O := O) W ι) := by
  classical
  have hfin := latticeOf_finite ι hι_smul
  let φ : periodLattice (O := O) W ι →ₗ[O]
      latticeOf (O := O) ι :=
    { toFun := fun x => ⟨(x : W).1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    intro x y h
    have hV : ((x : W) : V) = ((y : W) : V) :=
      congrArg (fun z : latticeOf (O := O) ι => (z : V)) h
    exact Subtype.ext (Subtype.ext hV)
  exact Module.Finite.of_injective φ hinj

theorem periodLattice_span_eq_top (W : Submodule K V) (ι : T →+ V)
    [Module.Finite K W]
    (hspan : Submodule.span K (Set.range ι) = ⊤) :
    Submodule.span K (periodLattice (O := O) W ι : Set W) = ⊤ := by
  classical
  have : Module.IsTorsionFree O K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O K)
  rw [eq_top_iff]
  intro w _
  have hwV : (w : V) ∈ Submodule.span K (Set.range ι) := by rw [hspan]; trivial
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
    (nonZeroDivisors O) K (Set.range ι) (w : V) hwV
  have hsmul : (t : O) • w = algebraMap O K (t : O) • w :=
    (IsScalarTower.algebraMap_smul K (t : O) w).symm
  have ht' : (t : O) • (w : V) ∈ latticeOf (O := O) ι := by
    simpa [Submonoid.smul_def, latticeOf] using ht
  have htW : (t : O) • w ∈ periodLattice (O := O) W ι := by
    change (((t : O) • w : W) : V) ∈ latticeOf (O := O) ι
    rw [Submodule.coe_smul_of_tower]
    exact ht'
  have ht0 : (t : O) ≠ 0 := by
    intro hzero
    have h1 : (1 : O) = 0 := (mem_nonZeroDivisors_iff.mp t.2).1 1 (by rw [hzero]; simp)
    exact one_ne_zero h1
  have htne : algebraMap O K (t : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr ht0
  have hval : w = (algebraMap O K (t : O))⁻¹ • ((t : O) • w) := by
    rw [hsmul, smul_smul, inv_mul_cancel₀ htne, one_smul]
  rw [hval]
  exact Submodule.smul_mem _ _ (Submodule.subset_span htW)

theorem periodLattice_isLattice (W : Submodule K V) (ι : T →+ V)
    (hι_smul : ∀ (r : R) (x : T), ι (r • x) = algebraMap R O r • ι x)
    [Module.Finite R T] [Module.Finite K W]
    (hspan : Submodule.span K (Set.range ι) = ⊤) :
    Submodule.IsLattice K (periodLattice (O := O) W ι) :=
  ⟨(Module.Finite.iff_fg).mp (periodLattice_finite W ι hι_smul),
    periodLattice_span_eq_top W ι hspan⟩

theorem periodLattice_free (W : Submodule K V) (ι : T →+ V)
    (hι_smul : ∀ (r : R) (x : T), ι (r • x) = algebraMap R O r • ι x)
    [Module.Finite R T] [Module.Finite K W]
    (hspan : Submodule.span K (Set.range ι) = ⊤) :
    Module.Free O (periodLattice (O := O) W ι) := by
  have : Module.IsTorsionFree O K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O K)
  have : Submodule.IsLattice K (periodLattice (O := O) W ι) :=
    periodLattice_isLattice W ι hι_smul hspan
  infer_instance

theorem periodLattice_finrank (W : Submodule K V) (ι : T →+ V)
    (hι_smul : ∀ (r : R) (x : T), ι (r • x) = algebraMap R O r • ι x)
    [Module.Finite R T] [Module.Finite K W]
    (hspan : Submodule.span K (Set.range ι) = ⊤) :
    Module.finrank O (periodLattice (O := O) W ι) = Module.finrank K W := by
  have : Module.IsTorsionFree O K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O K)
  have : Submodule.IsLattice K (periodLattice (O := O) W ι) :=
    periodLattice_isLattice W ι hι_smul hspan
  have hrank : Module.rank O (periodLattice (O := O) W ι) =
      (Module.finrank K W : Cardinal) :=
    (Submodule.IsLattice.rank' (R := O) K (periodLattice (O := O) W ι)).trans
      (Module.finrank_eq_rank K W).symm
  exact Module.finrank_eq_of_rank_eq hrank

end Lattice


section Similitude

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- A nondegenerate alternating form on a two-dimensional space scales the
determinant of any similitude by its similitude factor. -/
theorem det_eq_of_alternating_similitude
    (hfin : Module.finrank K W = 2)
    (B : W →ₗ[K] W →ₗ[K] K)
    (halt : ∀ x : W, B x x = 0)
    (hnd : ∀ x : W, (∀ y : W, B x y = 0) → x = 0)
    (f : Module.End K W) (c : K)
    (hsim : ∀ x y : W, B (f x) (f y) = c * B x y) :
    LinearMap.det f = c := by
  classical
  have hneg : ∀ x y : W, B y x = - B x y := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt x, halt y,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let b : Module.Basis (Fin 2) K W := Module.finBasisOfFinrankEq K W hfin
  let c0 : Fin 2 → K := fun i => b.repr (f (b 0)) i
  let c1 : Fin 2 → K := fun i => b.repr (f (b 1)) i
  have h_exp0 : f (b 0) = c0 0 • b 0 + c0 1 • b 1 := by
    have h := b.sum_repr (f (b 0))
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have h_exp1 : f (b 1) = c1 0 • b 0 + c1 1 • b 1 := by
    have h := b.sum_repr (f (b 1))
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have hβ : B (b 0) (b 1) ≠ 0 := by
    intro hzero
    have hleft : B (b 0) = 0 := by
      apply LinearMap.ext
      intro y
      have hy := b.sum_repr y
      rw [Fin.sum_univ_two] at hy
      conv_lhs => rw [← hy]
      simp only [map_add, map_smul, halt (b 0), hzero, smul_zero, add_zero, LinearMap.zero_apply]
    exact b.ne_zero 0 (hnd (b 0) (fun y => by rw [hleft]; rfl))
  have h_eval : B (f (b 0)) (f (b 1)) =
      (c0 0 * c1 1 - c0 1 * c1 0) * B (b 0) (b 1) := by
    rw [h_exp0, h_exp1]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      halt (b 0), halt (b 1), hneg (b 0) (b 1), smul_zero, add_zero, zero_add]
    ring
  have hsim_eval : B (f (b 0)) (f (b 1)) = c * B (b 0) (b 1) := hsim (b 0) (b 1)
  have hcoeff : c0 0 * c1 1 - c0 1 * c1 0 = c := by
    have h := h_eval.symm.trans hsim_eval
    exact mul_right_cancel₀ hβ h
  have hdet : LinearMap.det f = (LinearMap.toMatrix b b f).det := by
    rw [LinearMap.det_toMatrix b f]
  rw [hdet, Matrix.det_fin_two]
  rw [← hcoeff]
  simp only [LinearMap.toMatrix_apply, c0, c1]
  ring

end Similitude


section GaloisLattice

variable {R : Type*} {O : Type} {K : Type} {T : Type*} {V : Type}
  [CommRing R] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra R O]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup T] [Module R T]

/-- The absolute Galois group of `ℚ`. -/
abbrev Gal := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- The Galois action on a stable `K`-subspace `W`. -/
noncomputable def restrictGaloisW
    (ρV : Gal →* Module.End K V) (W : Submodule K V)
    (hW : ∀ (σ : Gal) (x : V), x ∈ W → ρV σ x ∈ W) :
    Gal →* Module.End K W where
  toFun σ :=
    { toFun := fun w => ⟨ρV σ (w : V), hW σ (w : V) w.2⟩
      map_add' := fun x y => Subtype.ext (map_add (ρV σ) (x : V) (y : V))
      map_smul' := fun c x => Subtype.ext (map_smul (ρV σ) c (x : V)) }
  map_one' := by
    ext w
    change ρV 1 (w : V) = (w : V)
    rw [map_one]
    rfl
  map_mul' σ τ := by
    ext w
    change ρV (σ * τ) (w : V) = ρV σ (ρV τ (w : V))
    rw [map_mul]
    rfl

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Algebra R O] in
theorem latticeOf_galois_stable
    (ρV : Gal →* Module.End K V) (ρT : Gal →* Module.End R T) (ι : T →+ V)
    (hι_gal : ∀ (σ : Gal) (x : T), ρV σ (ι x) = ι (ρT σ x))
    (σ : Gal) ⦃v : V⦄ (hv : v ∈ latticeOf (O := O) ι) :
    ρV σ v ∈ latticeOf (O := O) ι := by
  have hle : latticeOf (O := O) ι ≤
      Submodule.comap ((ρV σ).restrictScalars O) (latticeOf (O := O) ι) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change ρV σ (ι x) ∈ latticeOf (O := O) ι
    rw [hι_gal]
    exact Submodule.subset_span ⟨ρT σ x, rfl⟩
  exact hle hv

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Algebra R O] in
theorem periodLattice_galois_stable
    (ρV : Gal →* Module.End K V) (ρT : Gal →* Module.End R T)
    (W : Submodule K V) (ι : T →+ V)
    (hW : ∀ (σ : Gal) (x : V), x ∈ W → ρV σ x ∈ W)
    (hι_gal : ∀ (σ : Gal) (x : T), ρV σ (ι x) = ι (ρT σ x))
    (σ : Gal) ⦃v : W⦄ (hv : v ∈ periodLattice (O := O) W ι) :
    restrictGaloisW ρV W hW σ v ∈ periodLattice (O := O) W ι := by
  change ρV σ (v : V) ∈ latticeOf (O := O) ι
  exact latticeOf_galois_stable ρV ρT ι hι_gal σ hv

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Algebra R O] in
/-- The restricted Galois action on the `O`-lattice `V_O = L_O ∩ W₀`. -/
noncomputable def restrictGaloisO
    (ρV : Gal →* Module.End K V) (ρT : Gal →* Module.End R T)
    (W : Submodule K V) (ι : T →+ V)
    (hW : ∀ (σ : Gal) (x : V), x ∈ W → ρV σ x ∈ W)
    (hι_gal : ∀ (σ : Gal) (x : T), ρV σ (ι x) = ι (ρT σ x)) :
    Gal →* Module.End O (periodLattice (O := O) W ι) where
  toFun σ :=
    ((restrictGaloisW ρV W hW σ).restrictScalars O).restrict
      (periodLattice_galois_stable ρV ρT W ι hW hι_gal σ)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (restrictGaloisW ρV W hW 1) (v : W) = (v : W)
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (restrictGaloisW ρV W hW (σ * τ)) (v : W) =
      (restrictGaloisW ρV W hW σ) ((restrictGaloisW ρV W hW τ) (v : W))
    rw [map_mul]
    rfl


omit [IsFractionRing O K] in
theorem periodLattice_isAdicContinuous
    (ρV : Gal →* Module.End K V) (ρT : Gal →* Module.End R T)
    (W : Submodule K V) (ι : T →+ V)
    (hW : ∀ (σ : Gal) (x : V), x ∈ W → ρV σ x ∈ W)
    (hι_smul : ∀ (r : R) (x : T), ι (r • x) = algebraMap R O r • ι x)
    (hι_gal : ∀ (σ : Gal) (x : T), ρV σ (ι x) = ι (ρT σ x))
    (r : R) (hr : algebraMap R O r ∈ IsLocalRing.maximalIdeal O)
    (hcont : ∀ m : ℕ, ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧
        ∀ σ : Gal, (∀ x ∈ L, σ x = x) → ∀ x : T,
          ∃ y : T, ρT σ x - x = (r ^ m) • y) :
    GaloisActionIsAdicContinuous O
      (restrictGaloisO ρV ρT W ι hW hι_gal) := by
  classical
  intro m
  obtain ⟨L, hLfin, hfix⟩ := hcont m
  refine ⟨L, hLfin, fun σ hσ => ?_⟩
  intro v
  let rO : O := algebraMap R O r
  let cO : O := rO ^ m
  have hcO : cO ∈ IsLocalRing.maximalIdeal O ^ m := Ideal.pow_mem_pow hr m
  let Lsub : Submodule O V := latticeOf (O := O) ι
  have hQ : Lsub ≤ Submodule.comap
      (((ρV σ).restrictScalars O) - LinearMap.id) (cO • Lsub) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change ρV σ (ι t) - ι t ∈ cO • Lsub
    obtain ⟨y, hy⟩ := hfix σ hσ t
    have hdiff : ρV σ (ι t) - ι t = ι (ρT σ t - t) := by
      rw [hι_gal]
      exact (map_sub ι (ρT σ t) t).symm
    have hstep : ι (ρT σ t - t) = cO • ι y := by
      rw [hy, hι_smul]
      dsimp [cO, rO]
      rw [map_pow]
    have hyL : ι y ∈ Lsub := Submodule.subset_span ⟨y, rfl⟩
    rw [hdiff, hstep]
    exact Submodule.smul_mem_pointwise_smul (ι y) cO Lsub hyL
  have hvmem : ((v : W) : V) ∈ Lsub := v.2
  have hQv : ρV σ ((v : W) : V) - ((v : W) : V) ∈ cO • Lsub :=
    (Submodule.mem_comap.mp (hQ hvmem))
  obtain ⟨l, hlL, hcl⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hQv
  have hdiffW : ρV σ ((v : W) : V) - ((v : W) : V) ∈ W :=
    W.sub_mem (hW σ ((v : W) : V) (v : W).2) (v : W).2
  by_cases hcK : algebraMap O K cO = 0
  · have hzero : cO • l = 0 := by
      rw [show cO • l = (algebraMap O K cO) • l from
        (IsScalarTower.algebraMap_smul K cO l).symm, hcK, zero_smul]
    have hdiff0 : ρV σ ((v : W) : V) - ((v : W) : V) = 0 := by
      rw [← hcl]
      exact hzero
    have hdiffVO : restrictGaloisO ρV ρT W ι hW hι_gal σ v - v = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change ρV σ ((v : W) : V) - ((v : W) : V) = 0
      exact hdiff0
    rw [hdiffVO]
    exact Submodule.zero_mem _
  · have hclW : cO • l ∈ W := by
      rw [hcl]
      exact hdiffW
    have hlW : l ∈ W := by
      have hc_smul : cO • l = (algebraMap O K cO) • l :=
        (IsScalarTower.algebraMap_smul K cO l).symm
      have hinv := W.smul_mem (algebraMap O K cO)⁻¹ hclW
      change (algebraMap O K cO)⁻¹ • (cO • l) ∈ W at hinv
      rw [hc_smul, smul_smul, inv_mul_cancel₀ hcK, one_smul] at hinv
      exact hinv
    let lVO : periodLattice (O := O) W ι := ⟨⟨l, hlW⟩, hlL⟩
    have hdiff_eq : restrictGaloisO ρV ρT W ι hW hι_gal σ v - v = cO • lVO := by
      apply Subtype.ext
      apply Subtype.ext
      change ρV σ ((v : W) : V) - ((v : W) : V) = cO • l
      exact hcl.symm
    rw [hdiff_eq]
    exact Submodule.smul_mem_smul hcO Submodule.mem_top


section LatticeEnd

variable {O K W : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]

omit [IsDiscreteValuationRing O] in
private theorem extendOfIsLattice_repr
    (VO : Submodule O W) [Submodule.IsLattice K VO]
    {ι : Type*} [Fintype ι] (bO : Module.Basis ι O VO) (z : VO) (i : ι) :
    (Module.Basis.extendOfIsLattice K bO).repr (z : W) i =
      algebraMap O K (bO.repr z i) := by
  classical
  have : Module.IsTorsionFree O K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O K)
  have hz : (z : W) =
      ∑ j, algebraMap O K (bO.repr z j) • Module.Basis.extendOfIsLattice K bO j := by
    conv_lhs => rw [← bO.sum_repr z]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.Basis.extendOfIsLattice_apply]
    rw [algebraMap_smul, Submodule.coe_smul_of_tower]
  rw [hz, Module.Basis.repr_sum_self]

/-- The determinant of an `O`-linear endomorphism of a lattice is the
determinant of its extension to the ambient `K`-space. -/
theorem algebraMap_det_eq_det_of_lattice
    (VO : Submodule O W) [Submodule.IsLattice K VO]
    (fO : Module.End O VO) (fW : Module.End K W)
    (hcompat : ∀ x : VO, (fW (x : W) : W) = (fO x : W)) :
    algebraMap O K (LinearMap.det fO) = LinearMap.det fW := by
  classical
  have : Module.IsTorsionFree O K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O K)
  have : Module.Free O VO := Submodule.IsLattice.free K VO
  let bO := Module.Free.chooseBasis O VO
  let bK := Module.Basis.extendOfIsLattice K bO
  have hmat : LinearMap.toMatrix bK bK fW =
      (LinearMap.toMatrix bO bO fO).map (algebraMap O K) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    have hbj : bK j = (bO j : W) := Module.Basis.extendOfIsLattice_apply K bO j
    have hf : fW (bK j) = (fO (bO j) : W) := by
      rw [hbj]
      exact hcompat (bO j)
    rw [hf]
    exact extendOfIsLattice_repr VO bO (fO (bO j)) i
  calc
    algebraMap O K (LinearMap.det fO)
        = algebraMap O K (LinearMap.toMatrix bO bO fO).det := by
          rw [LinearMap.det_toMatrix bO fO]
    _ = ((LinearMap.toMatrix bO bO fO).map (algebraMap O K)).det := by
          rw [RingHom.map_det, RingHom.mapMatrix_apply]
    _ = (LinearMap.toMatrix bK bK fW).det := by rw [hmat]
    _ = LinearMap.det fW := LinearMap.det_toMatrix bK fW


omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
/-- A quadratic relation for the extension of an `O`-linear endomorphism of a
lattice to the ambient `K`-space descends to the lattice. -/
theorem lattice_quadratic_of_K
    (VO : Submodule O W) [Submodule.IsLattice K VO]
    (fO : Module.End O VO) (fW : Module.End K W)
    (hcompat : ∀ x : VO, (fW (x : W) : W) = (fO x : W))
    (tO dO : O)
    (hqK : ∀ x : W,
      fW (fW x) - (algebraMap O K tO) • fW x + (algebraMap O K dO) • x = 0) :
    fO * fO - tO • fO + algebraMap O (Module.End O VO) dO = 0 := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := hqK (x : W)
  have hcompat' : (fW (x : W) : W) = (fO x : W) := hcompat x
  have h2 : fW (fW (x : W)) = ((fO (fO x) : VO) : W) := by
    rw [hcompat']
    exact hcompat (fO x)
  have hcoeeq : ((fO * fO - tO • fO + algebraMap O (Module.End O VO) dO) x : W) =
      ((fO * fO) x : W) - ((tO • fO) x : W) +
        ((algebraMap O (Module.End O VO) dO) x : W) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Submodule.coe_sub, Submodule.coe_add]
  change ((fO * fO - tO • fO + algebraMap O (Module.End O VO) dO) x : W) = 0
  rw [hcoeeq, Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.smul_apply]
  simp only [Submodule.coe_smul_of_tower]
  have hsmul : (algebraMap O K tO) • (fW (x : W)) = tO • (fW (x : W)) :=
    IsScalarTower.algebraMap_smul K tO (fW (x : W))
  have hsmul2 : (algebraMap O K dO) • (x : W) = dO • (x : W) :=
    IsScalarTower.algebraMap_smul K dO (x : W)
  rw [← h2, ← hcompat', ← hsmul, ← hsmul2]
  exact hx


/-- Characteristic polynomial of an `O`-lattice Frobenius from its quadratic
relation and determinant over `K`. -/
theorem charpoly_eq_of_lattice_data
    (VO : Submodule O W) [Submodule.IsLattice K VO]
    (fO : Module.End O VO) (fW : Module.End K W)
    (hcompat : ∀ x : VO, (fW (x : W) : W) = (fO x : W))
    (hf : IsUnit fO) (hfin : Module.finrank O VO = 2)
    (tO dO : O)
    (hqK : ∀ x : W,
      fW (fW x) - (algebraMap O K tO) • fW x + (algebraMap O K dO) • x = 0)
    (hdetK : LinearMap.det fW = algebraMap O K dO) :
    fO.charpoly = Polynomial.X ^ 2 - Polynomial.C tO * Polynomial.X + Polynomial.C dO := by
  have hqO := lattice_quadratic_of_K VO fO fW hcompat tO dO hqK
  have hdetO : LinearMap.det fO = dO := by
    apply IsFractionRing.injective O K
    rw [algebraMap_det_eq_det_of_lattice VO fO fW hcompat, hdetK]
  exact LinearMap.charpoly_eq_of_quadratic_of_det hfin fO hf tO dO hqO hdetO

end LatticeEnd

end GaloisLattice

end AlternateRankTwo

end ModularCurve

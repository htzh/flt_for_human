/-
The forward direction of Abel's theorem: the divisor of a function has a period for its
Abel–Jacobi value.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's. Pin source
wired below.

Row `abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` is the pin's `245`, in the coordinate
spelling: for a basis of first-kind differentials, the Abel–Jacobi vector of a principal divisor is
a period. Its proof splits a principal divisor `D = div f` as

`D = (Z f 0 - Z f 1) - (Z f⁻¹ 0 - Z f⁻¹ 1)`

with `Z g t` the divisor of the fibre of `g` over `t` — the divisor `max (ord (g - t)) 0` — and each
of the two summands is a difference of fibre divisors over a *connected* parameter space, so each is
a period by `eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice`
(`AbelJacobi/FibreSumConstancy.lean`) and the connectedness of `ℂ`.

The uniform row `abelJacobi_divisorOf_mem_periodLattice` is basis-free and stated with the single
datum `[IsFunctionField ℂ F]`: it is the reserve's `(C₀)`. It follows from the pin's row by
evaluating on the basis `firstKindBasis` and translating the coordinate lattice membership with
`abelJacobiDiv_apply_basis` (`AbelJacobi/FrameExistence.lean`) and
`map_coordinates_periodLattice` (`AbelJacobi/PeriodLatticeReal.lean`), whose coordinate map is
injective on the dual.

Reused, not re-proved: `Place.ord_neg`, `Place.ord_mul`, `Place.ord_inv`,
`Place.ord_algebraMap_base` (`Defs/PlacesOverDVR.lean`, `P1/EnginePrelude.lean`),
`Place.ord_neg_of_not_mem`, `Place.mem_of_ord_nonneg` (`Defs/PushPull.lean`),
`HasPrincipalDivisors.exists_divisor` (`Defs/Divisor.lean`),
`AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice`
(`AbelJacobi/FibreSumConstancy.lean`).

The reserve's `AbelJacobi.divisorOf` is homed here at `AlgebraicCurve.divisorOf`, beside the other
basis-free rows of `AbelJacobi/Surface.lean`; the reserve's copy is a definition with the same body,
so the two statements agree definitionally.

spec-pin: Theorems/Thm_AlgebraicCurve_abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.FibreSumConstancy
public import FLTForHuman.AlgebraicCurve.AbelJacobi.FrameExistence
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeReal
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlacesOverDVR

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace AbelNecessityProof

/-- Along a connected parameter space, a family whose values are eventually equal to one another
at every point has all its pairwise differences in a fixed subgroup. -/
theorem sub_mem_of_eventually_sub_mem {X M : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [AddCommGroup M] (L : AddSubgroup M) (φ : X → M)
    (h : ∀ x₀ : X, ∀ᶠ x in 𝓝 x₀, φ x - φ x₀ ∈ L) (x y : X) : φ x - φ y ∈ L := by
  let S : Set X := {x | φ x - φ y ∈ L}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with x' hx'
    have : φ x' - φ y = (φ x' - φ x) + (φ x - φ y) := by abel
    show φ x' - φ y ∈ L
    rw [this]
    exact L.add_mem hx' hx
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with x' hx' hxS
    apply hx
    have : φ x - φ y = (φ x' - φ y) - (φ x' - φ x) := by abel
    show φ x - φ y ∈ L
    rw [this]
    exact L.sub_mem hxS hx'
  have hy : y ∈ S := by
    show φ y - φ y ∈ L
    rw [sub_self]
    exact L.zero_mem
  have hS : S = Set.univ := by
    rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h0 | h1
    · exact absurd (h0 ▸ hy : y ∈ (∅ : Set X)) (Set.notMem_empty y)
    · exact h1
  have hx : x ∈ S := by rw [hS]; exact Set.mem_univ x
  exact hx

section Algebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- An element of order one is not a unit, so `1 - f` has order zero. -/
private theorem ord_one_sub_eq_zero_of_pos (v : Place K F) {f : F} (h : 0 < v.ord f) :
    v.ord (1 - f) = 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h
  have hf : f ∈ v.toValuationSubring := Place.mem_of_ord_nonneg v hf0 h.le
  have hnu : ¬IsUnit (⟨f, hf⟩ : v.toValuationSubring) := by
    rintro ⟨u, hu⟩
    have := v.ord_coe_unit u
    rw [hu] at this
    exact absurd this (ne_of_gt h)
  obtain ⟨u, hu⟩ :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mem_nonunits_iff.2 hnu)
  have := v.ord_coe_unit u
  rw [hu] at this
  exact this

/-- An element of negative order keeps its order when one is subtracted. -/
private theorem ord_sub_one_of_neg (v : Place K F) {f : F} (h : v.ord f < 0) :
    v.ord (f - 1) = v.ord f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h
  have hinv : 0 < v.ord f⁻¹ := by rw [Place.ord_inv]; omega
  have h1 : f - 1 = f * (1 - f⁻¹) := by field_simp
  have hne : (1 - f⁻¹) ≠ 0 := by
    intro h0
    have := ord_one_sub_eq_zero_of_pos v hinv
    rw [h0] at this
    have h2 : (1 : F) = f⁻¹ := sub_eq_zero.1 h0
    rw [← h2] at hinv
    simp at hinv
  rw [h1, Place.ord_mul v hf0 hne, ord_one_sub_eq_zero_of_pos v hinv, add_zero]

/-- The fibre divisor of `f` over `1` and that of `f⁻¹` over `1` agree. -/
theorem max_ord_sub_one_eq (v : Place K F) (f : F) :
    max (v.ord (f - 1)) 0 = max (v.ord (f⁻¹ - 1)) 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne f 1 with rfl | hf1
  · simp
  have hsub : f - 1 ≠ 0 := sub_ne_zero.2 hf1
  have hkey : v.ord (f⁻¹ - 1) = v.ord (f - 1) - v.ord f := by
    have h1 : f⁻¹ - 1 = -(f - 1) * f⁻¹ := by field_simp; ring
    rw [h1, Place.ord_mul v (neg_ne_zero.2 hsub) (inv_ne_zero hf0), Place.ord_neg, Place.ord_inv]
    ring
  rw [hkey]
  rcases lt_trichotomy (v.ord f) 0 with hlt | heq | hgt
  · rw [ord_sub_one_of_neg v hlt]
    simp only [sub_self]
    rw [max_eq_right hlt.le, max_self]
  · rw [heq, sub_zero]
  · have h0 : v.ord (f - 1) = 0 := by
      rw [← Place.ord_neg, neg_sub]
      exact ord_one_sub_eq_zero_of_pos v hgt
    rw [h0]
    simp only [zero_sub, max_self]
    rw [max_eq_right]
    omega

variable [HasPrincipalDivisors K F]

open Classical in
/-- The divisor of the fibre of `g` over `0`, read as the positive part of the divisor of `g`. -/
def zeroDivisor (g : F) : Divisor K F :=
  if hg : g = 0 then 0 else (HasPrincipalDivisors.exists_divisor (K := K) g hg).choose ⊔ 0

/-- Its values are the positive parts of the orders. -/
theorem zeroDivisor_apply (g : F) (v : Place K F) :
    zeroDivisor (K := K) g v = max (v.ord g) 0 := by
  classical
  unfold zeroDivisor
  split_ifs with hg
  · subst hg
    simp
  · rw [Finsupp.sup_apply, (HasPrincipalDivisors.exists_divisor (K := K) g hg).choose_spec.1 v]
    rfl

end Algebra

end AbelNecessityProof

open AbelNecessityProof in
/-- **Forward Abel, in the pin's coordinate spelling.**  For a family of regular differentials and
a principal divisor, the Abel–Jacobi vector of the divisor is a period. -/
theorem abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal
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
    {n : ℕ} (b : Fin n → ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (D : Divisor ℂ F) (hD : Divisor.IsPrincipal D) :
    abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ D ∈ pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
  obtain ⟨f, hf0, hDf⟩ := hD
  set b' : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hb'
  set Λ := pathPeriodLattice b' with hΛ
  set AJ := abelJacobiDiv b' P₀ with hAJ

  let Z : F → ℂ → Divisor ℂ F := fun g t => zeroDivisor (g - algebraMap ℂ F t)
  have hZ : ∀ (g : F) (t : ℂ) (v : Place ℂ F),
      Z g t v = max (v.ord (g - algebraMap ℂ F t)) 0 := fun g t v => zeroDivisor_apply _ _

  have hconst : ∀ (g : F) (t s : ℂ), AJ (Z g t) - AJ (Z g s) ∈ Λ := fun g =>
    sub_mem_of_eventually_sub_mem Λ.toAddSubgroup (fun t => AJ (Z g t)) fun t₀ =>
      eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice F hfg hF b P₀ g (Z g) (hZ g) t₀

  have hD1 : D = Z f 0 - Z f⁻¹ 0 := by
    ext v
    rw [Finsupp.sub_apply, hZ, hZ, hDf v, map_zero, sub_zero, sub_zero, Place.ord_inv]
    rcases le_total 0 (v.ord f) with h | h
    · rw [max_eq_left h, max_eq_right (by omega)]
      ring
    · rw [max_eq_right h, max_eq_left (by omega)]
      ring
  have hD2 : Z f 1 = Z f⁻¹ 1 := by
    ext v
    rw [hZ, hZ, map_one]
    exact max_ord_sub_one_eq v f
  have hsplit : AJ D = -(AJ (Z f 1) - AJ (Z f 0)) + (AJ (Z f⁻¹ 1) - AJ (Z f⁻¹ 0)) := by
    rw [hD1, map_sub, hD2]
    abel
  show AJ D ∈ Λ
  rw [hsplit]
  exact Λ.add_mem (Λ.neg_mem (hconst f 1 0)) (hconst f⁻¹ 1 0)

/-! ## The uniform row -/

section Uniform

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- The divisor of a nonzero function, as a divisor: the values are determined, so the choice is
immaterial.  Basis-free companion of `AbelNecessityProof.zeroDivisor`. -/
def divisorOf (f : F) (hf : f ≠ 0) : Divisor ℂ F :=
  (HasPrincipalDivisors.exists_divisor f hf).choose

/-- Its values are the orders of the function. -/
theorem divisorOf_apply (f : F) (hf : f ≠ 0) (v : Place ℂ F) : divisorOf f hf v = v.ord f :=
  (HasPrincipalDivisors.exists_divisor f hf).choose_spec.1 v

/-- **(C₀) Forward Abel: the divisor of a function has a period for its Abel–Jacobi value.** -/
theorem abelJacobi_divisorOf_mem_periodLattice (P₀ : Place ℂ F) (f : F) (hf : f ≠ 0) :
    abelJacobi P₀ (divisorOf f hf) ∈ periodLattice F := by
  classical
  set D : Divisor ℂ F := divisorOf f hf with hDdef
  have hD : Divisor.IsPrincipal D := ⟨f, hf, fun v => divisorOf_apply f hf v⟩
  let b : Module.Basis (Fin (Module.finrank ℂ (FirstKind F))) ℂ (FirstKind F) := firstKindBasis (F := F)
  have hrow : abelJacobiDiv (fun j => (b j : Ω[F⁄ℂ])) P₀ D ∈
      pathPeriodLattice (fun j => (b j : Ω[F⁄ℂ])) :=
    abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal F
      (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) (chartsRead F) b P₀ D hD
  have hinj : Function.Injective (coordinatesOfBasis b) := by
    intro u v huv
    have h0 : u - v = 0 := by
      refine Module.Basis.ext b (f₁ := u - v) (f₂ := 0) fun i => ?_
      have hi : u (b i) = v (b i) := congrFun huv i
      simpa using sub_eq_zero.mpr hi
    exact sub_eq_zero.mp h0
  have hcoord : coordinatesOfBasis b (abelJacobi P₀ D) =
      abelJacobiDiv (fun j => (b j : Ω[F⁄ℂ])) P₀ D := by
    funext i
    rw [abelJacobiDiv_apply_basis]
    rfl
  have hrow' : coordinatesOfBasis b (abelJacobi P₀ D) ∈
      pathPeriodLattice (fun j => (b j : Ω[F⁄ℂ])) := by
    rw [hcoord]
    exact hrow
  rw [← map_coordinates_periodLattice b] at hrow'
  obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp hrow'
  have hx' : x = abelJacobi P₀ D := hinj hxe
  rwa [hx'] at hx

end Uniform

end AlgebraicCurve

/-
# The modular mouth without `Path`

The route to `Pic⁰(X_H(M)) ≅ Dual(SH) ⧸ ΛH` that avoids `AlgebraicCurve.Path`, `pathIntegral` and
the curve's `periodLattice`: the segment functional `∫_I^τ` and its period sum in the exponent, the
decomposition of a divisor into a function divisor plus the `mapDomain` of an exponent of `ℍ`, and
the Abel–Jacobi map on `Pic⁰(X_H(M))`, bijective once Abel's theorem at `X_H` is granted in both
directions.

The `ℓ`-Hecke row on divisors, `exists_mapDomain_heckeDivHBar`, is the pin's
`ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`
(`FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean`), read in the segment-functional
spelling of this module.
-/
import Reserve.AbelJacobi.Uniformization
import FLTForHuman.ModularCurve.Period.HeckeAbelJacobi

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace AbelJacobi
namespace Mouth

section Vocabulary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The complex-place dictionary of `X_H(M)`: a `ℍ`-indexed family of places of the function field,
with its ramification indices and its order law. -/
abbrev placeDictionary :=
  ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (ModularCurve.xHFunctionField M H)

/-- The segment period functional `∫_I^τ`. -/
abbrev segAt (τ : UpperHalfPlane) : Module.Dual ℂ (SH M H) :=
  ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ

end Vocabulary

section Endpoints

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

omit [NeZero M] in
/-- The segment period vanishes on a degenerate segment. -/
theorem periodAlongOf_self (τ : UpperHalfPlane) (f : SH M H) :
    ModularCurve.periodAlongOf (CohCarrier.GammaH M H) τ τ f = 0 := by
  rw [ModularCurve.periodAlongOf_apply]
  simp

/-- The segment period is additive in its endpoints. -/
theorem periodAlongOf_endpoints (f : SH M H) (a b c : UpperHalfPlane) :
    ModularCurve.periodAlongOf (CohCarrier.GammaH M H) b c f =
      ModularCurve.periodAlongOf (CohCarrier.GammaH M H) a c f -
        ModularCurve.periodAlongOf (CohCarrier.GammaH M H) a b f := by
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf (CohCarrier.GammaH M H) f
  rw [ModularCurve.periodAlongOf_eq_sub _ f hF.1 b c,
    ModularCurve.periodAlongOf_eq_sub _ f hF.1 a c,
    ModularCurve.periodAlongOf_eq_sub _ f hF.1 a b]
  ring

end Endpoints

section PeriodSum

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- The period sum `Σ τ ↦ c τ` as an additive map of the exponent `c`. -/
def periodSum : (UpperHalfPlane →₀ ℤ) →+ Module.Dual ℂ (SH M H) :=
  Finsupp.liftAddHom fun τ =>
    { toFun := fun n => n • segAt M H τ
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }

omit [NeZero M] in
/-- The period sum of an exponent is the sum of its coefficients times the segment functionals. -/
theorem periodSum_apply (c : UpperHalfPlane →₀ ℤ) :
    periodSum c = c.sum fun τ n => n • segAt M H τ := rfl

omit [NeZero M] in
/-- The period sum of a one-point exponent is the corresponding multiple of the segment
functional. -/
theorem periodSum_single (τ : UpperHalfPlane) (n : ℤ) :
    periodSum (Finsupp.single τ n) = n • segAt M H τ := by
  rw [periodSum_apply, Finsupp.sum_single_index (by simp)]

/-- The segment functional of a two-point divisor is the difference of its two segment
functionals. -/
theorem periodAlongOf_eq_periodSum (a b : UpperHalfPlane) :
    ModularCurve.periodAlongOf (CohCarrier.GammaH M H) a b =
      periodSum (Finsupp.single b 1 - Finsupp.single a 1) := by
  rw [map_sub, periodSum_single, periodSum_single, one_zsmul, one_zsmul]
  ext f
  rw [LinearMap.sub_apply, periodAlongOf_endpoints f UpperHalfPlane.I a b]

omit [NeZero M] in
/-- The segment functional vanishes at the base point. -/
theorem segAt_I : segAt M H UpperHalfPlane.I = 0 := by
  ext f
  rw [segAt, LinearMap.zero_apply]
  exact periodAlongOf_self UpperHalfPlane.I f

end PeriodSum

section Assembly

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

variable (D : placeDictionary M H)

/-- The modular function `j` is a transcendental generator of the function field of `X_H(M)` of
finite degree over `ℂ`; it is the ratio `E₄³/Δ` of integral `q`-expansions of common weight. -/
theorem exists_jH_fin :
    ∃ j : XH M H, (j : LaurentSeries ℂ) = ModularCurve.jqModC ℂ ∧ Transcendental ℂ j ∧
      FiniteDimensional (↥(IntermediateField.adjoin ℂ ({j} : Set (XH M H)))) (XH M H) := by
  have hEE : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)
      = ModularCurve.qExpFunctionFieldC ℂ (CohCarrier.GammaH M H) :=
    ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq ℂ (CohCarrier.GammaH M H)
  let jb : XH M H := ⟨ModularCurve.jqModC ℂ, by
    rw [hEE]
    exact ModularCurve.intFormRatiosC_subset ℂ (CohCarrier.GammaH M H)
      (ModularCurve.jqModC_mem_intFormRatiosC ℂ (CohCarrier.GammaH M H))⟩
  have hjb : (jb : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl
  obtain ⟨htr, hfd⟩ :=
    ModularCurve.transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      (K := ℂ) (Γ := CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H) jb hjb
  exact ⟨jb, hjb, htr, hfd⟩

/-- `X_H(M)` is a curve over `ℂ`. -/
theorem isCurveOver_XH : IsCurveOver ℂ (XH M H) := by
  obtain ⟨j, -, htr, hfd⟩ := exists_jH_fin M H
  exact AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr hfd

/-- Hence `X_H(M)` has principal divisors of degree zero. -/
theorem hasPrincipalDivisors_XH : HasPrincipalDivisors ℂ (XH M H) := by
  have hcov : IsCurveOver ℂ (XH M H) := isCurveOver_XH M H
  exact IsCurveOver.hasPrincipalDivisors

/-- There is a function of `X_H(M)` whose `q`-expansion is `j`. -/
theorem exists_jH : ∃ jH : XH M H, (jH : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := by
  obtain ⟨j, hjq, -, -⟩ := exists_jH_fin M H
  exact ⟨j, hjq⟩

/-- Only finitely many places of `X_H(M)` fail to be integral at `j`: these are the cusps. -/
theorem exists_finset_cusps (jH : XH M H) (hj : (jH : LaurentSeries ℂ) = ModularCurve.jqModC ℂ) :
    ∃ S : Finset (Place ℂ (XH M H)), ∀ v : Place ℂ (XH M H), jH ∉ v.toValuationSubring → v ∈ S := by
  obtain ⟨j0, hjc, htr, -⟩ := exists_jH_fin M H
  have hjeq : jH = j0 := Subtype.ext (hj.trans hjc.symm)
  have htrH : Transcendental ℂ jH := hjeq ▸ htr
  have hne : jH ≠ 0 := htrH.ne_zero
  have hpd : HasPrincipalDivisors ℂ (XH M H) := hasPrincipalDivisors_XH M H
  obtain ⟨D0, hD0, -⟩ :=
    HasPrincipalDivisors.exists_divisor (K := ℂ) (F := XH M H) jH hne
  refine ⟨D0.support, fun v hv => Finsupp.mem_support_iff.mpr (fun h0 => hv ?_)⟩
  exact (v.mem_iff_ord_nonneg hne).mpr (by rw [← hD0 v, h0])

omit [NeZero M] in
/-- On a finite set of places that are all of the form `pt τ`, a divisor is the `mapDomain` of an
exponent of `ℍ`. -/
theorem exists_c_of_support_eq (m : Place ℂ (XH M H) → ℤ) :
    ∀ W : Finset (Place ℂ (XH M H)), (∀ v ∈ W, ∃ τ, D.pt τ = v) →
      ∃ c : UpperHalfPlane →₀ ℤ, ∀ v, Finsupp.mapDomain D.pt c v = if v ∈ W then m v else 0 := by
  classical
  intro W
  induction W using Finset.induction with
  | empty =>
    intro _
    exact ⟨0, fun v => by simp⟩
  | insert a W ha ih =>
    intro hW
    obtain ⟨τ₀, hτ₀⟩ := hW a (Finset.mem_insert_self a W)
    obtain ⟨c, hc⟩ := ih (fun v hv => hW v (Finset.mem_insert_of_mem hv))
    refine ⟨c + Finsupp.single τ₀ (m a), fun v => ?_⟩
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.mapDomain_single, hτ₀, hc v]
    by_cases hv : v = a
    · subst hv
      rw [ite_eq_right ha, ite_eq_left (Finset.mem_insert_self v W), Finsupp.single_eq_same]
      ring
    · rw [Finsupp.single_eq_of_ne hv]
      by_cases hvW : v ∈ W
      · rw [ite_eq_left hvW, ite_eq_left (Finset.mem_insert_of_mem hvW)]
        ring
      · rw [ite_eq_right hvW, ite_eq_right (by simp [hv, hvW])]
        ring

/-- Every divisor of `X_H(M)` is a function divisor plus the `mapDomain` of an exponent of `ℍ`. -/
theorem exists_decomp (jH : XH M H) (hj : (jH : LaurentSeries ℂ) = ModularCurve.jqModC ℂ)
    (E : Divisor ℂ (XH M H)) :
    ∃ (x : XH M H) (c : UpperHalfPlane →₀ ℤ), x ≠ 0 ∧
      ∀ v : Place ℂ (XH M H), E v = v.ord x + Finsupp.mapDomain D.pt c v := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_cusps M H jH hj
  obtain ⟨x, hx, hxord⟩ :=
    Place.exists_forall_ord_eq (K := ℂ) (F := XH M H) S (fun v => E v)
  have hpd : HasPrincipalDivisors ℂ (XH M H) := hasPrincipalDivisors_XH M H
  obtain ⟨Dx, hDx, -⟩ :=
    HasPrincipalDivisors.exists_divisor (K := ℂ) (F := XH M H) x hx
  let W : Finset (Place ℂ (XH M H)) := (E.support ∪ Dx.support).filter (fun v => v ∉ S)
  have hW : ∀ v ∈ W, ∃ τ, D.pt τ = v := by
    intro v hv
    have hvS : v ∉ S := (Finset.mem_filter.mp hv).2
    have hmem : jH ∈ v.toValuationSubring := by
      by_contra hcon
      exact hvS (hS v hcon)
    exact ModularCurve.ComplexPlaceDictionaryOf.exists_pt_eq_of_mem (CohCarrier.GammaH M H)
      (CohCarrier.translation_mem_GammaH M H) (ModularCurve.xHFunctionField M H) rfl D v jH hj hmem
  obtain ⟨c, hc⟩ := exists_c_of_support_eq M H D (fun v => E v - v.ord x) W hW
  refine ⟨x, c, hx, fun v => ?_⟩
  rw [hc v]
  by_cases hv : v ∈ W
  · rw [ite_eq_left hv]; ring
  · rw [ite_eq_right hv, add_zero]
    by_cases hvS : v ∈ S
    · exact (hxord v hvS).symm
    · have h1 : E v = 0 := by
        by_contra hne
        exact hv (Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne), hvS⟩)
      have h2 : Dx v = 0 := by
        by_contra hne
        exact hv (Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne), hvS⟩)
      rw [h1, ← hDx v, h2]

/-- The degree of the `mapDomain` of an exponent is the sum of its coefficients, since every place
of `X_H(M)` has degree one. -/
theorem degree_mapDomain_pt (c : UpperHalfPlane →₀ ℤ) :
    Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = c.sum fun _ n => n := by
  obtain ⟨j, -, htr, hfd⟩ := exists_jH_fin M H
  have halg : Algebra.IsAlgebraic (↥(IntermediateField.adjoin ℂ ({j} : Set (XH M H)))) (XH M H) :=
    Algebra.IsAlgebraic.of_finite _ _
  have hdeg1 : ∀ v : Place ℂ (XH M H), v.deg = 1 := fun v =>
    Place.deg_eq_one_of_isAlgebraic_adjoin (K := ℂ) j v
  have hdegree : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) =
      (Finsupp.mapDomain D.pt c).sum (fun v n => n * (v.deg : ℤ)) := by
    rw [Divisor.degree_eq_sum, Finsupp.sum]
  rw [hdegree, Finsupp.sum_mapDomain_index (fun b => by simp) (fun b m₁ m₂ => by simp [add_mul])]
  simp [hdeg1]

omit [NeZero M] in
/-- Two decompositions of the same divisor have period sums differing by a period. The hypothesis
`hC0` is Abel's theorem at `X_H` forward: a principal divisor has a period as its segment
functional, owed by the `ℍ` engine. -/
theorem periodSum_sub_mem_periodLattice_of_decomp
    (hC0 : ∀ c : UpperHalfPlane →₀ ℤ,
      Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) → periodSum c ∈ ΛH M H)
    {E : Divisor ℂ (XH M H)} {x : XH M H} {c : UpperHalfPlane →₀ ℤ}
    (hx : x ≠ 0) (h : ∀ v : Place ℂ (XH M H), E v = v.ord x + Finsupp.mapDomain D.pt c v)
    {y : XH M H} {c' : UpperHalfPlane →₀ ℤ} (hy : y ≠ 0)
    (h' : ∀ v : Place ℂ (XH M H), E v = v.ord y + Finsupp.mapDomain D.pt c' v) :
    periodSum c - periodSum c' ∈ ΛH M H := by
  have hp : Divisor.IsPrincipal (Finsupp.mapDomain D.pt (c' - c) : Divisor ℂ (XH M H)) := by
    refine ⟨x / y, div_ne_zero hx hy, fun v => ?_⟩
    rw [Finsupp.mapDomain_sub, Finsupp.sub_apply, Place.ord_div v hx hy]
    have h1 := h v
    have h2 := h' v
    linarith
  have hkey := hC0 (c' - c) hp
  rw [map_sub] at hkey
  simpa [neg_sub] using neg_mem hkey

/-- The Abel–Jacobi map `Pic⁰(X_H(M)) → Dual(SH) ⧸ ΛH` is bijective. The hypotheses are Abel's
theorem at `X_H` in both directions, owed by the `ℍ` engine: `hC0` sends principal divisors to
periods, `hC1` sends degree-zero divisors with a period to principal divisors. -/
theorem exists_abelJacobi_bijective
    (hC0 : ∀ c : UpperHalfPlane →₀ ℤ,
      Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) → periodSum c ∈ ΛH M H)
    (hC1 : ∀ c : UpperHalfPlane →₀ ℤ,
      Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 →
        periodSum c ∈ ΛH M H →
          Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :
    ∃ v : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H), Function.Bijective v := by
  classical
  obtain ⟨jH, hjq, -, -⟩ := exists_jH_fin M H
  have hpd : HasPrincipalDivisors ℂ (XH M H) := hasPrincipalDivisors_XH M H
  have hex : ∀ E : Divisor.degZero (K := ℂ) (F := XH M H),
      ∃ (x : XH M H) (c : UpperHalfPlane →₀ ℤ), x ≠ 0 ∧
        ∀ v : Place ℂ (XH M H), (E : Divisor ℂ (XH M H)) v
          = v.ord x + Finsupp.mapDomain D.pt c v :=
    fun E => exists_decomp M H D jH hjq E
  let X : Divisor.degZero (K := ℂ) (F := XH M H) → XH M H := fun E => (hex E).choose
  let C : Divisor.degZero (K := ℂ) (F := XH M H) → (UpperHalfPlane →₀ ℤ) :=
    fun E => (hex E).choose_spec.choose
  have hX : ∀ E, X E ≠ 0 := fun E => (hex E).choose_spec.choose_spec.1
  have hC : ∀ (E : Divisor.degZero (K := ℂ) (F := XH M H)) (v : Place ℂ (XH M H)),
      (E : Divisor ℂ (XH M H)) v = v.ord (X E) + Finsupp.mapDomain D.pt (C E) v :=
    fun E => (hex E).choose_spec.choose_spec.2
  let ψ : Divisor.degZero (K := ℂ) (F := XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H) :=
  { toFun := fun E => Submodule.Quotient.mk (p := ΛH M H) (periodSum (C E))
    map_zero' := by
      have hb := periodSum_sub_mem_periodLattice_of_decomp M H D hC0 (x := X 0) (hx := hX 0)
        (h := hC 0) (y := 1) (c' := 0) (hy := one_ne_zero) (h' := fun v => by
          show (0 : Divisor ℂ (XH M H)) v = v.ord (1 : XH M H)
            + Finsupp.mapDomain D.pt (0 : UpperHalfPlane →₀ ℤ) v
          simp)
      rw [map_zero, sub_zero] at hb
      exact Submodule.Quotient.mk_eq_zero (ΛH M H) |>.mpr hb
    map_add' := by
      intro E₁ E₂
      have hb := periodSum_sub_mem_periodLattice_of_decomp M H D hC0 (x := X (E₁ + E₂))
        (hx := hX (E₁ + E₂)) (h := hC (E₁ + E₂)) (y := X E₁ * X E₂) (c' := C E₁ + C E₂)
        (hy := mul_ne_zero (hX E₁) (hX E₂)) (h' := fun v => by
          show ((E₁ : Divisor ℂ (XH M H)) + (E₂ : Divisor ℂ (XH M H))) v =
            v.ord (X E₁ * X E₂) + Finsupp.mapDomain D.pt (C E₁ + C E₂) v
          rw [Finsupp.add_apply, hC E₁ v, hC E₂ v, Finsupp.mapDomain_add, Finsupp.add_apply,
            Place.ord_mul v (hX E₁) (hX E₂)]
          ring)
      rw [map_add] at hb
      have hq : Submodule.Quotient.mk (p := ΛH M H) (periodSum (C (E₁ + E₂)))
          = Submodule.Quotient.mk (p := ΛH M H)
            (periodSum (C E₁) + periodSum (C E₂)) :=
        Submodule.Quotient.eq (ΛH M H) |>.mpr (by simpa using hb)
      rw [hq]
      rfl }
  have hker : Divisor.principal.addSubgroupOf (Divisor.degZero (K := ℂ) (F := XH M H)) ≤ ψ.ker := by
    rintro E hE
    have hpr : Divisor.IsPrincipal (E : Divisor ℂ (XH M H)) :=
      AddSubgroup.mem_addSubgroupOf.mp hE
    obtain ⟨f, hf, hfE⟩ := hpr
    have hb := periodSum_sub_mem_periodLattice_of_decomp M H D hC0 (x := X E) (hx := hX E)
      (h := hC E) (y := f) (c' := 0) (hy := hf) (h' := fun v => by
        show (E : Divisor ℂ (XH M H)) v = v.ord f + Finsupp.mapDomain D.pt
          (0 : UpperHalfPlane →₀ ℤ) v
        rw [hfE v]
        simp)
    rw [map_zero, sub_zero] at hb
    exact Submodule.Quotient.mk_eq_zero (ΛH M H) |>.mpr hb
  let AJ : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H) :=
    QuotientAddGroup.lift _ ψ hker
  have hAJ : ∀ E, AJ (QuotientAddGroup.mk E) = ψ E := fun E => QuotientAddGroup.lift_mk _ _ E
  have hzero : ∀ z : Pic0 ℂ (XH M H), AJ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hψ : ψ E = 0 := by
      rw [hAJ E] at hz
      exact hz
    have hΛ : periodSum (C E) ∈ ΛH M H :=
      Submodule.Quotient.mk_eq_zero (ΛH M H) |>.mp hψ
    obtain ⟨Dx, hDx, hDxd⟩ :=
      HasPrincipalDivisors.exists_divisor (K := ℂ) (F := XH M H) (X E) (hX E)
    have hEeq : (E : Divisor ℂ (XH M H)) = Dx + Finsupp.mapDomain D.pt (C E) := by
      ext w
      rw [hC E w, Finsupp.add_apply, hDx w]
    have hE0 : Divisor.degree (E : Divisor ℂ (XH M H)) = 0 := E.2
    have hdegc : Divisor.degree (Finsupp.mapDomain D.pt (C E) : Divisor ℂ (XH M H)) = 0 := by
      have h := congrArg (Divisor.degree (K := ℂ) (F := XH M H)) hEeq
      rw [map_add, hDxd, zero_add, hE0] at h
      exact h.symm
    have hpr : Divisor.IsPrincipal (Finsupp.mapDomain D.pt (C E) : Divisor ℂ (XH M H)) :=
      hC1 (C E) hdegc hΛ
    have hDxpr : Divisor.IsPrincipal Dx := ⟨X E, hX E, fun w => hDx w⟩
    have hmem : E ∈ Divisor.principal.addSubgroupOf (Divisor.degZero (K := ℂ) (F := XH M H)) :=
      AddSubgroup.mem_addSubgroupOf.mpr (hEeq.symm ▸ Divisor.principal.add_mem hDxpr hpr)
    show QuotientAddGroup.mk E = (0 : Pic0 ℂ (XH M H))
    rw [show (0 : Pic0 ℂ (XH M H))
      = QuotientAddGroup.mk (0 : Divisor.degZero (K := ℂ) (F := XH M H)) from rfl]
    rw [QuotientAddGroup.eq]
    simpa using neg_mem hmem
  refine ⟨AJ, ?_, ?_⟩
  · intro z₁ z₂ hz
    have hsub : AJ (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
    exact sub_eq_zero.mp (hzero _ hsub)
  · intro w
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (ΛH M H) w
    have htop : (⊤ : AddSubgroup (Module.Dual ℂ (SH M H))) ≤
        AddMonoidHom.range (periodSum (M := M) (H := H)) := by
      rw [← ModularCurve.addSubgroupClosure_range_periodAlongOf_eq_top (CohCarrier.GammaH M H)]
      rw [AddSubgroup.closure_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨Finsupp.single p.2 1 - Finsupp.single p.1 1,
        (periodAlongOf_eq_periodSum (M := M) (H := H) p.1 p.2).symm⟩
    obtain ⟨c₁, hc₁⟩ := AddMonoidHom.mem_range.mp (htop (AddSubgroup.mem_top u))
    let n : ℤ := c₁.sum fun _ m => m
    let c : UpperHalfPlane →₀ ℤ := c₁ + Finsupp.single UpperHalfPlane.I (-n)
    have hsum : c.sum (fun _ m => m) = 0 := by
      have h1 : c.sum (fun _ m => m) = c₁.sum (fun _ m => m) + (-n) := by
        dsimp only [c]
        rw [Finsupp.sum_add_index' (fun a => by simp) (fun a b₁ b₂ => by ring),
          Finsupp.sum_single_index (by simp)]
      rw [h1]
      simp [n]
    have hcdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 := by
      rw [degree_mapDomain_pt M H D c, hsum]
    let E : Divisor.degZero (K := ℂ) (F := XH M H) := ⟨Finsupp.mapDomain D.pt c, hcdeg⟩
    refine ⟨QuotientAddGroup.mk E, ?_⟩
    show AJ (QuotientAddGroup.mk E) = Submodule.Quotient.mk u
    rw [hAJ E]
    show ψ E = Submodule.Quotient.mk u
    show Submodule.Quotient.mk (p := ΛH M H) (periodSum (C E))
      = Submodule.Quotient.mk (p := ΛH M H) u
    have hb := periodSum_sub_mem_periodLattice_of_decomp M H D hC0 (x := X E) (hx := hX E)
      (h := hC E) (y := 1) (c' := c) (hy := one_ne_zero) (h' := fun w => by
        show (E : Divisor ℂ (XH M H)) w = w.ord (1 : XH M H) + Finsupp.mapDomain D.pt c w
        rw [show (E : Divisor ℂ (XH M H)) w = Finsupp.mapDomain D.pt c w from rfl]
        simp)
    have hq : Submodule.Quotient.mk (p := ΛH M H) (periodSum (C E))
        = Submodule.Quotient.mk (p := ΛH M H) (periodSum c) :=
      Submodule.Quotient.eq (ΛH M H) |>.mpr hb
    rw [hq]
    have hcvals : periodSum c = u := by
      dsimp only [c]
      rw [map_add, hc₁, periodSum_single, segAt_I (M := M) (H := H)]
      simp
    rw [hcvals]

/-- **The `ℓ`-Hecke row on divisors.** For a degree-zero exponent `c` there is an exponent `c'`
with `mapDomain pt c' = heckeDivHBar α β (mapDomain pt c)`, whose period sum differs from the
transposed `T_ℓ` of that of `c` by a period.

This is the pin's `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`
at `ℓ ∤ M` (its `U_ℓ` clause is not needed here), read through the three abbreviations this module
works in: `periodSum` is the pin's `aj` (`periodSum_apply` is `rfl`), `segAt τ` is
`periodAlongOf Γ I τ`, and `ΛH` is `periodLatticeOf Γ_H(M)`. -/
theorem exists_mapDomain_heckeDivHBar (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (h0 : ModularCurve.HeckeBetaHDefined M H ℓ)
    (hα : ModularCurve.HeckeAlphaHBarIntegral ℂ M H ℓ)
    (hβ : ModularCurve.HeckeBetaHBarIntegral ℂ M H ℓ)
    [AlgebraicCurve.HasPrincipalDivisors ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0) :
    ∃ c' : UpperHalfPlane →₀ ℤ,
      Finsupp.mapDomain D.pt c' =
          ModularCurve.heckeDivHBar (L := ℂ) hα hβ
            (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) ∧
        ∀ (hℓM : ¬ ℓ ∣ M),
          periodSum c' -
              (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap (periodSum c) ∈ ΛH M H := by
  obtain ⟨c', hc', hT, -⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
      M H D ℓ hℓ h0 hα hβ c hdeg
  exact ⟨c', hc', fun hℓM => hT hℓM⟩

end Assembly

end Mouth
end AbelJacobi

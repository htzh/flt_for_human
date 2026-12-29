/-
The ramification count of a finite extension of function fields: the sum of `e - 1` over the places is the Riemann–Hurwitz defect.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

spec-pin: Theorems/Thm_AlgebraicCurve_finsum_ramificationIndexAlong_sub_one_eq.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_finsum_ramificationIndexAlong_sub_one_eq.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Place_sum_ramification_evalAt_eq.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_sum_ramification_evalAt_eq.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.Correspondence
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.KaehlerTranscendental
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
public import FLTForHuman.AlgebraicCurve.Differential.Coefficient
public import FLTForHuman.AlgebraicCurve.Differential.Hurwitz
public import FLTForHuman.AlgebraicCurve.Genus.GenusInvariance
public import FLTForHuman.AlgebraicCurve.Genus.Index
public import FLTForHuman.AlgebraicCurve.Genus.RatFunc
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.KaehlerNonzero
public import FLTForHuman.AlgebraicCurve.P1.Adjoin
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.Place.FiberDegree
public import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality
public import FLTForHuman.AlgebraicCurve.ResidueTheorem.RRAssembly
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve IntermediateField KaehlerDifferential

/-! ## The tower `K ⊆ K(f) ⊆ F`

The pin's `S_` file spends its first half (`RHEtower`) building the equivalence
`K(f) ≃ K(T)` from scratch — `transcendental_gen`, `generator_adjoin'`,
`finiteDimensional_top`, `finiteDimensional_adjoin_gen'`, `transcendental_ratFunc_X`,
`adjoin_ratFunc_X_eq_top`, `essFiniteType_ratFunc`, `adjoinEquivRatFunc`.  The port already
has every one of those: `IntermediateField.{transcendental_gen, adjoin_simple_gen_eq_top,
finiteDimensional_top, finiteDimensional_of_eq}` (`P1/Adjoin.lean`,
`Canonical/AffineChart.lean`), `Algebra.EssFiniteType.of_isLocalization` for `RatFunc`, and
mathlib's `RatFunc.algEquivOfTranscendental`.  The pin builds the equivalence by hand and so
carries `generator_adjoin'`, `transcendental_ratFunc_X`, `adjoin_ratFunc_X_eq_top` and
`essFiniteType_ratFunc` for it; each is subsumed here — by `adjoin_simple_gen_eq_top`, by
mathlib's `RatFunc.algEquivOfTranscendental`, and by
`Algebra.EssFiniteType.of_isLocalization` composed with `Algebra.EssFiniteType.comp`.  Only the
tower glue and the two canonical degrees are written in this module, all `private` (nothing
consumes them yet; the W5 rule: promote at the first consumer). -/

/-- `K(f)` is finite over its own generator (the pin's `finiteDimensional_adjoin_gen'`):
the generator generates `⊤`. -/
private theorem finiteDimensional_adjoin_gen' {K : Type*} [Field K] {F : Type*} [Field F]
    [Algebra K F] (f : F) :
    FiniteDimensional
      (↥(adjoin K ({(⟨f, IntermediateField.mem_adjoin_simple_self K f⟩ :
        ↥(adjoin K ({f} : Set F)))} : Set ↥(adjoin K ({f} : Set F)))))
      ↥(adjoin K ({f} : Set F)) := by
  have : FiniteDimensional ↥(⊤ : IntermediateField K ↥(adjoin K ({f} : Set F)))
      ↥(adjoin K ({f} : Set F)) := IntermediateField.finiteDimensional_top
  exact IntermediateField.finiteDimensional_of_eq
    (IntermediateField.adjoin_simple_gen_eq_top (K := K) f).symm

/-- The pin's `adjoinEquivRatFunc`: mathlib's `RatFunc.algEquivOfTranscendental`, reversed. -/
private noncomputable def adjoinEquivRatFunc {K : Type*} [Field K] {F : Type*} [Field F]
    [Algebra K F] {f : F} (htr : Transcendental K f) :
    ↥(adjoin K ({f} : Set F)) ≃ₐ[K] RatFunc K :=
  (RatFunc.algEquivOfTranscendental f htr).symm

/-- The pin's `ramIdxAlong_eq_ramIdx`: the ramification index along the inclusion
`K(f) → F` is the ramification index of the extension `K(f) ⊆ F`. -/
private theorem ramIdxAlong_eq_ramIdx {K : Type*} [Field K] {F : Type*} [Field F]
    [Algebra K F] {f : F} (w : Place K F) :
    Place.ramificationIndexAlong (adjoin K ({f} : Set F)).val w =
      w.ramificationIndex ↥(adjoin K ({f} : Set F)) := by
  unfold Place.ramificationIndexAlong
  congr 1

/-- The canonical divisor of `F` has degree `2 g_F - 2` (pin `degree_canonicalDivisorOf_F`):
the port's Riemann–Roch degree row `degree_canonicalDivisor_eq_of_isAlgClosed` applied with
the `RatFunc` tower over `K(f)`. -/
private lemma degree_canonicalDivisorOf_F
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {F : Type*} [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    {f : F} (htr : Transcendental K f)
    [FiniteDimensional (↥(adjoin K ({f} : Set F))) F]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) = 2 * (genus K F : ℤ) - 2 := by
  classical
  have : PerfectField K := IsAlgClosed.perfectField K
  have : ∀ w : Place K F, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  set E := ↥(adjoin K ({f} : Set F))
  let e : E ≃ₐ[K] RatFunc K := adjoinEquivRatFunc htr
  let algRE : Algebra (RatFunc K) E := e.symm.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact congrArg Subtype.val ((e.symm.commutes r).symm))
  let eR : E ≃ₐ[RatFunc K] RatFunc K :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun r => e.apply_symm_apply r)
  have : Module.Finite (RatFunc K) E := Module.Finite.equiv eR.symm.toLinearEquiv
  let algRF : Algebra (RatFunc K) F :=
    (((adjoin K ({f} : Set F)).val).comp e.symm.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algebraMap_eq' (by
    ext r
    show algebraMap K F r = (adjoin K ({f} : Set F)).val (e.symm (algebraMap K (RatFunc K) r))
    rw [e.symm.commutes]; rfl)
  have : IsScalarTower (RatFunc K) E F := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (RatFunc K) F := Module.Finite.trans E F
  have : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite _ _
  have : IsCurveOver K (RatFunc K) := instIsCurveOverRatFunc K
  have : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial K))
  have : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  have : HasCanonicalDivisor (K := K) (F := RatFunc K) :=
    instHasCanonicalDivisorRatFuncPerfectField K
  have : ∀ v : Place K (RatFunc K), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : Nontrivial Ω[F⁄K] := ⟨ω, 0, hω⟩
  have : Nontrivial Ω[RatFunc K⁄K] := by
    obtain ⟨t, ht⟩ := exists_D_ne_zero (K := K) (F := RatFunc K)
    exact ⟨D K (RatFunc K) t, 0, ht⟩
  exact degree_canonicalDivisor_eq_of_isAlgClosed hω

/-- The canonical divisor of `K(f)` has degree `2 g_{K(f)} - 2` (pin
`degree_canonicalDivisorOf_E`), one instance of the `F`-row above. -/
private lemma degree_canonicalDivisorOf_E
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {F : Type*} [Field F] [Algebra K F]
    {f : F} (htr : Transcendental K f)
    [IsCurveOver K ↥(adjoin K ({f} : Set F))]
    [Algebra.EssFiniteType K ↥(adjoin K ({f} : Set F))]
    [HasCanonicalDivisor (K := K) (F := ↥(adjoin K ({f} : Set F)))]
    {ω : Ω[↥(adjoin K ({f} : Set F))⁄K]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) =
      2 * (genus K ↥(adjoin K ({f} : Set F)) : ℤ) - 2 :=
  have : FiniteDimensional
      (↥(adjoin K ({(⟨f, IntermediateField.mem_adjoin_simple_self K f⟩ :
        ↥(adjoin K ({f} : Set F)))} : Set ↥(adjoin K ({f} : Set F)))))
      ↥(adjoin K ({f} : Set F)) := finiteDimensional_adjoin_gen' f
  degree_canonicalDivisorOf_F
    (F := ↥(adjoin K ({f} : Set F))) (f := ⟨f, IntermediateField.mem_adjoin_simple_self K f⟩)
    (IntermediateField.transcendental_gen htr) hω

section Tower

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
variable {F : Type*} [Field F] [Algebra K F]
variable {f : F}

set_option quotPrecheck false in
local notation "E" => (↥(IntermediateField.adjoin K ({f} : Set F)))

omit [CharZero K] in
/-- A transcendental generator makes `K(f)` a curve over `K` (pin `isCurveOver_E`). -/
private theorem isCurveOver_E (htr : Transcendental K f) : IsCurveOver K E := by
  have : PerfectField K := IsAlgClosed.perfectField K
  exact isCurveOver_of_transcendental_of_perfectField
    (IntermediateField.transcendental_gen htr) (finiteDimensional_adjoin_gen' f)

omit [IsAlgClosed K] [CharZero K] in
/-- `K(f)` is essentially of finite type over `K` (pin `essFiniteType_E`). -/
private theorem essFiniteType_E (htr : Transcendental K f) : Algebra.EssFiniteType K E :=
  essFiniteType_of_transcendental_of_finiteDimensional
    (IntermediateField.transcendental_gen htr) (finiteDimensional_adjoin_gen' f)

omit [CharZero K] in
/-- `K(f)` carries a canonical divisor (pin `hasCanonicalDivisor_E`). -/
private theorem hasCanonicalDivisor_E (htr : Transcendental K f) :
    HasCanonicalDivisor (K := K) (F := E) := by
  have : IsCurveOver K E := isCurveOver_E htr
  have : Algebra.EssFiniteType K E := essFiniteType_E htr
  exact hasCanonicalDivisor_of_isCurveOver

omit [CharZero K] in
/-- The projective line `K(f)` has genus zero (pin `genus_E_eq_zero`).

The pin transports `genusFF` to `RatFunc K` and then invokes `genus_ratFunc_eq_zero`; the
port's `genusFF_ratFunc_eq_zero_of_isAlgClosed` closes the `RatFunc` end directly, so half
of the pin's chain collapses. -/
private theorem genus_E_eq_zero (htr : Transcendental K f)
    [HasCanonicalDivisor (K := K) (F := E)] : genus K E = 0 := by
  have : PerfectField K := IsAlgClosed.perfectField K
  have hIC : IsCurveOver K E := isCurveOver_E htr
  have hEF : Algebra.EssFiniteType K E := essFiniteType_E htr
  have hCD : HasCanonicalDivisor (K := K) (F := E) := hasCanonicalDivisor_E htr
  have hDC : ∀ v : Place K E, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨hRR_E, hC_E⟩ := riemannRoch_and_constantsAreBase (K := K) (F := E)
  have hSG_E : StichtenothGenusExists K E := stichtenothGenusExists_of_isCurveOver hC_E
  have hWDA_E : WeilDualityAdelic K E :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists hRR_E hSG_E
  have h1 : genus K E = genusFF K E := AlgebraicCurve.genus_eq_genusFF hRR_E hWDA_E hC_E
  have h2 : genusFF K E = genusFF K (RatFunc K) :=
    genusFF_eq_of_algEquiv (adjoinEquivRatFunc htr)
  have h3 : genusFF K (RatFunc K) = 0 := genusFF_ratFunc_eq_zero_of_isAlgClosed K
  rw [h1, h2, h3]

end Tower

open Classical in
theorem AlgebraicCurve.finsum_ramificationIndexAlong_sub_one_eq
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {F : Type*} [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    {f : F} (htr : Transcendental K f)
    [FiniteDimensional (↥(adjoin K ({f} : Set F))) F] :
    (∑ᶠ w : Place K F, ((Place.ramificationIndexAlong (adjoin K ({f} : Set F)).val w : ℤ) - 1)) =
      2 * (Module.finrank K ↥(regularDifferentials K F) : ℤ) - 2 +
      2 * (Module.finrank (↥(adjoin K ({f} : Set F))) F : ℤ) := by
  rw [(finite_and_finrank_regularDifferentials_eq_genus (K := K) (F := F)).2]
  set E := ↥(adjoin K ({f} : Set F))
  have : IsCurveOver K E := isCurveOver_E htr
  have : Algebra.EssFiniteType K E := essFiniteType_E htr
  have : HasCanonicalDivisor (K := K) (F := E) := hasCanonicalDivisor_E htr
  have : ∀ v : Place K E, v.DCoordGenerates :=
    fun v => dCoordGenerates_of_isCurveOver v
  have : ∀ w : Place K F, w.DCoordGenerates :=
    fun w => dCoordGenerates_of_isCurveOver w
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsIntegral E F := Algebra.IsIntegral.of_finite E F
  have : Algebra.IsSeparable E F := Algebra.IsSeparable.of_integral E F
  have hdf_ne : D K F f ≠ 0 := D_ne_zero_of_transcendental K f htr
  set t := AdjoinSimple.gen K f with ht
  have ht_ne : D K E t ≠ 0 := by
    have hfd : FiniteDimensional (↥(adjoin K ({t} : Set E))) E :=
      finiteDimensional_adjoin_gen' f
    have : Algebra.IsIntegral (↥(adjoin K ({t} : Set E))) E :=
      Algebra.IsIntegral.of_finite _ _
    have : CharZero (↥(adjoin K ({t} : Set E))) :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    exact D_ne_zero_of_transcendental K t (IntermediateField.transcendental_gen htr)
  have hmap : KaehlerDifferential.map K K E F (D K E t) = D K F f := by
    have := map_D K K E F t
    rwa [AdjoinSimple.algebraMap_gen K f] at this
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htame : ∀ w : Place K F, ((w.ramificationIndex E : ℕ) : F) ≠ 0 := by
    intro w
    exact_mod_cast Nat.cast_ne_zero.mpr (w.ramificationIndex_pos (F := E)).ne'
  have hRH := two_mul_genus_sub_two_eq_of_degree_canonical
    (K := K) (F := E) (F' := F)
    (htame := htame)
    (hω₀ := ht_ne) (hω₀' := hmap ▸ hdf_ne)
    (hK := degree_canonicalDivisorOf_E htr ht_ne)
    (hK' := by
      have heq : canonicalDivisorOf (hmap ▸ hdf_ne) = canonicalDivisorOf hdf_ne := by
        congr 1
      rw [heq]; exact degree_canonicalDivisorOf_F htr hdf_ne)
    (hreg := localUnitDerivativeRegular_of_isCurveOver)
  rw [genus_E_eq_zero htr] at hRH
  simp only [Nat.cast_zero, mul_zero, zero_sub, mul_neg, mul_comm _ (2 : ℤ)] at hRH
  have hdeg : ∀ w : Place K F, (w.deg : ℤ) = 1 := fun w => by
    exact_mod_cast Place.deg_eq_one_of_isAlgClosed w
      (Place.deg_ne_zero_of_finiteDimensional_adjoin f htr w)
  simp only [hdeg, mul_one] at hRH
  have hrw : ∀ w : Place K F,
      ((Place.ramificationIndexAlong (adjoin K ({f} : Set F)).val w : ℕ) : ℤ) =
        ((w.ramificationIndex (adjoin K ({f} : Set F)) : ℕ) : ℤ) := by
    intro w; exact_mod_cast ramIdxAlong_eq_ramIdx (f := f) w
  simp only [hrw]
  linarith [hRH]

/-! ## The per-fibre count (`RamificationByValue.rh_count`)

The pin's `S_` file spends lines 21–305 on an evaluation/order prelude — `fib`, `poles`,
`eFin`/`eInf`, `evalAt_sub_algebraMap`, `ord_aeval`, `exists_ord_coe_eq`,
`ramificationIndex_eq_ord`, `eFin_eq_ramificationIndex`, `eInf_eq_ramificationIndex`, … —
and only then counts (`rh_count`, 306–388).  The port already carries that prelude, once, as
the private engine of `Place/FiberDegree.lean` (`Place.sum_fiber_ord_eq_finrank`); the eight
declarations this proof needs are promoted there (W5) and reused here, so what stands below
is the count itself, at the pin's name and shape.  The pin's `deg` is written out as its
`finrank`, and its `hrw` is the landed `ramIdxAlong_eq_ramIdx`.  The headline below is the
pin's `solution`, i.e. the one-line bridge from its `sum_ramification_evalAt_eq` form to the
`fib`/`eFin` form. -/

namespace RamificationByValue

open AlgebraicCurve Polynomial FibreOrderCount

variable {F : Type*} [Field F] [Algebra ℂ F]
variable (x : F)
variable [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]

/-- The per-fibre Riemann–Hurwitz count (pin `RamificationByValue.rh_count`): summing
`ord − 1` over the fibres over `B` and over the poles gives the global defect. -/
private theorem rh_count (htr : Transcendental ℂ x)
    [FiniteDimensional (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F] (B : Finset ℂ)
    (hB : ∀ b w, w ∈ fib x b → eFin x w b ≠ 1 → b ∈ B)
    (t : ℂ → Finset (Place ℂ F)) (ht : ∀ b ∈ B, ∀ w, w ∈ t b ↔ w ∈ fib x b)
    (p : Finset (Place ℂ F)) (hp : ∀ w, w ∈ p ↔ w ∈ poles x) :
    (∑ b ∈ B, ∑ w ∈ t b, ((eFin x w b : ℤ) - 1)) + ∑ w ∈ p, ((eInf x w : ℤ) - 1)
      = 2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2
        + 2 * (Module.finrank (↥(IntermediateField.adjoin ℂ ({x} : Set F))) F : ℤ) := by
  classical
  have : Algebra.EssFiniteType ℂ F :=
    essFiniteType_of_transcendental_of_finiteDimensional htr ‹_›
  have hRH := AlgebraicCurve.finsum_ramificationIndexAlong_sub_one_eq (K := ℂ) htr
  have hrw : ∀ w : Place ℂ F,
      Place.ramificationIndexAlong (IntermediateField.adjoin ℂ ({x} : Set F)).val w
        = w.ramificationIndex (↥(IntermediateField.adjoin ℂ ({x} : Set F))) :=
    fun w => ramIdxAlong_eq_ramIdx (K := ℂ) (f := x) w
  have hsupp : Function.support (fun w : Place ℂ F =>
      ((Place.ramificationIndexAlong (IntermediateField.adjoin ℂ ({x} : Set F)).val w : ℤ) - 1))
        ⊆ ↑(B.biUnion t ∪ p) := by
    intro w hw
    have hw' : ((Place.ramificationIndexAlong (IntermediateField.adjoin ℂ ({x} : Set F)).val w
      : ℤ) - 1) ≠ 0 := hw
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    by_cases hxw : x ∈ w.toValuationSubring
    · left
      have hwf : w ∈ fib x (Place.evalAt w x) := (mem_fib_iff x).mpr ⟨hxw, rfl⟩
      have hne : eFin x w (Place.evalAt w x) ≠ 1 := by
        intro h1
        apply hw'
        have h2 := eFin_eq_ramificationIndex x htr hwf
        have h3 := hrw w
        omega
      have hbB : Place.evalAt w x ∈ B := hB _ w hwf hne
      exact ⟨Place.evalAt w x, hbB, (ht _ hbB w).mpr hwf⟩
    · right
      exact (hp w).mpr ((mem_poles_iff x).mpr hxw)
  have hfin := finsum_eq_sum_of_support_subset (fun w : Place ℂ F =>
      ((Place.ramificationIndexAlong (IntermediateField.adjoin ℂ ({x} : Set F)).val w : ℤ) - 1))
    hsupp
  have hRH2 := hfin.symm.trans hRH
  have hdisj : Disjoint (B.biUnion t) p := by
    rw [Finset.disjoint_left]
    intro w hwB hwp
    obtain ⟨b, hbB, hwb⟩ := Finset.mem_biUnion.mp hwB
    exact (mem_poles_iff x).mp ((hp w).mp hwp) ((mem_fib_iff x).mp ((ht b hbB w).mp hwb)).1
  have hpd : (↑B : Set ℂ).PairwiseDisjoint t := by
    intro b₁ hb₁ b₂ hb₂ hne
    show Disjoint (t b₁) (t b₂)
    rw [Finset.disjoint_left]
    intro w h1 h2
    apply hne
    have e1 := ((mem_fib_iff x).mp ((ht b₁ (Finset.mem_coe.mp hb₁) w).mp h1)).2
    have e2 := ((mem_fib_iff x).mp ((ht b₂ (Finset.mem_coe.mp hb₂) w).mp h2)).2
    exact e1.symm.trans e2
  rw [Finset.sum_union hdisj, Finset.sum_biUnion hpd] at hRH2
  have h1 : (∑ b ∈ B, ∑ w ∈ t b, ((eFin x w b : ℤ) - 1))
      = ∑ b ∈ B, ∑ w ∈ t b,
          ((Place.ramificationIndexAlong (IntermediateField.adjoin ℂ ({x} : Set F)).val w : ℤ)
            - 1) := by
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
    have h2 := eFin_eq_ramificationIndex x htr ((ht b hb w).mp hw)
    have h3 := hrw w
    omega
  have h2 : (∑ w ∈ p, ((eInf x w : ℤ) - 1))
      = ∑ w ∈ p,
          ((Place.ramificationIndexAlong (IntermediateField.adjoin ℂ ({x} : Set F)).val w : ℤ)
            - 1) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have h2 := eInf_eq_ramificationIndex x htr ((hp w).mp hw)
    have h3 := hrw w
    omega
  rw [h1, h2]
  exact hRH2

end RamificationByValue

theorem AlgebraicCurve.Place.sum_ramification_evalAt_eq {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [HasCanonicalDivisor (K := ℂ) (F := F)]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F]
    (B : Finset ℂ)
    (hB : ∀ (b : ℂ) (w : Place ℂ F), x ∈ w.toValuationSubring → Place.evalAt w x = b →
      (w.ord (x - algebraMap ℂ F b)).toNat ≠ 1 → b ∈ B)
    (t : ℂ → Finset (Place ℂ F))
    (ht : ∀ b ∈ B, ∀ w : Place ℂ F, w ∈ t b ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b)
    (p : Finset (Place ℂ F)) (hp : ∀ w : Place ℂ F, w ∈ p ↔ x ∉ w.toValuationSubring) :
    (∑ b ∈ B, ∑ w ∈ t b, (((w.ord (x - algebraMap ℂ F b)).toNat : ℤ) - 1)) +
        ∑ w ∈ p, (((w.ord x⁻¹).toNat : ℤ) - 1) =
      2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2 +
        2 * (Module.finrank (↥(adjoin ℂ ({x} : Set F))) F : ℤ) := by
  exact RamificationByValue.rh_count x htr B
    (fun b w (hw : x ∈ w.toValuationSubring ∧ Place.evalAt w x = b) hne => hB b w hw.1 hw.2 hne)
    t ht p hp

end



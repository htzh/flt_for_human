/-
The `isAlgClosed`/transcendental consequences: the `ell(N·D)` growth and the degree
identity, after FLT's
`P2M/Sol/S_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental.lean` and
`P2M/Sol/S_AlgebraicCurve_degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental.lean`
with their `Theorems/` wrappers.

Both rows are read off the same constant-field-extension setting as SET 6's
`Genus/ConstantFieldExtension.lean`: over an algebraically closed `K`, a transcendental
`x` with `[K⟮x⟯ : F]` finite gives `IsCurveOver K F` and `ConstantsAreBase K F`, and the
Stichtenoth genus bound is available.  The first row is the asymptotic
`ell(N • D) = N · deg D + 1 − g` for `D = (x)_∞`; the second is `deg (x)_∞ = [F : K⟮x⟯]`.

The home is a new module because neither `Genus/ConstantFieldExtension.lean` nor
`Genus/DegreeIdentity.lean` is above the other in the port's import order, and the second
row needs both (SET 7, §3).  The statements are the wrappers' and the proofs the pin's.

Two further consequences of the same setting sit here, both read off the two engines
above: the **pole bound** (`exists_forall_mem_span_pow_mul_of_forall_ord_nonneg` and its
two helpers) says the pole-filtered part of `F` is spanned by the `x`-powers times one
`L`-space, using the `ell` growth and the one-step dimension count of
`Defs/AdelicIndex`; the **pole-sum form of the degree identity**
(`exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed`) writes the pole set as a finset
and its `-ord x` sum as the finrank, using `PrincipalDivisors/PoleDivisor` for the pole
divisor.

A third consequence of the same setting sits here (SET 10): the **genus is preserved by an
algebraically closed constant field extension**, `genusFF K F = genusFF K' F'`, proved as the two
inequalities.  `le_genusFF_…` reads both sides as the `γ` of the Riemann index theorem, takes the
Stichtenoth divisor `D₀` at which the genus is reached, lifts it along the unique lift of places and
uses the invariance of `ell` on the mapped divisor; `genusFF_le_…` is the mirror, with
`exists_indexOfSpecialty_mapDomain_eq_zero_…` transporting the vanishing of the index of specialty.
The two `S_` files of the pair both open with the same `constantsAreBase` prelude, which the pin
states at the `∃ x` shape: here it is the private adapter `constantsAreBase` over the public engine
`constantsAreBase_of_isAlgClosed_of_transcendental`.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental.lean
spec-pin: Theorems/Thm_AlgebraicCurve_degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental.lean
spec-pin: Theorems/Thm_AlgebraicCurve_exists_forall_mem_span_pow_mul_of_forall_ord_nonneg.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_forall_mem_span_pow_mul_of_forall_ord_nonneg.lean
spec-pin: Theorems/Thm_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed.lean
spec-pin: Theorems/Thm_AlgebraicCurve_le_genusFF_of_constantFieldExtension_of_isAlgClosed.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_le_genusFF_of_constantFieldExtension_of_isAlgClosed.lean
spec-pin: Theorems/Thm_AlgebraicCurve_genusFF_le_of_constantFieldExtension_of_isAlgClosed.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_genusFF_le_of_constantFieldExtension_of_isAlgClosed.lean
spec-pin: Theorems/Thm_AlgebraicCurve_genusFF_eq_of_constantFieldExtension_of_isAlgClosed.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_genusFF_eq_of_constantFieldExtension_of_isAlgClosed.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Genus.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.Genus.DegreeIdentity
public import FLTForHuman.AlgebraicCurve.Genus.Index
public import FLTForHuman.AlgebraicCurve.RiemannRoch.Assembly
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.PrincipalDivisors.PoleDivisor
public import FLTForHuman.AlgebraicCurve.Defs.AdelicIndex

@[expose] public section

set_option autoImplicit false

-- The pin's `haveI` instance walls are transcribed literally.
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve

/-- **The `ell(N·D)` growth.**  Statement from
`Theorems/Thm_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental.lean`;
proof after the pin's `S_` file: the constant-field-extension setting gives the curve and
the constants, the Stichtenoth genus bound gives `RiemannGenusReachedAt γ D₀`, and
`RiemannGenusReachedAt.eq_of_ge` turns the divisor inequality `n₀ • P ≤ N • D` into the
asymptotic. -/
theorem exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ell (0 : Divisor K F) = 1 ∧
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N, M ≤ N →
      (ell (N • D) : ℤ) = N * Divisor.degree D + 1 - genusFF K F := by
  classical

  haveI hICO : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hC : ConstantsAreBase K F := constantsAreBase_of_isAlgClosed_of_transcendental x hx
  haveI hEFT : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional hx inferInstance
  have hell0 : ell (0 : Divisor K F) = 1 := ell_zero_eq_one_of_constantsAreBase hC
  refine ⟨hell0, ?_⟩

  obtain ⟨hNon, hFD, γ, D₀, hRGA⟩ := stichtenothGenusExists_of_isCurveOver hC
  haveI : Nonempty (Place K F) := hNon
  haveI : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) := hFD

  have hidx0 : (indexOfSpecialty (0 : Divisor K F) : ℤ)
      = (ell (0 : Divisor K F) : ℤ) - (Divisor.degree (0 : Divisor K F) + 1 - γ) :=
    (indexOfSpecialty_eq_of_genusReached hRGA 0).2
  have hγ : γ = (genusFF K F : ℤ) := by
    have hgFF : indexOfSpecialty (0 : Divisor K F) = genusFF K F := by
      rw [indexOfSpecialty_eq_finrank_H1]; rfl
    have hdeg0 : Divisor.degree (0 : Divisor K F) = 0 := map_zero _
    rw [hgFF, hdeg0, hell0] at hidx0
    push_cast at hidx0
    linarith

  have hDnn : ∀ v, 0 ≤ D v := fun v ↦ by rw [hD v]; exact le_max_left 0 _
  have hDne : D ≠ 0 := by
    intro h0

    have hxmem : x ∈ LSpace (0 : Divisor K F) := by
      rw [mem_lSpace_iff_ord]
      right
      intro v
      have hDv0 : max 0 (-v.ord x) = 0 := by
        have := hD v; rw [h0] at this; exact this.symm
      have : -v.ord x ≤ 0 := max_eq_left_iff.mp hDv0
      simpa using neg_nonpos.mp this
    rw [hC] at hxmem
    obtain ⟨a, ha⟩ := hxmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)

  obtain ⟨Q, hQ⟩ := Finsupp.support_nonempty_iff.mpr hDne
  have hDQ : 1 ≤ D Q := by
    have hne : D Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
    have hnn := hDnn Q
    omega

  obtain ⟨n₀, hRGAQ⟩ :=
    exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists hRGA Q

  refine ⟨max 1 n₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hNn₀ : n₀ ≤ N := (le_max_right _ _).trans hN
  have hle : (n₀ : ℤ) • Finsupp.single Q (1 : ℤ) ≤ N • D := by
    intro v
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      nsmul_eq_mul]
    split_ifs with h
    · subst h
      calc (n₀ : ℤ) * 1 = (n₀ : ℤ) := mul_one _
        _ ≤ (N : ℤ) := by exact_mod_cast hNn₀
        _ = (N : ℤ) * 1 := (mul_one _).symm
        _ ≤ (N : ℤ) * D Q := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDQ) (Nat.cast_nonneg N)
    · calc (n₀ : ℤ) * 0 = 0 := mul_zero _
        _ ≤ (N : ℤ) * D v := mul_nonneg (Nat.cast_nonneg N) (hDnn v)
  have heq : Divisor.degree (N • D) - (ell (N • D) : ℤ) = γ - 1 :=
    hRGAQ.eq_of_ge hle
  have hdegNsmul : Divisor.degree (N • D) = (N : ℤ) * Divisor.degree D := by
    rw [AddMonoidHom.map_nsmul, nsmul_eq_mul]
  rw [hdegNsmul, hγ] at heq
  linarith

/-- **The degree identity.**  Statement from
`Theorems/Thm_AlgebraicCurve_degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental.lean`;
proof after the pin's `S_` file: derive the curve and the constants from the setting,
`ell 0 = 1` gives `LSpace 0` finite-dimensional, and
`Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord` is the degree identity. -/
theorem degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    Divisor.degree D = (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) := by
  haveI : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hcab : ConstantsAreBase K F := constantsAreBase_of_isAlgClosed_of_transcendental x hx
  have hℓ0 : ell (0 : Divisor K F) = 1 := ell_zero_eq_one_of_constantsAreBase hcab
  haveI : FiniteDimensional K (LSpace (0 : Divisor K F)) :=
    FiniteDimensional.of_finrank_eq_succ (n := 0) hℓ0
  exact Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord x hx D hD

/-! ## The pole bound -/

/-- **Every `L`-space of a multiple of the pole divisor is finite-dimensional.**  Statement
from `Theorems/Thm_AlgebraicCurve_exists_forall_mem_span_pow_mul_of_forall_ord_nonneg.lean`
(a helper of that `S_` file, public in the pin); proof after the pin's `S_` file: the curve
and finite-dimensionality of `L 0` come from the `ell` growth at `0`, and
`finiteDimensional_lSpace` gives the rest. -/
theorem fd_lSpace_nsmul_poleDivisor
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)) := by
  haveI : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hell0 : ell (0 : Divisor K F) = 1 :=
    (exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental x hx D hD).1
  haveI : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) :=
    FiniteDimensional.of_finrank_eq_succ (n := 0) hell0
  exact fun M => finiteDimensional_lSpace (M • D)

/-- **The pole bound.**  Statement from
`Theorems/Thm_AlgebraicCurve_exists_forall_mem_span_pow_mul_of_forall_ord_nonneg.lean`
(a helper of that `S_` file, public in the pin); proof after the pin's `S_` file: the
exponent is the supremum of `-ord h` over the pole divisor's support, and the case split
is on whether a place lies in that support. -/
theorem exists_mem_lSpace_nsmul_of_forall_ord_nonneg
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (h : F) (hh : ∀ v : Place K F, 0 ≤ v.ord x → 0 ≤ v.ord h) :
    ∃ M : ℕ, h ∈ LSpace (M • D) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨0, (LSpace _).zero_mem⟩
  refine ⟨D.support.sup (fun v => (-(v.ord h)).toNat), mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)⟩
  set M := D.support.sup (fun v => (-(v.ord h)).toNat) with hM
  simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, neg_le]

  by_cases hv : v ∈ D.support
  · have hDv1 : (1:ℤ) ≤ D v := by
      have hne := Finsupp.mem_support_iff.mp hv
      have := hD v; omega
    have hMv : ((-(v.ord h)).toNat : ℤ) ≤ (M:ℤ) := by
      have h' := Finset.le_sup (f := fun w => (-(w.ord h)).toNat) hv
      exact_mod_cast h'
    calc -(v.ord h) ≤ ((-(v.ord h)).toNat : ℤ) := Int.self_le_toNat _
      _ ≤ (M:ℤ) := hMv
      _ = (M:ℤ) * 1 := (mul_one _).symm
      _ ≤ (M:ℤ) * D v := mul_le_mul_of_nonneg_left hDv1 (Nat.cast_nonneg M)
  · have hDv0 : D v = 0 := Finsupp.notMem_support_iff.mp hv
    rw [hDv0, mul_zero]
    have hox : 0 ≤ v.ord x := by
      have := hD v; rw [hDv0] at this; omega
    exact neg_nonpos_of_nonneg (hh v hox)

/-- **The pole-bounded part is spanned by the `x`-powers times one `L`-space.**  Statement
from `Theorems/Thm_AlgebraicCurve_exists_forall_mem_span_pow_mul_of_forall_ord_nonneg.lean`;
proof after the pin's `S_` file: the `ell` growth gives `M₀` and `L(N • D)` for every `N`;
the one-step inclusion `lSpace_nsmul_succ_poleDivisor_le_sup_map_mulLeft_of_ell_eq` and the
induction on `k` put every `L((M₁ + k) • D)` inside the span, and the pole bound puts `h`
in one of them. -/
theorem exists_forall_mem_span_pow_mul_of_forall_ord_nonneg
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ∃ M₁ : ℕ, ∀ h : F, (∀ v : Place K F, 0 ≤ v.ord x → 0 ≤ v.ord h) →
      h ∈ Submodule.span K {g : F | ∃ j : ℕ, ∃ y ∈ LSpace (M₁ • D), g = x ^ j * y} := by
  classical
  obtain ⟨_, M₀, hM₀1, hell⟩ :=
    exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental x hx D hD
  have hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)) :=
    fd_lSpace_nsmul_poleDivisor x hx D hD
  set M₁ := M₀ + 1
  refine ⟨M₁, fun h hh => ?_⟩
  set SP := Submodule.span K {g : F | ∃ j : ℕ, ∃ y ∈ LSpace (M₁ • D), g = x ^ j * y} with hSP

  have hD0 : (0 : Divisor K F) ≤ D := fun v => by rw [hD]; exact le_max_left _ _

  have hbase : (LSpace (M₁ • D) : Submodule K F) ≤ SP := fun y hy =>
    Submodule.subset_span ⟨0, y, hy, by rw [pow_zero, one_mul]⟩

  have hxSP : (SP.map (LinearMap.mulLeft K x) : Submodule K F) ≤ SP := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, y, hy, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨j+1, y, hy, ?_⟩
    rw [LinearMap.mulLeft_apply]; ring

  have hup : ∀ k, (LSpace ((M₁ + k) • D) : Submodule K F) ≤ SP := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ n ih =>
      have hdegD : (0:ℤ) ≤ Divisor.degree D := by
        simp only [Divisor.degree, Finsupp.liftAddHom_apply, AddMonoidHom.coe_mulRight,
          Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => mul_nonneg (by simpa using hD0 v) (Nat.cast_nonneg _)
      have hstep := lSpace_nsmul_succ_poleDivisor_le_sup_map_mulLeft_of_ell_eq
        x D hD hFD M₀ (Divisor.degree D).toNat (genusFF K F)
        (fun N hN => by rw [hell N hN, Int.toNat_of_nonneg hdegD])
        (M₁ + n) (by omega)
      refine hstep.trans (sup_le ih ?_)
      exact (Submodule.map_mono ih).trans hxSP

  have hall : ∀ m, (LSpace (m • D) : Submodule K F) ≤ SP := fun m => by
    refine (lSpace_mono ?_).trans (hup m)

    intro v
    have hDv : (0:ℤ) ≤ D v := by simpa using hD0 v
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    have hmle : (m:ℤ) ≤ ((M₁+m:ℕ):ℤ) := by exact_mod_cast Nat.le_add_left m M₁
    exact mul_le_mul_of_nonneg_right hmle hDv

  obtain ⟨M, hMmem⟩ := exists_mem_lSpace_nsmul_of_forall_ord_nonneg x D hD h hh
  exact hall M hMmem

/-! ## The pole-set sum form of the degree identity -/

/-- **The pole set sums to the finrank.**  Statement from
`Theorems/Thm_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed.lean`;
proof after the pin's `S_` file: the support of the pole divisor is the pole set, and
`Divisor.degree_eq_sum_support` against the degree identity turns the sum of `-ord x`
into the finrank. -/
theorem exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F) :
    ∃ S : Finset (Place k F), (∀ P, P ∈ S ↔ P.ord x < 0) ∧
      ∑ P ∈ S, (-P.ord x) = (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F : ℤ) := by
  classical
  haveI := hfin
  haveI : IsCurveOver k F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  obtain ⟨D, hD⟩ := exists_poleDivisor_of_transcendental x hx
  refine ⟨D.support, fun P => ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, hD P]
    constructor
    · intro h; by_contra h'; exact h (max_eq_left (by omega))
    · intro h; rw [max_eq_right (by omega)]; omega
  · have hdeg := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental x hx D hD
    rw [Divisor.degree_eq_sum_support] at hdeg
    rw [← hdeg]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed P, Nat.cast_one, mul_one, hD P]
    rw [Finsupp.mem_support_iff, hD P] at hP
    have : P.ord x < 0 := by by_contra h'; exact hP (max_eq_left (by omega))
    rw [max_eq_right (by omega)]

/-! ## The genus is preserved by an algebraically closed constant extension

`genusFF K F` is `dim_K H¹(0)` (`Defs/Repartitions.lean`).  Over an algebraically closed constant
field and a finite `RatFunc K`-model, the Riemann index theorem reads it as the numerical genus `γ`,
and the two inequalities below show that a constant extension `F → F'` neither drops nor raises it.
The `eq` corollary is their `le_antisymm`. -/

/-- The `constantsAreBase` prelude both `S_` files of the pair open with, at the pin's `∃ x` shape,
over the public engine `constantsAreBase_of_isAlgClosed_of_transcendental`. -/
private theorem constantsAreBase {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    ConstantsAreBase K F := by
  obtain ⟨x, hxt, hxfd⟩ := hfg
  haveI := hxfd
  exact constantsAreBase_of_isAlgClosed_of_transcendental x hxt

/-- **The genus does not drop under an algebraically closed constant extension.**  Statement from
`Theorems/Thm_AlgebraicCurve_le_genusFF_of_constantFieldExtension_of_isAlgClosed.lean`; proof after
the pin's `S_` file: read both genera as the `γ` of `exists_genus_riemannIndex_of_isCurveOver`, take
the Stichtenoth divisor `D₀` at which the `K`-side reaches its genus, lift it along the unique lift of
places, and compare the index of specialty of the mapped divisor (its degree and its `ell` are the
`K`-side ones). -/
theorem le_genusFF_of_constantFieldExtension_of_isAlgClosed (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    genusFF K F ≤ genusFF K' F' := by
  classical

  obtain ⟨x, hxt, hxfd⟩ := id hfg
  obtain ⟨x', hxt', hxfd'⟩ := id hfg'
  haveI : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional hxt hxfd
  haveI : Algebra.EssFiniteType K' F' :=
    essFiniteType_of_transcendental_of_finiteDimensional hxt' hxfd'
  have hCAB : ConstantsAreBase K F := constantsAreBase hfg
  have hCAB' : ConstantsAreBase K' F' := constantsAreBase hfg'
  haveI : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  haveI : HasPrincipalDivisors K' F' := IsCurveOver.hasPrincipalDivisors

  obtain ⟨γ, hγ⟩ := exists_genus_riemannIndex_of_isCurveOver (K := K) (F := F) hCAB
  obtain ⟨γ', hγ'⟩ := exists_genus_riemannIndex_of_isCurveOver (K := K') (F := F') hCAB'
  have hγeq : γ = (genusFF K F : ℤ) := by
    have h0 := (hγ 0).2
    rw [show Divisor.degree (0 : Divisor K F) = 0 from map_zero _,
      ell_zero_eq_one_of_constantsAreBase hCAB,
      indexOfSpecialty_eq_finrank_H1 (K := K) (F := F) 0] at h0
    unfold genusFF; push_cast at h0 ⊢; linarith
  have hγeq' : γ' = (genusFF K' F' : ℤ) := by
    have h0 := (hγ' 0).2
    rw [show Divisor.degree (0 : Divisor K' F') = 0 from map_zero _,
      ell_zero_eq_one_of_constantsAreBase hCAB',
      indexOfSpecialty_eq_finrank_H1 (K := K') (F := F') 0] at h0
    unfold genusFF; push_cast at h0 ⊢; linarith

  obtain ⟨hne, hfd0, γ₀, D₀, hD₀⟩ := stichtenothGenusExists_of_isCurveOver (K := K) (F := F) hCAB
  haveI : Nonempty (Place K F) := hne
  haveI : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) := hfd0
  have hi0 : indexOfSpecialty D₀ = 0 := indexOfSpecialty_eq_zero_of_genusReached hD₀
  have hkey : Divisor.degree D₀ - (ell D₀ : ℤ) = γ - 1 := by
    have := (hγ D₀).2; rw [hi0] at this; push_cast at this; linarith

  have hX := fun P =>
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen P
  choose lift hlift_comap hlift_ord hlift_uniq using hX
  have hlift_inj : Function.Injective lift := fun P Q h => by
    have hP : (lift P).toValuationSubring.comap (algebraMap F F') = P.toValuationSubring :=
      hlift_comap P
    have hQ : (lift P).toValuationSubring.comap (algebraMap F F') = Q.toValuationSubring := by
      rw [h]; exact hlift_comap Q
    exact Place.ext (hP.symm.trans hQ)
  have hlift_new : ∀ v' : Place K' F', (∀ v, lift v ≠ v') →
      ∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring := by
    intro v' hnv v hcomap
    exact hnv v ((hlift_uniq v v' hcomap).symm)
  haveI : ∀ v : Place K F, Module.Finite K v.ResidueField := fun v => IsCurveOver.finiteResidue v
  haveI : ∀ v' : Place K' F', Module.Finite K' v'.ResidueField :=
    fun v' => IsCurveOver.finiteResidue v'

  set D₀' : Divisor K' F' := Finsupp.mapDomain lift D₀ with hD₀'def
  have hdegEq : Divisor.degree D₀' = Divisor.degree D₀ := by
    rw [Divisor.degree_eq_sum_support, Divisor.degree_eq_sum_support, hD₀'def,
      Finsupp.mapDomain_support_of_injective hlift_inj,
      Finset.sum_image (fun a _ b _ h => hlift_inj h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finsupp.mapDomain_apply_of_injective hlift_inj,
      show ((lift v).deg : ℤ) = 1 from by
        exact_mod_cast Place.deg_eq_one_of_isAlgClosed_of_finite (lift v),
      show ((v.deg : ℤ)) = 1 from by exact_mod_cast Place.deg_eq_one_of_isAlgClosed_of_finite v]
  haveI : FiniteDimensional K ↥(riemannRochSpace D₀) := hD₀.finite
  have hellEq : ell (K := K') D₀' = ell (K := K) D₀ := by
    rw [hD₀'def]
    exact ell_mapDomain_eq_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen
      lift hlift_ord hlift_inj hlift_new D₀

  have hbound : Divisor.degree D₀' - (ell (K := K') D₀' : ℤ) ≤ γ' - 1 := by
    have hIF := (hγ' D₀').2
    have hnn : (0:ℤ) ≤ (indexOfSpecialty (K := K') D₀' : ℤ) := Int.natCast_nonneg _
    linarith
  rw [hdegEq, hellEq, hkey] at hbound
  have hγle : γ ≤ γ' := by linarith
  rw [hγeq, hγeq'] at hγle
  exact_mod_cast hγle

/-- **The genus does not rise under an algebraically closed constant extension.**  Statement from
`Theorems/Thm_AlgebraicCurve_genusFF_le_of_constantFieldExtension_of_isAlgClosed.lean`; proof after
the pin's `S_` file, the mirror of the previous row:
`exists_indexOfSpecialty_mapDomain_eq_zero_…` gives a `K`-divisor whose image has vanishing index of
specialty, and the two degree-`ell` identities at it force `γ' ≤ γ`. -/
theorem genusFF_le_of_constantFieldExtension_of_isAlgClosed (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    genusFF K' F' ≤ genusFF K F := by
  classical

  obtain ⟨x, hxt, hxfd⟩ := id hfg
  obtain ⟨x', hxt', hxfd'⟩ := id hfg'
  haveI : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional hxt hxfd
  haveI : Algebra.EssFiniteType K' F' :=
    essFiniteType_of_transcendental_of_finiteDimensional hxt' hxfd'
  have hCAB : ConstantsAreBase K F := constantsAreBase hfg
  have hCAB' : ConstantsAreBase K' F' := constantsAreBase hfg'
  haveI : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  haveI : HasPrincipalDivisors K' F' := IsCurveOver.hasPrincipalDivisors

  obtain ⟨γ, hγ⟩ := exists_genus_riemannIndex_of_isCurveOver (K := K) (F := F) hCAB
  obtain ⟨γ', hγ'⟩ := exists_genus_riemannIndex_of_isCurveOver (K := K') (F := F') hCAB'
  have hγeq : γ = (genusFF K F : ℤ) := by
    have h0 := (hγ 0).2
    rw [show Divisor.degree (0 : Divisor K F) = 0 from map_zero _,
      ell_zero_eq_one_of_constantsAreBase hCAB,
      indexOfSpecialty_eq_finrank_H1 (K := K) (F := F) 0] at h0
    unfold genusFF; push_cast at h0 ⊢; linarith
  have hγeq' : γ' = (genusFF K' F' : ℤ) := by
    have h0 := (hγ' 0).2
    rw [show Divisor.degree (0 : Divisor K' F') = 0 from map_zero _,
      ell_zero_eq_one_of_constantsAreBase hCAB',
      indexOfSpecialty_eq_finrank_H1 (K := K') (F := F') 0] at h0
    unfold genusFF; push_cast at h0 ⊢; linarith

  have hX := fun P =>
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen P
  choose lift hlift_comap hlift_ord hlift_uniq using hX
  have hlift_inj : Function.Injective lift := fun P Q h => by
    have hP := hlift_comap P; have hQ := h ▸ hlift_comap Q
    exact Place.ext (hP.symm.trans hQ)
  have hlift_new : ∀ v' : Place K' F', (∀ v, lift v ≠ v') →
      ∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring :=
    fun v' hnv v hcomap => hnv v ((hlift_uniq v v' hcomap).symm)
  haveI : ∀ v : Place K F, Module.Finite K v.ResidueField := fun v => IsCurveOver.finiteResidue v
  haveI : ∀ v' : Place K' F', Module.Finite K' v'.ResidueField :=
    fun v' => IsCurveOver.finiteResidue v'

  obtain ⟨D, hiD'⟩ :=
    exists_indexOfSpecialty_mapDomain_eq_zero_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen lift hlift_ord hlift_inj
  set D' : Divisor K' F' := Finsupp.mapDomain lift D with hD'def

  have hdegEq : Divisor.degree D' = Divisor.degree D := by
    rw [Divisor.degree_eq_sum_support, Divisor.degree_eq_sum_support, hD'def,
      Finsupp.mapDomain_support_of_injective hlift_inj,
      Finset.sum_image (fun a _ b _ h => hlift_inj h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finsupp.mapDomain_apply_of_injective hlift_inj,
      show ((lift v).deg : ℤ) = 1 from by
        exact_mod_cast Place.deg_eq_one_of_isAlgClosed_of_finite (lift v),
      show ((v.deg : ℤ)) = 1 from by exact_mod_cast Place.deg_eq_one_of_isAlgClosed_of_finite v]

  obtain ⟨hne, hfd0, γ₀, D₀, hD₀⟩ := stichtenothGenusExists_of_isCurveOver (K := K) (F := F) hCAB
  haveI : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) := hfd0
  haveI hfdD : FiniteDimensional K ↥(riemannRochSpace D) := finiteDimensional_lSpace D
  have hellEq : ell (K := K') D' = ell (K := K) D := by
    rw [hD'def]
    exact ell_mapDomain_eq_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen
      lift hlift_ord hlift_inj hlift_new D

  have hiD : (0:ℤ) ≤ γ - γ' := by
    have h1 := (hγ' D').2
    rw [hiD', Nat.cast_zero] at h1
    have h2 : (ell (K := K') D' : ℤ) = Divisor.degree D' + 1 - γ' := by linarith
    rw [hdegEq, hellEq] at h2
    have h3 := (hγ D).2
    have hnn : (0:ℤ) ≤ (indexOfSpecialty (K := K) D : ℤ) := Int.natCast_nonneg _
    linarith
  have hγle : γ' ≤ γ := by linarith
  rw [hγeq, hγeq'] at hγle
  exact_mod_cast hγle

/-- **The genus is invariant under an algebraically closed constant extension.**  Statement from
`Theorems/Thm_AlgebraicCurve_genusFF_eq_of_constantFieldExtension_of_isAlgClosed.lean`; it is the
`Nat.le_antisymm` of the two rows above, in the pin's order. -/
theorem genusFF_eq_of_constantFieldExtension_of_isAlgClosed (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    genusFF K' F' = genusFF K F :=
  Nat.le_antisymm
    (genusFF_le_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen)
    (le_genusFF_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen)

end AlgebraicCurve

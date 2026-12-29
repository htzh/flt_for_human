/-
  The Dirichlet coefficients of a narrow ray class `L`-series, seen as a sum over ideals.

  `rayClassLSeries K 𝔣 χ` is defined as a finite sum, over the narrow ray classes, of ordinary Dirichlet
  series over `ℕ`. This module rewrites it as a single sum over the nonzero integral ideals,

    `rayClassLSeries K 𝔣 χ s = ∑'_J chiIdeal K 𝔣 χ J · |N J|^{-s}`  (`1 < s.re`),

  which is the form the unfolding consumes: the character `chiIdeal` carries the coprimality of `J` with
  `𝔣` (it is `0` off the coprime ideals), so the sum needs no separate indicator. The route is
  coefficient-wise: regroup over norm fibres, then match the ray class of an ideal with its class in the
  finite quotient.

-/
module

public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.CompletedZeta
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs
public import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField NumberField.InfinitePlace NumberField.CompletedDedekindZeta
open NumberField.RayClass NumberField.RayClassCharacter NumberField.RayClassLSeries
open _root_.Complex hiding exp
open scoped Classical nonZeroDivisors

noncomputable section

namespace NumberField.RayClassLSeries

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)

private abbrev absNormFiber (n : ℕ) : Type :=
  {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm (J : Ideal (𝓞 K)) = n}

/-- The coefficient fiber of `rayZetaCoeff`: the nonzero integral ideals of norm `n` whose ray class
is `C`. -/
private abbrev rayCoeffFiber (C : NarrowRayClassGroup K 𝔣) (n : ℕ) : Type :=
  {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n ∧
    ∃ hc : FractionalIdeal.mk0 K I ∈ coprimeToModulus K 𝔣,
      NarrowRayClassGroup.mk K 𝔣 ⟨FractionalIdeal.mk0 K I, hc⟩ = C}

/-- `chiIdeal` read on the integral ideals of a fixed norm. -/
private abbrev chiIdealFiber (n : ℕ) (J : absNormFiber K n) : ℂ :=
  chiIdeal K 𝔣 χ (((J.1 : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)

/-- The `χ`-weighted class average of `rayZetaCoeff` at norm `n`. -/
private abbrev rayCoeffAvg (n : ℕ) : ℂ :=
  ∑' C : NarrowRayClassGroup K 𝔣, χ C * (rayZetaCoeff K 𝔣 C n : ℂ)

/-- `rayZetaCoeff` is the cardinality of its coefficient fiber. -/
private lemma rayZetaCoeff_eq_natCard_rayCoeffFiber (C : NarrowRayClassGroup K 𝔣) (n : ℕ) :
    rayZetaCoeff K 𝔣 C n = Nat.card (rayCoeffFiber K 𝔣 C n) := rfl

-- The pin's `haveI` registers the `Finite` instance that `Finite.of_injective` needs; `have` would
-- drop it from instance search, so the style linter is suppressed.
set_option linter.style.haveILetI false in
/-- The norm fibers of the nonzero integral ideals are finite. -/
private lemma finite_absNormFiber (n : ℕ) : Finite (absNormFiber K n) := by
  haveI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  refine Finite.of_injective
    (fun J : absNormFiber K n => (⟨J.1.1, J.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n})) ?_
  intro a b hab
  have h : (a.1.1 : Ideal (𝓞 K)) = b.1.1 :=
    congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => x.1) hab
  exact Subtype.ext (Subtype.ext h)

-- The pin's `haveI` registers the `Finite` instance that `Finite.of_injective` needs; `have` would
-- drop it from instance search, so the style linter is suppressed.
set_option linter.style.haveILetI false in
/-- The coefficient fibers of a fixed norm are finite. -/
private lemma finite_rayCoeffFiber (C : NarrowRayClassGroup K 𝔣) (n : ℕ) :
    Finite (rayCoeffFiber K 𝔣 C n) := by
  haveI := finite_absNormFiber K n
  refine Finite.of_injective
    (fun J : rayCoeffFiber K 𝔣 C n => (⟨J.1, J.2.1⟩ : absNormFiber K n)) ?_
  intro a b hab
  have h : a.1 = b.1 := congrArg (fun x : absNormFiber K n => x.1) hab
  exact Subtype.ext h

-- The pin's `haveI` registers the `Finite` instance that `isOfFinOrder_of_finite` needs; `have` would
-- drop it from instance search, so the style linter is suppressed.
set_option linter.style.haveILetI false in
/-- The values of a monoid homomorphism from a finite group to `ℂ` have norm `1`. -/
private lemma norm_monoidHom_apply_eq_one (h𝔣 : 𝔣 ≠ ⊥) (y : NarrowRayClassGroup K 𝔣) :
    ‖χ y‖ = 1 := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := NumberField.RayClass.finite K h𝔣
  exact (χ.isOfFinOrder (isOfFinOrder_of_finite y)).norm_eq_one

/-- `chiIdeal` has norm at most `1`. -/
lemma norm_chiIdeal_le_one (h𝔣 : 𝔣 ≠ ⊥) (I : FractionalIdeal (𝓞 K)⁰ K) :
    ‖chiIdeal K 𝔣 χ I‖ ≤ 1 := by
  rw [chiIdeal]
  split_ifs with h hc
  · rw [norm_monoidHom_apply_eq_one K 𝔣 χ h𝔣]
  · simp
  · simp

/-- On a nonzero integral ideal coprime to `𝔣`, `chiIdeal` is `χ` of its ray class. -/
private lemma chiIdeal_apply_of_coprime (J : (Ideal (𝓞 K))⁰)
    (hc : FractionalIdeal.mk0 K J ∈ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
      = χ (NarrowRayClassGroup.mk K 𝔣 ⟨FractionalIdeal.mk0 K J, hc⟩) := by
  have hne : (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact mem_nonZeroDivisors_iff_ne_zero.mp J.2
  have hunit : Units.mk0 (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K) hne
      = FractionalIdeal.mk0 K J :=
    Units.ext (by rw [Units.val_mk0, FractionalIdeal.coe_mk0])
  rw [chiIdeal, dite_eq_left hne, hunit, dite_eq_left hc]

/-- On a nonzero integral ideal not coprime to `𝔣`, `chiIdeal` vanishes. -/
private lemma chiIdeal_apply_of_not_coprime (J : (Ideal (𝓞 K))⁰)
    (hc : FractionalIdeal.mk0 K J ∉ coprimeToModulus K 𝔣) :
    chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have hne : (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact mem_nonZeroDivisors_iff_ne_zero.mp J.2
  have hunit : Units.mk0 (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K) hne
      = FractionalIdeal.mk0 K J :=
    Units.ext (by rw [Units.val_mk0, FractionalIdeal.coe_mk0])
  rw [chiIdeal, dite_eq_left hne, hunit, dite_eq_right hc]

-- The pin's `haveI` registers the `Finite` instance that `Nat.card_le_card_of_injective` needs;
-- `have` would drop it from instance search, so the style linter is suppressed.
set_option linter.style.haveILetI false in
/-- A per-class coefficient is bounded by the number of all nonzero integral ideals of that norm. -/
private lemma rayZetaCoeff_le_card_absNormFiber (C : NarrowRayClassGroup K 𝔣) (n : ℕ) :
    rayZetaCoeff K 𝔣 C n ≤ Nat.card (absNormFiber K n) := by
  haveI := finite_absNormFiber K n
  rw [rayZetaCoeff_eq_natCard_rayCoeffFiber]
  refine Nat.card_le_card_of_injective
    (fun J : rayCoeffFiber K 𝔣 C n => (⟨J.1, J.2.1⟩ : absNormFiber K n)) ?_
  intro a b hab
  have h : a.1 = b.1 := congrArg (fun x : absNormFiber K n => x.1) hab
  exact Subtype.ext h

/-- The Dirichlet series of a per-class coefficient function converges for `1 < s.re`. -/
private lemma LSeriesSummable_rayZetaCoeff {s : ℂ} (hs : 1 < s.re)
    (C : NarrowRayClassGroup K 𝔣) :
    LSeriesSummable (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s := by
  have hcard : ∀ {n : ℕ}, n ≠ 0 →
      Nat.card (absNormFiber K n) = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    fun {n} hn => absNorm_fiberCard K hn
  have hG : LSeriesSummable (fun n => (Nat.card (absNormFiber K n) : ℂ)) s := by
    have hterm : LSeries.term (fun n => (Nat.card (absNormFiber K n) : ℂ)) s
        = LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [LSeries.term_zero, LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
          div_eq_mul_inv, ← Complex.cpow_neg, hcard hn]
    rw [LSeriesSummable, hterm]
    exact LSeriesSummable_dedekindZeta K hs
  refine Summable.of_norm_bounded
    (g := fun n => ‖LSeries.term (fun n => (Nat.card (absNormFiber K n) : ℂ)) s n‖)
    hG.norm (fun n => ?_)
  exact LSeries.norm_term_le s (by
    rw [Complex.norm_natCast, Complex.norm_natCast]
    exact_mod_cast rayZetaCoeff_le_card_absNormFiber K 𝔣 C n)

-- The pin's `haveI`s register the `Finite`/`Fintype` instances that `tsum_fintype` needs; `have` would
-- drop them from instance search, so the style linter is suppressed.
set_option linter.style.haveILetI false in
/-- The class average of the `n`-th L-series terms is the `n`-th term of the class-averaged
coefficient function. -/
private lemma tsum_chi_term_eq_term_rayCoeffAvg (h𝔣 : 𝔣 ≠ ⊥) (s : ℂ) (n : ℕ) :
    (∑' C : NarrowRayClassGroup K 𝔣,
        χ C * LSeries.term (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s n)
      = LSeries.term (fun n => rayCoeffAvg K 𝔣 χ n) s n := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := NumberField.RayClass.finite K h𝔣
  haveI : Fintype (NarrowRayClassGroup K 𝔣) := Fintype.ofFinite _
  have hfun : (fun n => rayCoeffAvg K 𝔣 χ n)
      = fun n => ∑ C : NarrowRayClassGroup K 𝔣, χ C * (rayZetaCoeff K 𝔣 C n : ℂ) := by
    funext m
    rw [rayCoeffAvg, tsum_fintype]
  rw [hfun, tsum_fintype]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero,
      Finset.sum_eq_zero (fun C _ => by rw [LSeries.term_zero, mul_zero])]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [LSeries.term_of_ne_zero hn]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun C _ => by rw [mul_div_assoc])

-- The pin's `haveI`s register the `Finite`/`Fintype` instances that `tsum_fintype` needs; `have` would
-- drop them from instance search, so the style linter is suppressed.
set_option linter.style.haveILetI false in
/-- The ray class L-series is the Dirichlet series of the class-averaged coefficient function. -/
private lemma rayClassLSeries_eq_LSeries_rayCoeffAvg (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    rayClassLSeries K 𝔣 χ s = LSeries (fun n => rayCoeffAvg K 𝔣 χ n) s := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := NumberField.RayClass.finite K h𝔣
  haveI : Fintype (NarrowRayClassGroup K 𝔣) := Fintype.ofFinite _
  have hsumm : ∀ C : NarrowRayClassGroup K 𝔣,
      LSeriesSummable (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s :=
    fun C => LSeriesSummable_rayZetaCoeff K 𝔣 hs C
  rw [rayClassLSeries, tsum_fintype]
  calc ∑ C, χ C * rayZeta K 𝔣 C s
      = ∑ C, ∑' n, χ C * LSeries.term (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s n := by
        refine Finset.sum_congr rfl (fun C _ => ?_)
        rw [rayZeta, LSeries, ← tsum_mul_left]
    _ = ∑' n, ∑ C, χ C * LSeries.term (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s n :=
        (Summable.tsum_finsetSum (s := Finset.univ)
          (fun C _ => (hsumm C).mul_left (χ C))).symm
    _ = ∑' n, ∑' C : NarrowRayClassGroup K 𝔣,
          χ C * LSeries.term (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s n :=
        tsum_congr (fun n => (tsum_fintype (f := fun C : NarrowRayClassGroup K 𝔣 =>
          χ C * LSeries.term (fun n => (rayZetaCoeff K 𝔣 C n : ℂ)) s n)).symm)
    _ = ∑' n, LSeries.term (fun n => rayCoeffAvg K 𝔣 χ n) s n :=
        tsum_congr (fun n => tsum_chi_term_eq_term_rayCoeffAvg K 𝔣 χ h𝔣 s n)
    _ = LSeries (fun n => rayCoeffAvg K 𝔣 χ n) s := rfl

/-- The ray class of a nonzero integral ideal coprime to `𝔣`, packaged as an equivalence between the
sigma type of the coefficient fibers and the coprime part of a norm fiber. -/
private def classFiberEquiv (n : ℕ) :
    (Σ C : NarrowRayClassGroup K 𝔣, rayCoeffFiber K 𝔣 C n) ≃
      {J : absNormFiber K n //
        FractionalIdeal.mk0 K (J : (Ideal (𝓞 K))⁰) ∈ coprimeToModulus K 𝔣} where
  toFun x := ⟨⟨x.2.1, x.2.2.1⟩, x.2.2.2.choose⟩
  invFun y := ⟨NarrowRayClassGroup.mk K 𝔣
      ⟨FractionalIdeal.mk0 K (y.1 : (Ideal (𝓞 K))⁰), y.2⟩,
    ⟨(y.1 : (Ideal (𝓞 K))⁰), y.1.2, ⟨y.2, rfl⟩⟩⟩
  left_inv x := by
    obtain ⟨C, J, hJ, hc, hC⟩ := x
    simp only
    subst hC
    rfl
  right_inv y := by
    obtain ⟨⟨J, hJ⟩, hc⟩ := y
    rfl

-- The pin's `haveI` wall registers the `Finite`/`Fintype` instances that `tsum_fintype`,
-- `Fintype.sum_sigma` and `Fintype.sum_equiv` need; `have` would drop them from instance search.
set_option linter.style.haveILetI false in
/-- The class sum of the per-class coefficient functions is the sum of the `chiIdeal` values over
the integral ideals of norm `n`. -/
private lemma sum_rayClassCoeff_eq_sum_chiIdeal (h𝔣 : 𝔣 ≠ ⊥) (n : ℕ) :
    rayCoeffAvg K 𝔣 χ n = ∑' J : absNormFiber K n, chiIdealFiber K 𝔣 χ n J := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := NumberField.RayClass.finite K h𝔣
  haveI : Fintype (NarrowRayClassGroup K 𝔣) := Fintype.ofFinite _
  haveI : Finite (absNormFiber K n) := finite_absNormFiber K n
  haveI : Fintype (absNormFiber K n) := Fintype.ofFinite _
  haveI : ∀ C : NarrowRayClassGroup K 𝔣, Finite (rayCoeffFiber K 𝔣 C n) :=
    fun C => finite_rayCoeffFiber K 𝔣 C n
  haveI : ∀ C : NarrowRayClassGroup K 𝔣, Fintype (rayCoeffFiber K 𝔣 C n) :=
    fun C => Fintype.ofFinite _
  rw [rayCoeffAvg, tsum_fintype, tsum_fintype]
  have h1 : (∑ C : NarrowRayClassGroup K 𝔣, χ C * (rayZetaCoeff K 𝔣 C n : ℂ))
      = ∑ x : (Σ C : NarrowRayClassGroup K 𝔣, rayCoeffFiber K 𝔣 C n), χ x.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [rayZetaCoeff_eq_natCard_rayCoeffFiber, mul_comm, Nat.card_eq_fintype_card,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  have h2 : (∑ x : (Σ C : NarrowRayClassGroup K 𝔣, rayCoeffFiber K 𝔣 C n), χ x.1)
      = ∑ y : {J : absNormFiber K n //
            FractionalIdeal.mk0 K (J : (Ideal (𝓞 K))⁰) ∈ coprimeToModulus K 𝔣},
          chiIdealFiber K 𝔣 χ n y.1 := by
    refine Fintype.sum_equiv (classFiberEquiv K 𝔣 n) (fun x => χ x.1)
      (fun y => chiIdealFiber K 𝔣 χ n y.1) (fun x => ?_)
    obtain ⟨C, J, hJ, hc, hC⟩ := x
    show χ C = chiIdeal K 𝔣 χ (((J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [chiIdeal_apply_of_coprime K 𝔣 χ J hc, hC]
  have h3 : (∑ y : {J : absNormFiber K n //
            FractionalIdeal.mk0 K (J : (Ideal (𝓞 K))⁰) ∈ coprimeToModulus K 𝔣},
          chiIdealFiber K 𝔣 χ n y.1)
      = ∑ J : absNormFiber K n, chiIdealFiber K 𝔣 χ n J := by
    set q : absNormFiber K n → Prop :=
      fun J => FractionalIdeal.mk0 K (J : (Ideal (𝓞 K))⁰) ∈ coprimeToModulus K 𝔣 with hq
    have hsub : (∑ J : {J : absNormFiber K n // q J}, chiIdealFiber K 𝔣 χ n ↑J)
        = ∑ J ∈ Finset.univ.filter q, chiIdealFiber K 𝔣 χ n J :=
      (Finset.sum_subtype (s := Finset.univ.filter q) (fun x => by simp)
        (f := fun J => chiIdealFiber K 𝔣 χ n J)).symm
    have hfilter : (∑ J ∈ Finset.univ.filter q, chiIdealFiber K 𝔣 χ n J)
        = ∑ J : absNormFiber K n, chiIdealFiber K 𝔣 χ n J :=
      Fintype.sum_subset (fun J hJ => by
        by_contra hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact hJ (chiIdeal_apply_of_not_coprime K 𝔣 χ J.1 hc))
    exact hsub.trans hfilter
  rw [h1, h2, h3]

-- The pin's `haveI`s register the `Finite`/`Fintype` instances that the fiberwise sums and
-- `tsum_fintype` need; `have` would drop them from instance search.
set_option linter.style.haveILetI false in
/-- The Dirichlet series of the class-averaged coefficient function is the Dirichlet series of
`chiIdeal` over the nonzero integral ideals. -/
private lemma LSeries_rayCoeffAvg_eq_tsum_chiIdeal (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => rayCoeffAvg K 𝔣 χ n) s
      = ∑' J : (Ideal (𝓞 K))⁰,
          chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
            * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s) := by
  haveI : ∀ n : ℕ, Finite (absNormFiber K n) := fun n => finite_absNormFiber K n
  haveI : ∀ n : ℕ, Fintype (absNormFiber K n) := fun n => Fintype.ofFinite _
  have hsumm : Summable (fun J : (Ideal (𝓞 K))⁰ =>
      chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
        * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)) := by
    refine Summable.of_norm_bounded
      (g := fun J : (Ideal (𝓞 K))⁰ => ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖)
      (summable_idealNorm_cpow_neg K hs).norm (fun J => ?_)
    calc ‖chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
          * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖
        = ‖chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)‖
            * ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖ := norm_mul _ _
      _ ≤ 1 * ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖ := by
          gcongr
          exact norm_chiIdeal_le_one K 𝔣 χ h𝔣 _
      _ = ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖ := one_mul _
  have hfiber : ∀ n : ℕ,
      (∑' J : absNormFiber K n,
          chiIdeal K 𝔣 χ (((J.1 : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
            * ((Ideal.absNorm (J.1 : Ideal (𝓞 K)) : ℂ)) ^ (-s))
        = rayCoeffAvg K 𝔣 χ n * (n : ℂ) ^ (-s) := by
    intro n
    have hsplit : (∑' J : absNormFiber K n,
          chiIdeal K 𝔣 χ (((J.1 : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
            * ((Ideal.absNorm (J.1 : Ideal (𝓞 K)) : ℂ)) ^ (-s))
        = (∑' J : absNormFiber K n, chiIdealFiber K 𝔣 χ n J) * (n : ℂ) ^ (-s) := by
      rw [← tsum_mul_right]
      exact tsum_congr (fun J => by rw [chiIdealFiber, J.2])
    rw [hsplit, ← sum_rayClassCoeff_eq_sum_chiIdeal K 𝔣 χ h𝔣 n]
  have hsig : Summable (fun p : (Σ n : ℕ, absNormFiber K n) =>
      chiIdeal K 𝔣 χ (((p.2.1 : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
        * ((Ideal.absNorm (p.2.1 : Ideal (𝓞 K)) : ℂ)) ^ (-s)) :=
    (Equiv.sigmaFiberEquiv
      (fun J : (Ideal (𝓞 K))⁰ => Ideal.absNorm (J : Ideal (𝓞 K)))).summable_iff.mpr hsumm
  have hstep : (∑' J : (Ideal (𝓞 K))⁰,
        chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
          * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s))
      = ∑' n : ℕ, rayCoeffAvg K 𝔣 χ n * (n : ℂ) ^ (-s) :=
    ((Equiv.tsum_eq (Equiv.sigmaFiberEquiv
        (fun J : (Ideal (𝓞 K))⁰ => Ideal.absNorm (J : Ideal (𝓞 K))))
        (fun J : (Ideal (𝓞 K))⁰ => chiIdeal K 𝔣 χ
          (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
            * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s))).symm.trans
      (tsum_congr (fun p => by rw [Equiv.sigmaFiberEquiv_apply]))).trans
      ((Summable.tsum_sigma hsig).trans (tsum_congr hfiber))
  have hLs : LSeries (fun n => rayCoeffAvg K 𝔣 χ n) s
      = ∑' n : ℕ, rayCoeffAvg K 𝔣 χ n * (n : ℂ) ^ (-s) := by
    rw [LSeries]
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · have hs0 : s ≠ 0 := by
        rintro rfl
        norm_num at hs
      rw [LSeries.term_zero,
        show ((0 : ℕ) : ℂ) = 0 from by norm_num,
        Complex.zero_cpow (neg_ne_zero.mpr hs0), mul_zero]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
  exact hLs.trans hstep.symm

theorem rayClassLSeries_eq_tsum_chiIdeal (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    rayClassLSeries K 𝔣 χ s
      = ∑' J : (Ideal (𝓞 K))⁰,
          chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
            * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s) :=
  (rayClassLSeries_eq_LSeries_rayCoeffAvg K 𝔣 χ h𝔣 hs).trans
    (LSeries_rayCoeffAvg_eq_tsum_chiIdeal K 𝔣 χ h𝔣 hs)

end NumberField.RayClassLSeries

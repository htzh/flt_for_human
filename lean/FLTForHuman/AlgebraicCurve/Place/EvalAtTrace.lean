/-
The trace on a fibre: at a rational place `v` of `F`, with every place of the fibre of `v` in `F'`
rational and `f` a unit there, the value of the trace of `f` is the ramification-weighted sum of the
values of `f` over the fibre.

The statement is transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); the proof body is the port's, following the pin's
`S_` file.  The pin's private engine — the trace of the quotient by the conductor, its decomposition
as a sum over the fibre ideals, and the splitting of the trace over the coprime product by the
Chinese remainder theorem — stays private here, exactly as the pin keeps it below its headline.  The
conductor's factorisation, the coprimality of the fibre ideals and the residue computation at a fibre
centre are the norm-side rows of `Place/EvalAtNorm.lean`, reused rather than re-proved.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_evalAt_trace_eq_sum_fiber.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_evalAt_trace_eq_sum_fiber.lean   -- comparable copy
-/

import FLTForHuman.AlgebraicCurve.Place.EvalAtNorm
import FLTForHuman.AlgebraicCurve.Place.IntegralClosureAtFiber
import Mathlib.RingTheory.Trace.Quotient

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve

/-! ### The trace of a subsingleton algebra and of a nilpotent perturbation -/

section AbstractTrace

private theorem trace_of_subsingleton {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Subsingleton A] (a : A) : Algebra.trace R A a = 0 := by
  rw [Algebra.trace_apply, Subsingleton.elim ((Algebra.lmul R A) a) 0, map_zero]

private theorem trace_eq_smul_finrank_of_isNilpotent_sub_algebraMap {R A : Type*} [CommRing R]
    [IsReduced R] [StrongRankCondition R] [CommRing A] [Algebra R A] [Module.Free R A] {a : A}
    {μ : R} (h : IsNilpotent (a - algebraMap R A μ)) :
    Algebra.trace R A a = Module.finrank R A • μ := by
  have hzero : Algebra.trace R A (a - algebraMap R A μ) = 0 :=
    (Algebra.isNilpotent_trace_of_isNilpotent h).eq_zero
  have hsplit : a = (a - algebraMap R A μ) + algebraMap R A μ := by abel
  rw [hsplit, map_add, hzero, zero_add, Algebra.trace_algebraMap]

end AbstractTrace

/-! ### The trace over the fibre ideals -/

section Engine

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [CharZero F]

namespace Place

variable (v : Place K F) [HasPrincipalDivisors K F']

private instance : Module.Free v.toValuationSubring (integralClosureAt F' v) :=
  Module.free_of_finite_type_torsion_free'

private instance : DecidableEq (Place K F') := Classical.decEq _

private instance fiberIdealQuotientAlgebra (w : Place K F') :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberIdeal v w) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberIdeal v w))

private instance prodFiberIdealQuotientAlgebra (s : Finset (Place K F')) :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_prod_fiberIdeal v s))

omit [CharZero F] in

/-- The trace over a product of pairwise coprime fibre ideals is the sum of the traces over the
factors: the Chinese remainder theorem splits the quotient, and the trace of a product algebra is
the sum of the traces of the components. -/
private theorem trace_mk_prod_fiberIdeal (c : integralClosureAt F' v)
    (s : Finset (Place K F')) :
    Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w)
        (Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c)
      = ∑ w ∈ s,
          Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
            (integralClosureAt F' v ⧸ fiberIdeal v w)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
      have hsub : Subsingleton
          (integralClosureAt F' v ⧸ (∏ w ∈ (∅ : Finset (Place K F')), fiberIdeal v w)) :=
        Ideal.Quotient.subsingleton_iff.mpr (by rw [Finset.prod_empty]; exact Ideal.one_eq_top)
      rw [Finset.sum_empty]
      exact trace_of_subsingleton _
  | cons a s ha ih =>
      have hcop : IsCoprime (fiberIdeal v a) (∏ w ∈ s, fiberIdeal v w) :=
        IsCoprime.prod_right fun w hw => isCoprime_fiberIdeal v (fun h => ha (h ▸ hw))
      have hprod : ∏ w ∈ Finset.cons a s ha, fiberIdeal v w
          = fiberIdeal v a ⊓ ∏ w ∈ s, fiberIdeal v w := by
        rw [Finset.prod_cons, Ideal.mul_eq_inf_of_isCoprime hcop]
      have htowerA : IsScalarTower v.toValuationSubring
          (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberIdeal v a) := IsScalarTower.of_algebraMap_eq' rfl
      have htowerS : IsScalarTower v.toValuationSubring
          (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
        IsScalarTower.of_algebraMap_eq' rfl
      have hfinA : Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberIdeal v a) :=
        finite_quotient_of_conductorLE v (fiberIdeal v a)
      have hfinS : Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
        finite_quotient_of_conductorLE v (∏ w ∈ s, fiberIdeal v w)
      have hfreeA : Module.Free (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberIdeal v a) := Module.Free.of_divisionRing _ _
      have hfreeS : Module.Free (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) := Module.Free.of_divisionRing _ _
      set e : (integralClosureAt F' v ⧸ (∏ w ∈ Finset.cons a s ha, fiberIdeal v w)) ≃+*
          (integralClosureAt F' v ⧸ fiberIdeal v a)
            × (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
        (Ideal.quotEquivOfEq hprod).trans
          (Ideal.quotientInfEquivQuotientProd _ _ hcop) with he
      have hemk : ∀ x : integralClosureAt F' v,
          e (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := by
        intro x
        rw [he, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
        exact Prod.ext
          (by rw [Ideal.quotientInfEquivQuotientProd_fst, Ideal.Quotient.factor_mk])
          (by rw [Ideal.quotientInfEquivQuotientProd_snd, Ideal.Quotient.factor_mk])
      have hkey : Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ Finset.cons a s ha, fiberIdeal v w)
          (Ideal.Quotient.mk (∏ w ∈ Finset.cons a s ha, fiberIdeal v w) c)
            = Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
                ((integralClosureAt F' v ⧸ fiberIdeal v a)
                  × (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w))
                (Ideal.Quotient.mk (fiberIdeal v a) c,
                  Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c) := by
        refine (@Algebra.trace_eq_of_equiv_equiv
          (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ Finset.cons a s ha, fiberIdeal v w)
          (IsLocalRing.ResidueField v.toValuationSubring)
          ((integralClosureAt F' v ⧸ fiberIdeal v a)
            × (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w))
          inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
          (RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring)) e ?_
          (Ideal.Quotient.mk (∏ w ∈ Finset.cons a s ha, fiberIdeal v w) c)).trans ?_
        · refine RingHom.ext fun x => ?_
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
          exact (hemk (algebraMap v.toValuationSubring (integralClosureAt F' v) r)).symm
        · rw [hemk]
          rfl
      rw [hkey, Algebra.trace_prod_apply, Finset.sum_cons, ← ih]

omit [CharZero F] in

/-- The residue of the trace over the integral closure is the sum over the fibre of the traces over
the fibre ideals: the residue is the trace of the reduction modulo the conductor, and the conductor
is the product of the fibre ideals. -/
private theorem residue_trace_eq_sum_fiberTrace (c : integralClosureAt F' v) :
    IsLocalRing.residue v.toValuationSubring
        (Algebra.trace v.toValuationSubring (integralClosureAt F' v) c)
      = ∑ w ∈ v.fiber F',
          Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
            (integralClosureAt F' v ⧸ fiberIdeal v w)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  have hquot := Algebra.trace_quotient_mk (R := v.toValuationSubring)
    (S := integralClosureAt F' v) c
  have he := Ideal.quotEquivOfEq_mk (conductorIdeal_eq_prod_fiber (F' := F') v) c
  have hcompat : RingHom.comp
      (algebraMap (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ ∏ w ∈ v.fiber F', fiberIdeal v w))
      ↑(RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring)) =
      RingHom.comp ↑(Ideal.quotEquivOfEq (conductorIdeal_eq_prod_fiber (F' := F') v))
        (algebraMap (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ (IsLocalRing.maximalIdeal v.toValuationSubring).map
            (algebraMap v.toValuationSubring (integralClosureAt F' v)))) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    exact (Ideal.quotEquivOfEq_mk (conductorIdeal_eq_prod_fiber (F' := F') v)
      (algebraMap v.toValuationSubring (integralClosureAt F' v) r)).symm
  refine Eq.trans ?_ (trace_mk_prod_fiberIdeal v c (v.fiber F'))
  refine Eq.trans hquot.symm ?_
  refine (@Algebra.trace_eq_of_equiv_equiv
    (IsLocalRing.ResidueField v.toValuationSubring)
    (integralClosureAt F' v ⧸ (IsLocalRing.maximalIdeal v.toValuationSubring).map
      (algebraMap v.toValuationSubring (integralClosureAt F' v)))
    (IsLocalRing.ResidueField v.toValuationSubring)
    (integralClosureAt F' v ⧸ ∏ w ∈ v.fiber F', fiberIdeal v w)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring))
    (Ideal.quotEquivOfEq (conductorIdeal_eq_prod_fiber (F' := F') v)) hcompat
    (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal v.toValuationSubring).map
      (algebraMap v.toValuationSubring (integralClosureAt F' v))) c)).trans ?_
  rw [he]
  rfl

omit [CharZero F] [HasPrincipalDivisors K F'] in

/-- At a rational place of the fibre the quotient by the fibre ideal has `K`-dimension the
ramification index and the image of `c` is a constant modulo a nilpotent, so its trace is that
constant times the ramification index. -/
private theorem trace_mk_fiberIdeal_eq_sum {c : integralClosureAt F' v}
    (hc : algebraMap (integralClosureAt F' v) F' c ≠ 0) {w : Place K F'}
    (hw : w.restrict F = v) (hwrat : w.IsRational) (hvrat : v.IsRational)
    (hord : w.ord (algebraMap (integralClosureAt F' v) F' c) = 0) :
    Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ fiberIdeal v w)
        (Ideal.Quotient.mk (fiberIdeal v w) c)
      = w.ramificationIndex F • algebraMap K v.ResidueField
          (w.evalAt (algebraMap (integralClosureAt F' v) F' c)) := by
  have hsub := sub_algebraMap_evalAt_mem_fiberCenter hw hwrat hc hord
  have hnil := isNilpotent_mk_sub_algebraMap hw hsub
  have hfree : Module.Free (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ (fiberCenter F' v hw).asIdeal ^
        (IsLocalRing.maximalIdeal v.toValuationSubring).ramificationIdx'
          (fiberCenter F' v hw).asIdeal) := Module.Free.of_divisionRing _ _
  refine Eq.trans (b := Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ (fiberCenter F' v hw).asIdeal ^
        (IsLocalRing.maximalIdeal v.toValuationSubring).ramificationIdx'
          (fiberCenter F' v hw).asIdeal)
      (Ideal.Quotient.mk _ c)) ?_ ?_
  · refine (@Algebra.trace_eq_of_equiv_equiv
      (IsLocalRing.ResidueField v.toValuationSubring) (integralClosureAt F' v ⧸ fiberIdeal v w)
      (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ (fiberCenter F' v hw).asIdeal ^
        (IsLocalRing.maximalIdeal v.toValuationSubring).ramificationIdx'
          (fiberCenter F' v hw).asIdeal)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring))
      (Ideal.quotEquivOfEq (fiberIdeal_of_mem v hw)) ?_
      (Ideal.Quotient.mk (fiberIdeal v w) c)).trans ?_
    · refine RingHom.ext fun x => ?_
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
      exact (Ideal.quotEquivOfEq_mk (fiberIdeal_of_mem v hw) _).symm
    · rw [Ideal.quotEquivOfEq_mk]
      rfl
  · rw [trace_eq_smul_finrank_of_isNilpotent_sub_algebraMap hnil,
      finrank_fiberCenterPow hw hwrat hvrat, residue_algebraMap_vs]

omit [CharZero F] in

/-- The residue of the trace over the integral closure is the ramification-weighted sum of the
values of `c` over the fibre. -/
private theorem residue_trace_eq_sum_evalAt (hv : v.IsRational)
    (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) {c : integralClosureAt F' v}
    (hc : algebraMap (integralClosureAt F' v) F' c ≠ 0)
    (hord : ∀ w ∈ v.fiber F', w.ord (algebraMap (integralClosureAt F' v) F' c) = 0) :
    IsLocalRing.residue v.toValuationSubring
        (Algebra.trace v.toValuationSubring (integralClosureAt F' v) c)
      = ∑ w ∈ v.fiber F', w.ramificationIndex F
          • algebraMap K v.ResidueField
              (w.evalAt (algebraMap (integralClosureAt F' v) F' c)) := by
  rw [residue_trace_eq_sum_fiberTrace v c]
  exact Finset.sum_congr rfl fun w hw =>
    trace_mk_fiberIdeal_eq_sum v hc (mem_fiber.mp hw) (hrat w hw) hv (hord w hw)

end Place

end Engine

namespace Place

/-- **The value of a trace is the ramification-weighted sum of the values over the fibre.**
Statement from `Theorems/Thm_AlgebraicCurve_Place_evalAt_trace_eq_sum_fiber.lean`; proof after the
pin's `S_` file: write `f` as an element of the integral closure of the valuation ring of `v`,
compare in the residue field of `v`, and evaluate the residue of the trace fibre by fibre. -/
theorem evalAt_trace_eq_sum_fiber {K F F' : Type*} [Field K] [Field F]
    [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F']
    (v : Place K F) (hv : v.IsRational) (hrat : ∀ w ∈ v.fiber F', Place.IsRational w)
    (f : F') (hf : f ≠ 0) (hord : ∀ w ∈ v.fiber F', w.ord f = 0) :
    v.evalAt (Algebra.trace F F' f) = ∑ w ∈ v.fiber F', w.ramificationIndex F • w.evalAt f := by
  classical
  obtain ⟨c, rfl⟩ := Place.exists_integralClosureAt_of_ord_fiber_nonneg (v := v) hf
    (fun w hw => (hord w hw).ge)
  have htrace : Algebra.trace F F' (algebraMap (integralClosureAt F' v) F' c)
      = algebraMap v.toValuationSubring F
          (Algebra.trace v.toValuationSubring (integralClosureAt F' v) c) := by
    rw [← Algebra.algebraMap_intTrace (A := v.toValuationSubring) (K := F) (L := F')
      (B := integralClosureAt F' v), Algebra.intTrace_eq_trace]
  refine v.algebraMap_residueField_injective ?_
  rw [htrace, Place.algebraMap_evalAt_coe hv,
    residue_trace_eq_sum_evalAt v hv hrat hf hord, map_sum]
  exact Finset.sum_congr rfl fun w _ => (map_nsmul _ _ _).symm

end Place

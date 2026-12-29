/-
# The finite-level period sum and its reduction rows

The period sum of a finitely supported exponent `c : ℍ →₀ ℤ` is the functional
`Σ τ, c τ • ∫_I^τ` on the weight-two cusp forms of `Γ_H(M)`.  This module states it, together
with the reduction rows that make it a function of the divisor of `X_H(M)` that `c` presents,
modulo the period lattice `ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)`:

* `periodAlongOf_smul_sub_mem_periodLatticeOf`: the segment functionals of two
  `Γ_H(M)`-conjugate points differ by a period;
* `periodAlongOf_sub_mem_periodLatticeOf_of_pt_eq`: so do the segment functionals of two points
  carrying the same place;
* `sum_mem_of_placeSum_zero`: a finitely supported integer combination whose coefficient sums
  vanish on every fibre of `D.pt` has period sum in the lattice;
* `periodSum_sub_mem_of_mapDomain_eq`: hence the period sum is a function of
  `Finsupp.mapDomain D.pt c` modulo the lattice.

An exponent is finitely supported by construction, so the last row is a genuinely finite-level
statement: neither a finiteness statement on a fibre of `realizeOf` nor a transversal selection
`∀ᶠ t` enters it.  The mathematics is that of `ModularCurve/Period/HeckeAbelJacobi.lean`: the
first row is the orbit-jump law `PeriodSum.Φ_smul_sub_Φ`, the second the orbit injectivity
`ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH`.

The companion fact is `periodLatticeOf_ne_top`: the lattice is proper as soon as the cusp forms
are non-trivial.  If it were everything then every lattice vector would be twice another one,
while a free `ℤ`-module with a basis is not divisible, so a basis vector would produce `2 k = 1`
in `ℤ`.

The row `principalPeriodSum` is a named target: it is the finite-level Abel statement at
`X_H(M)` — the period sum of the divisor of a nonzero function of the curve vanishes,
`AJ(div x) = 0` for every `x ≠ 0`.
-/
module

public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
public import FLTForHuman.ModularCurve.PeriodSum
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.Period.PeriodLatticeRank

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve UpperHalfPlane
open scoped BigOperators MatrixGroups Topology Classical

namespace ModularCurve

/-- A nonzero weight-two cusp form has a nonzero period: the contrapositive of the
nondegeneracy of the real periods. -/
theorem exists_periodOf_ne_zero {Γ : Subgroup SL(2, ℤ)} [hfin : Γ.FiniteIndex]
    (hS : Nontrivial (CuspForm Γ 2)) : ∃ γ : Γ, periodOf Γ γ ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : CuspForm Γ 2)
  by_contra h
  push Not at h
  refine hf (eq_zero_of_forall_re_periodOf_eq_zero Γ f fun γ => ?_)
  rw [h γ]
  simp

/-- The period lattice is a proper submodule of the dual whenever the cusp forms are non-trivial,
i.e. at genus at least one. -/
theorem periodLatticeOf_ne_top (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (hS : Nontrivial (CuspForm Γ 2)) :
    periodLatticeOf Γ ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨γ, hγ⟩ := exists_periodOf_ne_zero (Γ := Γ) (hfin := hΓ.finiteIndex) hS
  obtain ⟨n, b, -, -⟩ :=
    exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup Γ hΓ
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hx : b.repr ⟨periodOf Γ γ, Submodule.subset_span ⟨γ, rfl⟩⟩ ≠ 0 := by
      intro h
      have hz : (⟨periodOf Γ γ, Submodule.subset_span ⟨γ, rfl⟩⟩ : periodLatticeOf Γ) = 0 := by
        apply b.repr.injective
        rw [h, map_zero]
      exact hγ (congrArg Subtype.val hz)
    exact hx (Finsupp.ext fun i => (IsEmpty.false i).elim)
  set i : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩ with hi
  set w : Module.Dual ℂ (CuspForm Γ 2) := (b i).1 with hw
  have hwmem : w ∈ periodLatticeOf Γ := (b i).2
  have hmem : ((1 / 2 : ℂ) • w) ∈ periodLatticeOf Γ := by
    rw [htop]
    exact Submodule.mem_top
  have h2 : (2 : ℤ) • (⟨(1 / 2 : ℂ) • w, hmem⟩ : periodLatticeOf Γ) = ⟨w, hwmem⟩ := by
    apply Subtype.ext
    calc (2 : ℤ) • ((1 / 2 : ℂ) • w) = (((2 : ℤ) : ℂ)) • ((1 / 2 : ℂ) • w) := by
          rw [Int.cast_smul_eq_zsmul]
      _ = ((((2 : ℤ) : ℂ)) * (1 / 2 : ℂ)) • w := by rw [smul_smul]
      _ = w := by
          rw [show ((((2 : ℤ) : ℂ)) * (1 / 2 : ℂ)) = 1 by norm_num, one_smul]
  have h3 : (b.repr (⟨w, hwmem⟩ : periodLatticeOf Γ)) i = 1 := by
    have hb : (⟨w, hwmem⟩ : periodLatticeOf Γ) = b i := rfl
    rw [hb, Module.Basis.repr_self, Finsupp.single_eq_same]
  have h4 : (2 : ℤ) * (b.repr (⟨(1 / 2 : ℂ) • w, hmem⟩ : periodLatticeOf Γ)) i = 1 := by
    rw [← h3, ← congrArg (fun z : periodLatticeOf Γ => b.repr z i) h2, map_zsmul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  omega

namespace PeriodSum

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- The period sum of a finitely supported exponent: the additive functional
`Σ τ, c τ • ∫_I^τ`.  On exponents it is the port's Abel–Jacobi functional
`PeriodSum.aj`. -/
def periodSum : (ℍ →₀ ℤ) →+ Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) :=
  PeriodSum.aj M H

/-- The period sum of an exponent is the sum of its coefficients times the segment
functionals. -/
theorem periodSum_apply (c : ℍ →₀ ℤ) :
    periodSum c =
      c.sum fun τ n => n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ :=
  PeriodSum.aj_apply M H c

/-- The period sum of a one-point exponent is the corresponding multiple of the segment
functional. -/
theorem periodSum_single (τ : ℍ) (n : ℤ) :
    periodSum (Finsupp.single τ n) =
      n • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ := by
  rw [periodSum, PeriodSum.aj_single]
  rfl

omit [NeZero M] in
/-- The segment functionals of two `Γ_H(M)`-conjugate points differ by a period: the
orbit-jump law of the period. -/
theorem periodAlongOf_smul_sub_mem_periodLatticeOf (γ : CohCarrier.GammaH M H) (τ : ℍ) :
    periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I ((γ : SL(2, ℤ)) • τ) -
        periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  have h := PeriodSum.Φ_smul_sub_Φ (M := M) (H := H) γ τ
  rw [show periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I ((γ : SL(2, ℤ)) • τ) -
        periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ =
      PeriodSum.Φ M H ((γ : SL(2, ℤ)) • τ) - PeriodSum.Φ M H τ from rfl, h]
  exact periodOf_mem_periodLatticeOf _ γ

/-- Two points carrying the same place have segment functionals differing by a period: the
orbit injectivity of the dictionary, read backwards. -/
theorem periodAlongOf_sub_mem_periodLatticeOf_of_pt_eq
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    {τ τ' : ℍ} (h : D.pt τ = D.pt τ') :
    periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ -
        periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ' ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  obtain ⟨γ, hγ, hγτ⟩ :=
    (ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D τ τ').1 h
  have h2 :=
    periodAlongOf_smul_sub_mem_periodLatticeOf (M := M) (H := H)
      (⟨γ, hγ⟩ : CohCarrier.GammaH M H) τ
  rw [hγτ] at h2
  simpa using neg_mem h2

omit [NeZero M] in
/-- A zero-sum combination of segment functionals whose points lie in one class modulo the
lattice is a period. -/
theorem sum_mem_of_forall_sub_mem (s : Finset ℍ) (c : ℍ → ℤ) (τ₀ : ℍ)
    (hτ : ∀ τ ∈ s, periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ -
      periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ₀ ∈
        periodLatticeOf (CohCarrier.GammaH M H))
    (h0 : ∑ τ ∈ s, c τ = 0) :
    (∑ τ ∈ s, c τ • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  have hsplit : (∑ τ ∈ s, c τ •
        periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ)
      = (∑ τ ∈ s, c τ • (periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ -
          periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ₀)) +
        (∑ τ ∈ s, c τ) •
          periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ₀ := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_sub]
    abel
  rw [hsplit, h0, zero_smul, add_zero]
  exact Submodule.sum_mem _ fun τ hτs => Submodule.smul_mem _ _ (hτ τ hτs)

/-- The place-wise zero-sum lemma: a finitely supported integer combination whose coefficient
sum vanishes on every fibre of `D.pt` has period sum in the lattice. -/
theorem sum_mem_of_placeSum_zero
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) (s : Finset ℍ)
    (c : ℍ → ℤ) (h : ∀ v, ∑ τ ∈ s.filter (fun τ => D.pt τ = v), c τ = 0) :
    (∑ τ ∈ s, c τ • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
      periodLatticeOf (CohCarrier.GammaH M H) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image D.pt) (g := D.pt)
    (fun x hx => Finset.mem_image_of_mem D.pt hx)
    (fun τ => c τ • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ)]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hne : (s.filter (fun τ => D.pt τ = v)).Nonempty
  · obtain ⟨τ₀, hτ₀⟩ := hne
    simp only [Finset.mem_filter] at hτ₀
    exact sum_mem_of_forall_sub_mem (M := M) (H := H) _ _ τ₀
      (fun τ hτ => by
        simp only [Finset.mem_filter] at hτ
        exact periodAlongOf_sub_mem_periodLatticeOf_of_pt_eq D (by rw [hτ.2, hτ₀.2]))
      (h v)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    exact Submodule.zero_mem _

omit [NeZero M] in
/-- `mapDomain` reads off the coefficient sums on the fibres of `D.pt`. -/
theorem mapDomain_pt_apply
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) (c : ℍ →₀ ℤ)
    (v : Place ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))) :
    Finsupp.mapDomain D.pt c v = ∑ τ ∈ c.support.filter (fun τ => D.pt τ = v), c τ := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter]

/-- The finite-level reduction: two exponents presenting the same divisor of `X_H(M)` have
period sums differing by a period. -/
theorem periodSum_sub_mem_of_mapDomain_eq
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) {c c' : ℍ →₀ ℤ}
    (h : Finsupp.mapDomain D.pt c = Finsupp.mapDomain D.pt c') :
    periodSum c - periodSum c' ∈ periodLatticeOf (CohCarrier.GammaH M H) := by
  classical
  have hsub : periodSum c - periodSum c' = periodSum (M := M) (H := H) (c - c') := by
    rw [map_sub]
  rw [hsub, periodSum_apply (M := M) (H := H), Finsupp.sum]
  refine sum_mem_of_placeSum_zero (M := M) (H := H) D (c - c').support (fun τ => (c - c') τ) ?_
  intro v
  have hd : Finsupp.mapDomain D.pt (c - c') v = 0 := by
    rw [Finsupp.mapDomain_sub, h, sub_self, Finsupp.zero_apply]
  rw [← mapDomain_pt_apply (M := M) (H := H) D (c - c') v, hd]

/-- The finite-level Abel statement at `X_H(M)`: the period sum of the divisor of a nonzero
function of the curve is zero in the Jacobian, `AJ(div x) = 0` for every `x ≠ 0`, equivalently
`Σ Res = 0` for the form `f dz / x` against every `f : CuspForm (GammaH M H) 2`.

This is a named target. -/
def principalPeriodSum
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) : Prop :=
  ∀ (x : ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))) (_hx : x ≠ 0)
    (Dx : Divisor ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
    (_hDx : ∀ v, Dx v = v.ord x)
    (τ : Place ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) → ℍ)
    (_hτ : ∀ v ∈ Dx.support, D.pt (τ v) = v),
    (∑ v ∈ Dx.support, Dx v • periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I (τ v)) ∈
      periodLatticeOf (CohCarrier.GammaH M H)

end PeriodSum

end ModularCurve

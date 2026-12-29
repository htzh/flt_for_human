/-
The level-`N` modular dictionary: cyclic `N`-torsion subgroups are the level-`N` points.

For an elliptic curve `E` over a field `k` and a field `Ω / k`, a cyclic subgroup
`H ≤ E(Ω)` of order `N` cuts out one of the `N`-isogenies of `E`; the full level-`N` function field
`modularFunctionFieldFullC K N` is by construction generated over `K` by the `q`-expansions
`qExpand K d (jqModC K)` for the divisors `d ∣ N`, so a `K`-embedding of it into `Ω` that sends
`jqModC` to `j(E)` is exactly a level-`N` structure on `E` at `j(E)`.

`ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j` (63 pin lines) is the
composite: the subgroup/root bijection
`exists_equiv_addSubgroup_isAddCyclic_isRoot_modularPolynomial_of_transcendental_j` (cyclic subgroups
`↔` roots of the modular polynomial at `j(E)`) followed by the root/embedding bijection
`exists_equiv_algHom_modularFunctionFieldFullC_isRoot_of_transcendental`.  The content of the row is
the **`Gal(k)`-equivariance**: both halves are natural in `Ω`, so the composite sends the conjugate
subgroup `H.map σ` to the conjugate embedding `σ ∘ ψ`.  This is the bottom of the `X_H` branch: it
identifies the `K`-points of the full-level curve with the cyclic subgroups, i.e. it is the `q`-expansion
model of the moduli interpretation that the `Γ_H` and diamond layers below it act on.

## Port deltas

* Nothing is re-proved: the pin's `solution` is a five-line composite of three imported rows
  (`nonempty_modularPolynomialData`, `…_isRoot_modularPolynomial_of_transcendental_j`,
  `…_isRoot_of_transcendental`) plus `transcendental_algebraMap_iff` (mathlib,
  `Mathlib/RingTheory/Algebraic/Basic.lean`).  All three rows are already public in the port at their
  pin statements, so the module declares the row and nothing else.
* The pin's `attribute [-instance]`/`attribute [-simp]` walls are build hygiene and are not transcribed
  (the proof elaborates without them, as this order's brief allows).

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j.lean>

spec-pin: Theorems/Thm_ModularCurve_exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j.lean
spec-pin: P2M/Sol/S_ModularCurve_exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j.lean
-/
module

public import FLTForHuman.ModularCurve.FullLevelFunctionField
public import FLTForHuman.ModularCurve.FunctionFieldGeneration.ModularPolynomialExistence
public import FLTForHuman.ModularCurve.ModularPolynomialCyclicQuotient

@[expose] public section

set_option autoImplicit false

open AlgebraicCurve ModularCurve WeierstrassCurve WeierstrassCurve.Affine

universe u v in

theorem ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j
    (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j)
    (hfull : Nat.card {P : (E.baseChange Ω).toAffine.Point // N • P = 0} = N ^ 2) :
    ∃ Φ : {H : AddSubgroup (E.baseChange Ω).toAffine.Point // IsAddCyclic H ∧ Nat.card H = N} ≃
        {ψ : modularFunctionFieldFullC K N →ₐ[K] Ω //
          ψ ⟨jqModC K, jqModC_mem_full K N⟩ = algebraMap k Ω E.j},
      ∀ (σ : Ω ≃ₐ[k] Ω) (H H' : {H : AddSubgroup (E.baseChange Ω).toAffine.Point //
          IsAddCyclic H ∧ Nat.card H = N}),
        H'.1 = H.1.map (WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω)) →
          ((Φ H').1 : modularFunctionFieldFullC K N →ₐ[K] Ω) =
            ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp (Φ H).1 := by
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData N

  have hNk : (N : k) ≠ 0 := fun h => hN <| (algebraMap K k).injective (by
    rw [map_natCast, map_zero]; exact h)

  have hj₀ : Transcendental K (algebraMap k Ω E.j) :=
    (transcendental_algebraMap_iff (algebraMap k Ω).injective).2 hE

  obtain ⟨Θ, hΘ⟩ :=
    WeierstrassCurve.exists_equiv_addSubgroup_isAddCyclic_isRoot_modularPolynomial_of_transcendental_j
      K N data k Ω hNk E hE hfull

  obtain ⟨e, he⟩ :=
    ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_isRoot_of_transcendental
      K N hN data Ω (algebraMap k Ω E.j) hj₀
  refine ⟨Θ.trans e.symm, fun σ H H' hH => ?_⟩

  set ψ := e.symm (Θ H) with hψ
  have hψσ : ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ.1 ⟨jqModC K, jqModC_mem_full K N⟩ =
      algebraMap k Ω E.j := by
    rw [AlgHom.comp_apply, ψ.2, AlgHom.restrictScalars_apply, AlgHom.commutes]

  have key : e ⟨((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ.1, hψσ⟩ = Θ H' := by
    apply Subtype.ext
    rw [he, hΘ σ H H' hH]
    show σ (ψ.1 ⟨qExpand K N (jqModC K), jqModCd_mem_full K N dvd_rfl⟩) = σ (Θ H).1
    rw [← he ψ, hψ, Equiv.apply_symm_apply]
  show (e.symm (Θ H')).1 = ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ.1
  rw [← key, Equiv.symm_apply_apply]

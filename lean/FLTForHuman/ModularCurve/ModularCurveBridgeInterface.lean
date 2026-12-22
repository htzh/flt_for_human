/-
# `ModularCurveBridgeData`: the sealed analytic–period bridge for the Hecke rebuild

This is the lightweight interface through which the to-be-rebuilt Hecke layer consumes the
period comparison without importing the heavy `PeriodLatticeComparison` cone.  It has
**zero Hecke-named modules** in its transitive import cone.

The only imports are the Hecke-free modular curve geometry (`XH.Curve`, the base `Γ_H`
vocabulary, `PeriodOf`) and the cell/Riemann-surface layers (`PlaceLineBundles`,
`CellHermitianPairing`).  The facts are supplied in
`ModularCurveBridgeInstance.lean`, which instantiates the structure from
`PeriodLatticeComparison` and builds the Hermitian pairing via
`BridgeHermitian.exists_diagonalHermitian` (the primitive eigenbasis diagonal form).

The sealed fields are:

* `diffEquiv` — `Φ : S₂(Γ_H) ≃ H⁰(X_H, Ω¹)` (`periodNormalizedEquiv`);
* `hermitianPair` — the positive-definite Hermitian pairing on `FirstKind (XH M H)`;
* `hermitianPair_diamond_unitary`, `hermitianPair_heckeT_adjoint` — adjoint compatibility
  of the diamond operators and the `T_ℓ` operators;
* `diamondOp_one`, `diamondOp_mul`, `diamondOp_comm`, `heckeT_comm_diamond`,
  `heckeT_comm_heckeT` — the good Hecke algebra's multiplication and commutation laws;
* `ajEquiv` — the Abel–Jacobi additive equivalence
  `Pic⁰(X_H) ≃ Dual(S₂(Γ_H)) / Λ_H`;
* `latticeEq` — `Φ^*(periodLattice X_H) = Λ_H`;
* `riemannRoch` — the line-bundle Riemann–Roch fact.

The tracking note is `lean/topics/hecke/TOPIC-period-comparison-decoupling.md`.
-/
import FLTForHuman.ModularCurve.XH.Curve
import FLTForHuman.ModularCurve.QExpCalculus
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.RiemannSurface.PlaceLineBundles
import FLTForHuman.RiemannSurface.CellHermitianPairing
import FLTForHuman.ModularCurve.Defs.QAdicPlace
import FLTForHuman.ModularCurve.Analytic.CuspBookkeeping
import FLTForHuman.ModularCurve.Degree.LaurentGlue

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open RiemannSurface.LineBundle
open Complex
open scoped Manifold ContDiff Topology ComplexConjugate MatrixGroups ModularForm

namespace ModularCurve

private theorem jq_mem_xHFunctionField (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    jq ∈ xHFunctionField M H := by
  have hmem : jqModC ℚ ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) :=
    jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)
  have hmem' : jq ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) := by
    rwa [jqModC_rat] at hmem
  have h := intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) hmem'
  simpa [xHFunctionField, xHFunctionFieldC] using h

/-- `j(q)` base-changed to `X_H(M)` over `ℂ`. -/
noncomputable def cuspJqXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : XH M H :=
  ⟨coeffEmb ℂ jq, coeffEmb_mem_laurentBaseChange ℂ (jq_mem_xHFunctionField M H)⟩

private theorem cuspJq_qSeries_order (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (qSeriesBar ℂ (laurentBaseChange ℂ (xHFunctionField M H))
      (cuspJqXH M H)).order = -1 := by
  change (coeffEmb ℂ jq).order = -1
  rw [order_coeffEmb ℂ jq, order_jq]

/-- **The cusp at infinity** on `X_H(M)`: the `q`-adic place of the `q`-expansion
function field. -/
noncomputable def cuspInftyXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Place ℂ (XH M H) :=
  qInftyPlaceBar ℂ (laurentBaseChange ℂ (xHFunctionField M H))
    ⟨cuspJqXH M H, cuspJq_qSeries_order M H⟩

@[simp] theorem cuspInftyXH_toValuationSubring (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (cuspInftyXH M H).toValuationSubring =
      qIntegersBar ℂ (laurentBaseChange ℂ (xHFunctionField M H)) := rfl

/-- The pure field-theoretic data for the level-`ℓ` Atkin--Lehner/`β`-embedding
witness.  The two degeneracy maps `α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)` are kept as
parameters, so the Interface never names the Hecke-named `heckeAlphaHBar` /
`heckeBetaHBar`.

The `ℓ + 1` embeddings `emb` compute the trace along `β` as a sum of pullbacks; the
`ℓ` twisted branches and the single Atkin--Lehner branch are recorded in `emb_some` /
`emb_none`, and `trace_qExp` / `key_identity` record the exact `rootSum` /
`diffQExp` identities consumed by `Hecke/QExpCorrespondence.lean`. -/
structure HeckeLevelWitness (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ)
    [NeZero ℓ] (α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)) where
  /-- A primitive `ℓ`-th root of unity. -/
  ζ : ℂˣ
  hζ : IsPrimitiveRoot (ζ : ℂ) ℓ
  /-- The Atkin--Lehner automorphism of the top field exchanging `β` with `α`. -/
  W : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ)
  /-- The induced automorphism of the bottom field (the inverse of the diamond
  automorphism attached to the unit `ℓ`). -/
  diamond : XH M H ≃ₐ[ℂ] XH M H
  alpha_coe : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
  beta_coe : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)
  W_beta : ∀ x : XH M H, W (β x) = α x
  W_alpha : ∀ x : XH M H, W (α x) = β (diamond x)
  beta_integral : β.toRingHom.IsIntegral
  beta_finite : FiniteAlong ℂ β
  beta_separable : SeparableAlong ℂ β
  /-- The `ℓ + 1` embeddings of the top field over `β`. -/
  emb : Option (Fin ℓ) → (XHTop M H (M * ℓ) →ₐ[ℂ] LaurentSeries ℂ)
  emb_none : ∀ v : XHTop M H (M * ℓ),
    emb none v = qExpand ℂ ℓ (W v : LaurentSeries ℂ)
  emb_some : ∀ (j : Fin ℓ) (v : XHTop M H (M * ℓ)),
    emb (some j) v = twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ)
  emb_beta : ∀ (o : Option (Fin ℓ)) (x : XH M H),
    emb o (β x) = qExpand ℂ ℓ (x : LaurentSeries ℂ)
  /-- The field-trace `q`-expansion identity. -/
  trace_qExp : ∀ v : XHTop M H (M * ℓ),
    (letI := algebraAlong β;
     letI : Module.Finite (XH M H) (XHTop M H (M * ℓ)) := beta_finite;
     qExpand ℂ ℓ
       ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v : XH M H) : LaurentSeries ℂ)) =
      rootSum ζ ℓ (v : LaurentSeries ℂ) +
        qExpand ℂ ℓ (W v : LaurentSeries ℂ)
  /-- The differential-level `q`-expansion identity for the correspondence:
  the unramified branches sum to `rootSum` and the ramified branch contributes the
  diamond--twisted term. -/
  key_identity : ∀ eta : Ω[XH M H⁄ℂ],
    HahnSeries.C (ℓ : ℂ) *
        qExpand ℂ ℓ
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α eta)) =
      rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) +
        HahnSeries.C (ℓ : ℂ) *
          (HahnSeries.C (ℓ : ℂ) *
            qExpand ℂ ℓ (qExpand ℂ ℓ
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.pullbackAlong diamond.toAlgHom eta))))

/-- The pure field-theoretic data at a prime `q ∣ M`.  Here `β` has degree `q` and
all `q` embeddings of the top field over `β` are the twisted branches
`twist (ζ ^ j)` (there is no Atkin--Lehner/`none` branch), so the trace identity has
no extra diamond term. -/
structure HeckeLevelWitnessDvd (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (q : ℕ)
    [NeZero q] (α β : XH M H →ₐ[ℂ] XHTop M H (M * q)) where
  /-- A primitive `q`-th root of unity. -/
  ζ : ℂˣ
  hζ : IsPrimitiveRoot (ζ : ℂ) q
  alpha_coe : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
  beta_coe : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ)
  beta_integral : β.toRingHom.IsIntegral
  beta_finite : FiniteAlong ℂ β
  beta_separable : SeparableAlong ℂ β
  /-- The `q` embeddings of the top field over `β`. -/
  emb : Fin q → (XHTop M H (M * q) →ₐ[ℂ] LaurentSeries ℂ)
  emb_twist : ∀ (j : Fin q) (v : XHTop M H (M * q)),
    emb j v = twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ)
  emb_beta : ∀ (j : Fin q) (x : XH M H),
    emb j (β x) = qExpand ℂ q (x : LaurentSeries ℂ)
  /-- The field-trace `q`-expansion identity, with no Atkin--Lehner branch. -/
  trace_qExp : ∀ v : XHTop M H (M * q),
    (letI := algebraAlong β;
     letI : Module.Finite (XH M H) (XHTop M H (M * q)) := beta_finite;
     qExpand ℂ q
       ((Algebra.trace (XH M H) (XHTop M H (M * q)) v : XH M H) : LaurentSeries ℂ)) =
      rootSum ζ q (v : LaurentSeries ℂ)
  /-- The differential-level `q`-expansion identity for the `q ∣ M` correspondence. -/
  key_identity : ∀ eta : Ω[XH M H⁄ℂ],
    HahnSeries.C (q : ℂ) *
        qExpand ℂ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.correspondence β α eta)) =
      rootSum ζ q (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta)

/-- The sealed analytic and period-lattice facts the rebuilt Hecke layer may use. -/
structure ModularCurveBridgeData (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) where
  /-- The period-normalized differential dictionary `S₂(Γ_H) ≃ H⁰(X_H, Ω¹)`. -/
  diffEquiv : SH M H ≃ₗ[ℂ] FirstKind (XH M H)
  /-- `diffEquiv` reads through the `q`-expansion differential at infinity, with the
  period normalization `(2πi)⁻¹`. -/
  diffQExp_diffEquiv :
    ∀ f : SH M H,
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (diffEquiv f : Ω[XH M H⁄ℂ]) =
        (2 * ↑Real.pi * Complex.I)⁻¹ •
          HahnSeries.ofPowerSeries ℤ ℂ
            (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ))
  /-- The cusp-order/`diffQExp` bridge: a nonzero differential whose `q`-expansion
  vanishes at the cusp has order exceeding `2g - 2` at the cusp place. -/
  ordDifferential_cuspInfty_of_diffQExp_eq_zero :
    ∀ {ξ : Ω[XH M H⁄ℂ]}, ξ ≠ 0 →
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ = 0 →
        2 * (AlgebraicCurve.genus ℂ (XH M H) : ℤ) - 2 <
          (cuspInftyXH M H).ordDifferential ξ
  /-- The diamond operator on cusp forms, abstracted so the Interface does not name
  the Hecke-named `CuspForm.diamondLinH`. -/
  diamondOp : (ZMod M)ˣ → (SH M H →ₗ[ℂ] SH M H)
  /-- The q-expansion law of `diamondOp`: it is slash by the `Γ₀(M)` lift of `d`. -/
  diamondOp_qExpansion :
    ∀ (d : (ZMod M)ˣ) (f : SH M H),
      UpperHalfPlane.qExpansion 1 (⇑(diamondOp d f) : UpperHalfPlane → ℂ) =
        UpperHalfPlane.qExpansion 1
          ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
            ((Matrix.SpecialLinearGroup.mapGL ℝ
              (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)))
  /-- The diamond automorphism attached to `d`. -/
  diamondAut : (ZMod M)ˣ → (XH M H ≃ₐ[ℂ] XH M H)
  /-- The diamond automorphism fixes the `q`-expansion generator `j(q)`. -/
  diamondAut_fixes_cuspJq :
    ∀ d : (ZMod M)ˣ, diamondAut d (cuspJqXH M H) = cuspJqXH M H
  /-- The diamond dictionary: `diffEquiv` intertwines the diamond operator and the
  pull-back along the diamond automorphism. -/
  diffEquiv_diamond :
    ∀ (d : (ZMod M)ˣ) (f : SH M H),
      (diffEquiv (diamondOp d f) : Ω[XH M H⁄ℂ]) =
        Differential.pullbackAlong (diamondAut d).toAlgHom
          (diffEquiv f : Ω[XH M H⁄ℂ])
  /-- The level-`ℓ` Atkin--Lehner witness, stated for arbitrary degeneracy maps with
  the standard `q`-expansion behaviour (so the Interface does not name the
  Hecke-named maps). -/
  heckeLevelWitness :
    ∀ (ℓ : ℕ) [NeZero ℓ] (_hℓ : ℓ.Prime) (_hℓM : ¬ ℓ ∣ M)
      (α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)),
      (∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)) →
      (∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)) →
      HeckeLevelWitness M H ℓ α β
  /-- The automorphism in the level witness agrees with the chosen diamond
  automorphism at the unit `ℓ`. -/
  heckeLevelWitness_diamond :
    ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
      (α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ))
      (hα : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
      (hβ : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)),
      (heckeLevelWitness ℓ hℓ hℓM α β hα hβ).diamond =
        diamondAut (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)
  /-- The level-`q` witness at a prime `q ∣ M`, again stated for arbitrary degeneracy
  maps with the standard `q`-expansion behaviour. -/
  heckeLevelWitnessDvd :
    ∀ (q : ℕ) [NeZero q] (_hq : q.Prime) (_hqM : q ∣ M)
      (α β : XH M H →ₐ[ℂ] XHTop M H (M * q)),
      (∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)) →
      (∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ)) →
      HeckeLevelWitnessDvd M H q α β
  /-- The Hermitian cell pairing on first-kind differentials. -/
  hermitianPair : FirstKind (XH M H) → FirstKind (XH M H) → ℂ
  /-- Additivity in the first argument. -/
  hermitianPair_add_left :
    ∀ (θ₁ θ₁' θ₂ : FirstKind (XH M H)),
      hermitianPair (θ₁ + θ₁') θ₂ = hermitianPair θ₁ θ₂ + hermitianPair θ₁' θ₂
  /-- `ℂ`-linearity in the first argument. -/
  hermitianPair_smul_left :
    ∀ (c : ℂ) (θ₁ θ₂ : FirstKind (XH M H)),
      hermitianPair (c • θ₁) θ₂ = c * hermitianPair θ₁ θ₂
  /-- Conjugate symmetry. -/
  hermitianPair_conj_symm :
    ∀ (θ₁ θ₂ : FirstKind (XH M H)),
      hermitianPair θ₂ θ₁ = conj (hermitianPair θ₁ θ₂)
  /-- Nonnegativity of the self-pairing. -/
  hermitianPair_self_nonneg :
    ∀ θ : FirstKind (XH M H),
      0 ≤ (hermitianPair θ θ).re ∧ (hermitianPair θ θ).im = 0
  /-- Strict positivity (definiteness) of the self-pairing. -/
  hermitianPair_eq_zero_of_self_eq_zero :
    ∀ θ : FirstKind (XH M H), hermitianPair θ θ = 0 → θ = 0
  /-- Unitarity of the diamond operators for the Hermitian pairing. -/
  hermitianPair_diamond_unitary :
    ∀ (d : (ZMod M)ˣ) (f₁ f₂ : SH M H),
      hermitianPair (diffEquiv (diamondOp d f₁)) (diffEquiv (diamondOp d f₂)) =
        hermitianPair (diffEquiv f₁) (diffEquiv f₂)
  /-- Adjoint compatibility of the `T_ℓ` correspondence (`ℓ ∤ M`): any linear operator
  satisfying the diamond-twisted `q`-expansion law of `T_ℓ` obeys the Hecke adjoint law
  against the Hermitian pairing.  The diamond factor is `⟨d_ℓ⟩⁻¹`, the inverse of the
  `q ↦ q^ℓ` branch; this is the orientation forced by the Hecke eigenvalue conjugation
  `conj a_ℓ = ε(ℓ)⁻¹ a_ℓ` on primitive forms. -/
  hermitianPair_heckeT_adjoint :
    ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
      (T : SH M H →ₗ[ℂ] SH M H),
      (∀ (f : SH M H) (n : ℕ),
        (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
            (ℓ : ℂ) *
              (if ℓ ∣ n then
                (UpperHalfPlane.qExpansion 1
                  (⇑(diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                    UpperHalfPlane → ℂ)).coeff (n / ℓ)
              else 0)) →
      ∀ (f₁ f₂ : SH M H),
        hermitianPair (diffEquiv (T f₁)) (diffEquiv f₂) =
          hermitianPair (diffEquiv f₁)
            (diffEquiv (T (diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)⁻¹ f₂)))
  /-- The diamond operator at `1` is the identity. -/
  diamondOp_one :
    diamondOp 1 = (LinearMap.id : SH M H →ₗ[ℂ] SH M H)
  /-- The diamond operators multiply: `diamondOp (d * d') = diamondOp d ∘ diamondOp d'`. -/
  diamondOp_mul :
    ∀ (d d' : (ZMod M)ˣ),
      diamondOp (d * d') = (diamondOp d).comp (diamondOp d')
  /-- The diamond operators commute pairwise. -/
  diamondOp_comm :
    ∀ (d d' : (ZMod M)ˣ),
      (diamondOp d).comp (diamondOp d') = (diamondOp d').comp (diamondOp d)
  /-- A `T_ℓ` operator (characterised by its diamond-twisted `q`-expansion law)
  commutes with every diamond operator. -/
  heckeT_comm_diamond :
    ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
      (T : SH M H →ₗ[ℂ] SH M H),
      (∀ (f : SH M H) (n : ℕ),
        (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
            (ℓ : ℂ) *
              (if ℓ ∣ n then
                (UpperHalfPlane.qExpansion 1
                  (⇑(diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                    UpperHalfPlane → ℂ)).coeff (n / ℓ)
              else 0)) →
      ∀ (d : (ZMod M)ˣ),
        T.comp (diamondOp d) = (diamondOp d).comp T
  /-- Two `T_ℓ` operators, characterised by their diamond-twisted `q`-expansion
  laws, commute with each other. -/
  heckeT_comm_heckeT :
    ∀ (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
      (hm : m.Prime) (hmM : ¬ m ∣ M)
      (T₁ T₂ : SH M H →ₗ[ℂ] SH M H),
      (∀ (f : SH M H) (n : ℕ),
        (UpperHalfPlane.qExpansion 1 (⇑(T₁ f) : UpperHalfPlane → ℂ)).coeff n =
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
            (ℓ : ℂ) *
              (if ℓ ∣ n then
                (UpperHalfPlane.qExpansion 1
                  (⇑(diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                    UpperHalfPlane → ℂ)).coeff (n / ℓ)
              else 0)) →
      (∀ (f : SH M H) (n : ℕ),
        (UpperHalfPlane.qExpansion 1 (⇑(T₂ f) : UpperHalfPlane → ℂ)).coeff n =
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * m) +
            (m : ℂ) *
              (if m ∣ n then
                (UpperHalfPlane.qExpansion 1
                  (⇑(diamondOp (CohCarrier.unitOfPrimeNotDvd hm hmM) f) :
                    UpperHalfPlane → ℂ)).coeff (n / m)
              else 0)) →
      T₁.comp T₂ = T₂.comp T₁
  /-- The modular Abel–Jacobi uniformization. -/
  ajEquiv : Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)
  /-- The curve period lattice and the modular period lattice agree under `Φ`. -/
  latticeEq :
    Submodule.map
      (diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) = ΛH M H
  /-- Line-bundle Riemann–Roch on `Place ℂ F`. -/
  riemannRoch :
    ∀ {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
      [HasCanonicalDivisor (K := ℂ) (F := F)]
      (D : Divisor ℂ F) {eta : Ω[F⁄ℂ]} (heta : eta ≠ 0),
      (Module.finrank ℂ (H0 (ofDivisor D)) : ℤ) -
        (Module.finrank ℂ (H0 (ofDivisor (canonicalDivisorOf heta - D))) : ℤ) =
      Divisor.degree D + 1 - (AlgebraicCurve.genus ℂ F : ℤ)

/-- Coefficient form of the level-`ℓ` witness identity: the correspondence acts on
`q`-coefficients by `n ↦ n * ℓ` plus `ℓ` times the diamond--twisted coefficient at
`n / ℓ` when `ℓ ∣ n`. -/
theorem HeckeLevelWitness.coeff_identity {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ℓ : ℕ} [NeZero ℓ] {α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)}
    (h : HeckeLevelWitness M H ℓ α β) (eta : Ω[XH M H⁄ℂ]) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α eta)).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong h.diamond.toAlgHom eta)).coeff (n / ℓ)
          else 0) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hζ0 : (h.ζ : ℂ) ≠ 0 := h.ζ.ne_zero
  let X := diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
    (Differential.pullbackAlong h.diamond.toAlgHom eta)
  have coeff_C_mul' (r : ℂ) (x : LaurentSeries ℂ) (m : ℤ) :
      (HahnSeries.C r * x).coeff m = r * x.coeff m := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hinner :
      (HahnSeries.C (ℓ : ℂ) * (HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ (qExpand ℂ ℓ X))).coeff ((ℓ : ℤ) * n) =
        (ℓ : ℂ) * ((ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then X.coeff (n / ℓ) else 0)) := by
    rw [coeff_C_mul', coeff_C_mul', qExpand_coeff_mul]
    by_cases hd : (ℓ : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hd
      rw [qExpand_coeff_mul, ite_eq_left ⟨k, rfl⟩]
      rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast (NeZero.ne ℓ))]
    · rw [qExpand_coeff_of_not_dvd (N := ℓ) (f := X) hd, ite_eq_right hd]
  have hkey := congrArg (fun s : LaurentSeries ℂ => s.coeff ((ℓ : ℤ) * n))
    (h.key_identity eta)
  have hζunit : h.ζ = Units.mk0 (h.ζ : ℂ) hζ0 := Units.ext rfl
  rw [hζunit] at hkey
  rw [coeff_C_mul', qExpand_coeff_mul, HahnSeries.coeff_add, hinner,
    rootSum_coeff h.hζ hζ0, ite_eq_left (dvd_mul_right (ℓ : ℤ) n)] at hkey
  have hsum :
      (ℓ : ℂ) * (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (Differential.correspondence β α eta)).coeff n =
        (ℓ : ℂ) * ((diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta).coeff
            ((ℓ : ℤ) * n) +
          (ℓ : ℂ) * (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong h.diamond.toAlgHom eta)).coeff (n / ℓ)
          else 0)) := by
    calc
      (ℓ : ℂ) * _ = (ℓ : ℂ) * (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta).coeff
            ((ℓ : ℤ) * n) +
          (ℓ : ℂ) * ((ℓ : ℂ) *
            (if (ℓ : ℤ) ∣ n then X.coeff (n / ℓ) else 0)) := hkey
      _ = (ℓ : ℂ) * ((diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta).coeff
            ((ℓ : ℤ) * n) +
          (ℓ : ℂ) * (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong h.diamond.toAlgHom eta)).coeff (n / ℓ)
          else 0)) := by ring
  have hcancel := mul_left_cancel₀ hℓ0 hsum
  rw [show (ℓ : ℤ) * n = n * ℓ by ring] at hcancel
  exact hcancel

/-- Coefficient form of the `q ∣ M` witness identity: the correspondence acts on
`q`-coefficients by `n ↦ n * q`, with no diamond term. -/
theorem HeckeLevelWitnessDvd.coeff_identity {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {q : ℕ} [NeZero q] {α β : XH M H →ₐ[ℂ] XHTop M H (M * q)}
    (h : HeckeLevelWitnessDvd M H q α β) (eta : Ω[XH M H⁄ℂ]) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α eta)).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta).coeff (n * q) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hζ0 : (h.ζ : ℂ) ≠ 0 := h.ζ.ne_zero
  have coeff_C_mul' (r : ℂ) (x : LaurentSeries ℂ) (m : ℤ) :
      (HahnSeries.C r * x).coeff m = r * x.coeff m := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hkey := congrArg (fun s : LaurentSeries ℂ => s.coeff ((q : ℤ) * n))
    (h.key_identity eta)
  have hζunit : h.ζ = Units.mk0 (h.ζ : ℂ) hζ0 := Units.ext rfl
  rw [hζunit] at hkey
  rw [coeff_C_mul', qExpand_coeff_mul, rootSum_coeff h.hζ hζ0,
    ite_eq_left (dvd_mul_right (q : ℤ) n)] at hkey
  have hcancel := mul_left_cancel₀ hq0 hkey
  rw [show (q : ℤ) * n = n * q by ring] at hcancel
  exact hcancel

namespace ModularCurveBridgeData

/-- The `q`-expansion identity of the diamond automorphism, in the form used by the
dictionary: on the one-dimensional differential `f • Dj`, pull-back along
`diamondAut d` acts on `f` and leaves the `j(q)` differential fixed. -/
theorem diffQExp_diamondAut {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (B : ModularCurveBridgeData M H) (d : (ZMod M)ˣ) (f : XH M H) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.pullbackAlong (B.diamondAut d).toAlgHom
          (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H))) =
      ((B.diamondAut d f : XH M H) : LaurentSeries ℂ) *
        qEuler ℂ (cuspJqXH M H : LaurentSeries ℂ) := by
  rw [Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
  change diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((B.diamondAut d) f • KaehlerDifferential.D ℂ (XH M H)
        ((B.diamondAut d) (cuspJqXH M H))) = _
  rw [B.diamondAut_fixes_cuspJq d, diffQExp_smul_D]

/-- **`diffQExp` injectivity via Layer 1.**  For a nonzero regular differential with
vanishing `q`-expansion, the cusp bridge puts its order above `2g - 2`, and
`PlaceLineBundles.eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two` forces it to
be zero. -/
theorem diffQExp_injective {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (B : ModularCurveBridgeData M H) :
    Function.Injective
      (fun θ : FirstKind (XH M H) =>
        diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (θ : Ω[XH M H⁄ℂ])) := by
  intro x y hxy
  have hxy' : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (x : Ω[XH M H⁄ℂ]) = diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (y : Ω[XH M H⁄ℂ]) := hxy
  have hzero : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ])) = 0 := by
    rw [map_sub, hxy', sub_self]
  have hreg : (x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ]) ∈
      regularDifferentials ℂ (XH M H) := sub_mem x.2 y.2
  by_cases h0 : (x : Ω[XH M H⁄ℂ]) - (y : Ω[XH M H⁄ℂ]) = 0
  · exact Subtype.ext (sub_eq_zero.mp h0)
  · have hgt := B.ordDifferential_cuspInfty_of_diffQExp_eq_zero h0 hzero
    have hz := eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two hreg (cuspInftyXH M H) hgt
    exact absurd hz h0

end ModularCurveBridgeData

end ModularCurve

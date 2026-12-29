/-
# Public level-`ℓ` Hecke witness on `X_H(M)`

The pure field-theoretic Atkin--Lehner/`β`-embedding witnesses
`HeckeLevelWitness` and `HeckeLevelWitnessDvd`, together with their coefficient
identities and the concrete standard instances
`heckeLevelWitness_standard` / `heckeLevelWitnessDvd_standard` on the standard
degeneracy maps `heckeAlphaHBar` / `heckeBetaHBar`.

All statements are unconditional; there is no `B` or `HasBridge` parameter.
The analytic/`ℍ`-side helpers are imported from
`FLTForHuman/Modular/Analysis/DiamondHelpers.lean`.
-/
module

public import FLTForHuman.Modular.Interface.CuspOrder
public import FLTForHuman.Modular.Analysis.DiamondHelpers
public import FLTForHuman.ModularCurve.XH.JHDescent
public import FLTForHuman.ModularCurve.XH.Inputs
public import FLTForHuman.ModularCurve.XH.PrincipalClosure
public import FLTForHuman.ModularCurve.XH.CuspExpansionSlash
public import FLTForHuman.ModularCurve.Analytic.JqInverseIntegral
public import FLTForHuman.ModularCurve.Defs.TateFormal
public import FLTForHuman.ModularCurve.X1.FunctionField
public import FLTForHuman.ModularCurve.X1.FunctionFieldDegree
public import FLTForHuman.ModularCurve.X1.IntegralityJqNModC
public import FLTForHuman.AlgebraicCurve.Differential.AutTrace
public import FLTForHuman.ModularCurve.HeckeDiamondCommute
public import FLTForHuman.ModularForms.Defs.GammaHHecke

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology MatrixGroups ModularForm

namespace ModularCurve

open scoped JHDescent

/-- Canonical high-priority `Algebra K ↥A` instance (see
`Modular/Analysis/DiamondHelpers.lean`); needed for the moved `laurentBaseChange`
proofs. -/
private local instance (priority := 10000) algebra_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Algebra K ↥A :=
  @SubalgebraClass.toAlgebra (IntermediateField K L) K L _ _ _ _ _ _ A

/-- The matching canonical `Semiring ↥A` instance for `algebra_canon`. -/
private local instance (priority := 10000) semiring_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Semiring ↥A :=
  @CommSemiring.toSemiring ↥A
    (@SubsemiringClass.toCommSemiring (IntermediateField K L) A L _ _ _)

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

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

theorem algHom_ext_of_agree_phi_bottom
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    {F G : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)}
    (h : ∀ y : xHFunctionFieldBar M H,
      F (JHDescent.phi (xHFunctionField M H) y) =
        G (JHDescent.phi (xHFunctionField M H) y)) : F = G := by
  apply AlgHom.ext
  intro x
  have htop := JHDescent.adjoin_range_algebraMap (F₀ := xHFunctionField M H)
  let : Algebra ↥(laurentBaseChange (AlgebraicClosure ℚ) (xHFunctionField M H))
      ↥(laurentBaseChange ℂ (xHFunctionField M H)) :=
    (JHDescent.phi (xHFunctionField M H)).toAlgebra
  have htop' : IntermediateField.adjoin ℂ
      (Set.range (JHDescent.phi (xHFunctionField M H))) = ⊤ := htop
  have hx : x ∈ IntermediateField.adjoin ℂ
      (Set.range (JHDescent.phi (xHFunctionField M H))) := by
    rw [htop']
    exact trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      exact h z
  | algebraMap c =>
      rw [AlgHom.commutes, AlgHom.commutes]
  | add y z hy hz ihy ihz =>
      rw [map_add, map_add, ihy, ihz]
  | inv y hy ihy =>
      rw [map_inv₀, map_inv₀, ihy]
  | mul y z hy hz ihy ihz =>
      rw [map_mul, map_mul, ihy, ihz]

noncomputable def topValuationHom (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] : XHTop M H (M * ℓ) →ₐ[ℂ] LaurentSeries ℂ where
  toFun v := (v : LaurentSeries ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

structure WitnessBridgeData (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] where
  α : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)
  β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)
  hαcoe : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
  hβcoe : ∀ x : XH M H,
    (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)
  d : (ZMod M)ˣ
  WC : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ)
  hWC_beta : ∀ x : XH M H, WC (β x) = α x
  hWC_alpha : ∀ x : XH M H, WC (α x) = β (diamondAutXH M H d x)
  hfinβ : FiniteAlong ℂ β
  hsepβ : SeparableAlong ℂ β
  ζ : ℂˣ
  hζ : IsPrimitiveRoot (ζ : ℂ) ℓ
  trace_qExp_proof : ∀ v : XHTop M H (M * ℓ),
    (letI := algebraAlong β;
     qExpand ℂ ℓ
       ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v : XH M H) :
         LaurentSeries ℂ)) =
      rootSum ζ ℓ (v : LaurentSeries ℂ) + qExpand ℂ ℓ (WC v : LaurentSeries ℂ)

private theorem bridge_diffQExp_pullback_beta {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong B.β eta) =
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have h := ModularCurve.diffQExp_pullbackAlong
        (laurentBaseChange ℂ (xHFunctionField M H)) (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) β (qExpand ℂ ℓ) (ℓ : ℂ)
        (fun x => by
          change (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)
          exact hβcoe x)
        (fun y => qEuler_qExpand ℓ y) eta
      exact h


private theorem bridge_diffQExp_pullback_W_beta {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong (B.WC.toAlgHom.comp B.β) eta) =
          diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have h := ModularCurve.diffQExp_pullbackAlong
        (laurentBaseChange ℂ (xHFunctionField M H)) (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (WC.toAlgHom.comp β)
        (RingHom.id _) (1 : ℂ)
        (fun x => by
          change (WC (β x) : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
          rw [hWC_beta x]
          exact hαcoe x)
        (fun y => by
          rw [RingHom.id_apply]
          simp) eta
      simpa using h


private theorem bridge_diffQExp_pullback_W_alpha {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong (B.WC.toAlgHom.comp B.α) eta) =
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H B.d).toAlgHom eta)) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have hcomp : (WC.toAlgHom.comp α) =
          β.comp (diamondAutXH M H d).toAlgHom := by
        apply AlgHom.ext
        intro x
        exact hWC_alpha x
      rw [hcomp]
      rw [← AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
        (ψ := (diamondAutXH M H d).toAlgHom) (σ := β) eta]
      exact bridge_diffQExp_pullback_beta B (Differential.pullbackAlong
        (diamondAutXH M H d).toAlgHom eta)


private theorem bridge_twist_fix {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ (j : ℕ) (z : LaurentSeries ℂ),
        twist (B.ζ ^ j) (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ z) =
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ z := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro j z
      rw [map_mul, twist_C]
      congr 1
      have hpow : (ζ ^ j : ℂˣ) ^ ℓ = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
        change ((ζ : ℂ) ^ j) ^ ℓ = 1
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact twist_qExpand_of_pow_eq_one (ζ ^ j) ℓ hpow z


private noncomputable def bridgeMC {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    Ω[XHTop M H (M * ℓ)⁄ℂ] → Prop :=
  let S := laurentBaseChange ℂ (xHFunctionField M H)
  let T := laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))
  fun xi => ∀ v : XHTop M H (M * ℓ),
    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
      (diffQExp S (Differential.traceAlong B.β (v • xi))) =
    rootSum B.ζ ℓ ((v : LaurentSeries ℂ) * diffQExp T xi) +
      HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
        (diffQExp T (Differential.pullbackAlong B.WC.toAlgHom (v • xi)))

private theorem bridge_MC_base {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        (bridgeMC B) (Differential.pullbackAlong B.β eta) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta v
      rw [Differential.traceAlong_smul_pullbackAlong β hsepβ v eta]
      rw [diffQExp_smul]
      rw [map_mul]
      rw [trace_qExp_proof v]
      rw [bridge_diffQExp_pullback_beta B]
      rw [show (v : LaurentSeries ℂ) * (HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta)) =
          (v : LaurentSeries ℂ) * (HahnSeries.C (ℓ : ℂ) *
            qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta)) from rfl]
      rw [rootSum_mul_of_fixed ζ ℓ (v : LaurentSeries ℂ)
        (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta))
        (fun j => bridge_twist_fix B j (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta))]
      rw [Differential.pullbackAlong_smul]
      rw [AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong]
      rw [diffQExp_smul]
      rw [bridge_diffQExp_pullback_W_beta B]
      rw [map_mul]
      rw [show (qExpand ℂ ℓ) (((WC.toAlgHom) v : XHTop M H (M * ℓ)) :
          LaurentSeries ℂ) = (qExpand ℂ ℓ) ((WC v : XHTop M H (M * ℓ)) :
            LaurentSeries ℂ) from rfl]
      ring


private theorem bridge_MC_smul {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ (xi : Ω[XHTop M H (M * ℓ)⁄ℂ]), (bridgeMC B) xi →
        ∀ u' : XHTop M H (M * ℓ), (bridgeMC B) (u' • xi) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro xi hxi u' v
      have e1 : v • (u' • xi) = (v * u') • xi := smul_smul v u' xi
      have e2 : (v : LaurentSeries ℂ) * diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (u' • xi) =
          ((v * u' : XHTop M H (M * ℓ)) : LaurentSeries ℂ) * diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) xi := by
        rw [diffQExp_smul, ← mul_assoc]
        rfl
      rw [e1, e2]
      exact hxi (v * u')


private theorem bridge_MC_add {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ (xi1 xi2 : Ω[XHTop M H (M * ℓ)⁄ℂ]), (bridgeMC B) xi1 → (bridgeMC B) xi2 →
        (bridgeMC B) (xi1 + xi2) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro xi1 xi2 h1 h2 v
      let L : Ω[XHTop M H (M * ℓ)⁄ℂ] → LaurentSeries ℂ := fun xi =>
        HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.traceAlong β (v • xi)))
      let R : Ω[XHTop M H (M * ℓ)⁄ℂ] → LaurentSeries ℂ := fun xi =>
        rootSum ζ ℓ ((v : LaurentSeries ℂ) *
          diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) xi) +
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))
              (Differential.pullbackAlong WC.toAlgHom (v • xi)))
      change L (xi1 + xi2) = R (xi1 + xi2)
      have hL : L (xi1 + xi2) = L xi1 + L xi2 := by
        simp only [L, smul_add, map_add, mul_add]
      have hR : R (xi1 + xi2) = R xi1 + R xi2 := by
        simp only [R, smul_add, map_add, mul_add, rootSum_add]
        abel
      have h1v : L xi1 = R xi1 := h1 v
      have h2v : L xi2 = R xi2 := h2 v
      rw [hL, hR, h1v, h2v]


private theorem bridge_MC_zero {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    (bridgeMC B) 0 := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro v
      simp only [smul_zero, map_zero, mul_zero, rootSum_zero, add_zero]


private theorem bridge_MC_all {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ xi : Ω[XHTop M H (M * ℓ)⁄ℂ], (bridgeMC B) xi := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro xi
      let : Algebra (XH M H) (XHTop M H (M * ℓ)) := algebraAlong β
      have : Module.Finite (XH M H) (XHTop M H (M * ℓ)) := hfinβ
      have : Algebra.IsSeparable (XH M H) (XHTop M H (M * ℓ)) := hsepβ
      have : Algebra.FormallyEtale (XH M H) (XHTop M H (M * ℓ)) :=
        Algebra.FormallyEtale.of_isSeparable _ _
      obtain ⟨t, rfl⟩ :=
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
          ℂ (XH M H) (XHTop M H (M * ℓ))).surjective xi
      induction t using TensorProduct.inductionOn with
      | tmul u' eta =>
          rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
            KaehlerDifferential.mapBaseChange_tmul]
          exact bridge_MC_smul B _ (bridge_MC_base B eta) u'
      | add x y hx hy =>
          rw [map_add]
          exact bridge_MC_add B _ _ hx hy


theorem bridgeKeyInduction {ℓ : ℕ} [NeZero ℓ] (B : WitnessBridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence B.β B.α eta)) =
        rootSum B.ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) +
          HahnSeries.C (ℓ : ℂ) *
            (HahnSeries.C (ℓ : ℂ) *
              qExpand ℂ ℓ (qExpand ℂ ℓ
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (Differential.pullbackAlong (diamondAutXH M H B.d).toAlgHom eta)))) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have key : ∀ eta : Ω[XH M H⁄ℂ],
        eta ∈ Submodule.span (XH M H)
          (Set.range (KaehlerDifferential.D ℂ (XH M H))) →
        ∀ f : XH M H,
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence B.β B.α (f • eta))) =
          rootSum B.ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • eta)) +
            HahnSeries.C (ℓ : ℂ) * (HahnSeries.C (ℓ : ℂ) *
              qExpand ℂ ℓ (qExpand ℂ ℓ
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                  (diamondAutXH M H B.d).toAlgHom (f • eta))))) := by
        intro eta heta
        induction heta using Submodule.span_induction with
        | mem eta h =>
            obtain ⟨g, rfl⟩ := h
            intro f
            have hM := bridge_MC_all B (KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)) (α f)
            have hW2 : diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))
                (Differential.pullbackAlong WC.toAlgHom
                  ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) =
                HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                    (diamondAutXH M H d).toAlgHom
                    (f • KaehlerDifferential.D ℂ (XH M H) g))) := by
              have e1 : (α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g) =
                  Differential.pullbackAlong α
                    (f • KaehlerDifferential.D ℂ (XH M H) g) := by
                rw [Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
              rw [e1, AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong]
              exact bridge_diffQExp_pullback_W_alpha B
                (f • KaehlerDifferential.D ℂ (XH M H) g)
            have hleft : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α
                (f • KaehlerDifferential.D ℂ (XH M H) g)) =
                diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.traceAlong β
                  ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) := by
              rw [Differential.correspondence_apply, Differential.pullbackAlong_smul,
                Differential.pullbackAlong_D]
            have hroot : rootSum ζ ℓ
                (((α f : XHTop M H (M * ℓ)) : LaurentSeries ℂ) *
                  diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) =
                rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • KaehlerDifferential.D ℂ (XH M H) g)) := by
              rw [diffQExp_D, diffQExp_smul_D]
              congr 1
              rw [hαcoe f, hαcoe g]
            calc
              HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α
                    (f • KaehlerDifferential.D ℂ (XH M H) g))) =
                  HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.traceAlong β
                      ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)))) := by
                    rw [hleft]
              _ = rootSum ζ ℓ
                    (((α f : XHTop M H (M * ℓ)) : LaurentSeries ℂ) *
                      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) +
                    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                      (diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong WC.toAlgHom
                        ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)))) := hM
              _ = rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                    (f • KaehlerDifferential.D ℂ (XH M H) g)) +
                    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                      (diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong WC.toAlgHom
                        ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)))) := by
                    rw [hroot]
              _ = rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                    (f • KaehlerDifferential.D ℂ (XH M H) g)) +
                    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                      (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                          (diamondAutXH M H d).toAlgHom
                          (f • KaehlerDifferential.D ℂ (XH M H) g)))) := by
                    rw [hW2]
              _ = rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                    (f • KaehlerDifferential.D ℂ (XH M H) g)) +
                    HahnSeries.C (ℓ : ℂ) *
                      (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ (qExpand ℂ ℓ
                        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                          (diamondAutXH M H d).toAlgHom
                          (f • KaehlerDifferential.D ℂ (XH M H) g))))) := by
                    rw [map_mul (qExpand ℂ ℓ), qExpand_C]
        | zero =>
            intro f
            simp [rootSum_zero]
        | add x y hx hy ihx ihy =>
            intro f
            have hfs : f • (x + y) = f • x + f • y := smul_add f x y
            have hc : Differential.correspondence β α (f • (x + y)) =
                Differential.correspondence β α (f • x) +
                  Differential.correspondence β α (f • y) := by
              rw [hfs, map_add]
            have hp : Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                  (f • (x + y)) =
                Differential.pullbackAlong (diamondAutXH M H d).toAlgHom (f • x) +
                  Differential.pullbackAlong (diamondAutXH M H d).toAlgHom (f • y) := by
              rw [hfs, map_add]
            have hL_add : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α (f • (x + y))) =
                diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α (f • x)) +
                  diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α (f • y)) := by
              rw [hc, map_add]
            have hR_add : rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • (x + y))) =
                rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • x)) +
                  rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • y)) := by
              rw [hfs, map_add, rootSum_add]
            have hP_add : qExpand ℂ ℓ (qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                    (f • (x + y))))) =
                qExpand ℂ ℓ (qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                    (f • x)))) +
                qExpand ℂ ℓ (qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                    (f • y)))) := by
              rw [hp, map_add (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))), map_add (qExpand ℂ ℓ),
                map_add (qExpand ℂ ℓ)]
            rw [hL_add, map_add (qExpand ℂ ℓ), mul_add, hR_add, hP_add,
              mul_add, mul_add, ihx f, ihy f]
            ring
        | smul a x hx ihx =>
            intro f
            rw [smul_smul]
            exact ihx (f * a)
      have h := key eta (by rw [KaehlerDifferential.span_range_derivation]; trivial) 1
      simpa using h


structure WitnessBridgeDataDvd (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (q : ℕ)
    [NeZero q] where
  α : XH M H →ₐ[ℂ] XHTop M H (M * q)
  β : XH M H →ₐ[ℂ] XHTop M H (M * q)
  hαcoe : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
  hβcoe : ∀ x : XH M H,
    (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ)
  hfinβ : FiniteAlong ℂ β
  hsepβ : SeparableAlong ℂ β
  ζ : ℂˣ
  hζ : IsPrimitiveRoot (ζ : ℂ) q
  trace_qExp_proof : ∀ v : XHTop M H (M * q),
    (letI := algebraAlong β;
     letI : Module.Finite (XH M H) (XHTop M H (M * q)) := hfinβ;
     qExpand ℂ q
       ((Algebra.trace (XH M H) (XHTop M H (M * q)) v : XH M H) :
         LaurentSeries ℂ)) =
      rootSum ζ q (v : LaurentSeries ℂ)

private theorem bridgeDvd_diffQExp_pullback_beta {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ eta : Ω[XH M H⁄ℂ],
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
          (Differential.pullbackAlong B.β eta) =
        HahnSeries.C (q : ℂ) * qExpand ℂ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
  intro eta
  have h := ModularCurve.diffQExp_pullbackAlong
    (laurentBaseChange ℂ (xHFunctionField M H))
    (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
    B.β (qExpand ℂ q) (q : ℂ)
    (fun x => by
      change (B.β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ)
      exact B.hβcoe x)
    (fun y => qEuler_qExpand q y) eta
  exact h

private theorem bridgeDvd_twist_fix {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ (j : ℕ) (z : LaurentSeries ℂ),
      twist (B.ζ ^ j) (HahnSeries.C (q : ℂ) * qExpand ℂ q z) =
        HahnSeries.C (q : ℂ) * qExpand ℂ q z := by
  intro j z
  rw [map_mul, twist_C]
  congr 1
  have hpow : (B.ζ ^ j : ℂˣ) ^ q = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
    change ((B.ζ : ℂ) ^ j) ^ q = 1
    rw [← pow_mul, mul_comm, pow_mul, B.hζ.pow_eq_one, one_pow]
  exact twist_qExpand_of_pow_eq_one (B.ζ ^ j) q hpow z

private noncomputable def bridgeDvdMC {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    Ω[XHTop M H (M * q)⁄ℂ] → Prop :=
  let S := laurentBaseChange ℂ (xHFunctionField M H)
  let T := laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q))
  fun xi => ∀ v : XHTop M H (M * q),
    HahnSeries.C (q : ℂ) * qExpand ℂ q
      (diffQExp S (Differential.traceAlong B.β (v • xi))) =
    rootSum B.ζ q ((v : LaurentSeries ℂ) * diffQExp T xi)

private theorem bridgeDvd_MC_base {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ eta : Ω[XH M H⁄ℂ],
      (bridgeDvdMC B) (Differential.pullbackAlong B.β eta) := by
  intro eta v
  rw [Differential.traceAlong_smul_pullbackAlong B.β B.hsepβ v eta]
  rw [diffQExp_smul]
  rw [map_mul]
  rw [B.trace_qExp_proof v]
  rw [bridgeDvd_diffQExp_pullback_beta B]
  rw [rootSum_mul_of_fixed B.ζ q (v : LaurentSeries ℂ)
    (HahnSeries.C (q : ℂ) * qExpand ℂ q
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta))
    (fun j => bridgeDvd_twist_fix B j _)]
  ring

private theorem bridgeDvd_MC_smul {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ (xi : Ω[XHTop M H (M * q)⁄ℂ]), (bridgeDvdMC B) xi →
      ∀ u' : XHTop M H (M * q), (bridgeDvdMC B) (u' • xi) := by
  intro xi hxi u' v
  have e1 : v • (u' • xi) = (v * u') • xi := smul_smul v u' xi
  have e2 : (v : LaurentSeries ℂ) *
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
        (u' • xi) =
      ((v * u' : XHTop M H (M * q)) : LaurentSeries ℂ) *
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q))) xi := by
    rw [diffQExp_smul, ← mul_assoc]
    rfl
  rw [e1, e2]
  exact hxi (v * u')

private theorem bridgeDvd_MC_add {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ (xi1 xi2 : Ω[XHTop M H (M * q)⁄ℂ]),
      (bridgeDvdMC B) xi1 → (bridgeDvdMC B) xi2 →
      (bridgeDvdMC B) (xi1 + xi2) := by
  intro xi1 xi2 h1 h2 v
  let L : Ω[XHTop M H (M * q)⁄ℂ] → LaurentSeries ℂ := fun xi =>
    HahnSeries.C (q : ℂ) * qExpand ℂ q
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.traceAlong B.β (v • xi)))
  let R : Ω[XHTop M H (M * q)⁄ℂ] → LaurentSeries ℂ := fun xi =>
    rootSum B.ζ q ((v : LaurentSeries ℂ) *
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q))) xi)
  change L (xi1 + xi2) = R (xi1 + xi2)
  have hL : L (xi1 + xi2) = L xi1 + L xi2 := by
    simp only [L, smul_add, map_add, mul_add]
  have hR : R (xi1 + xi2) = R xi1 + R xi2 := by
    simp only [R, map_add, mul_add, rootSum_add]
  have h1v : L xi1 = R xi1 := h1 v
  have h2v : L xi2 = R xi2 := h2 v
  rw [hL, hR, h1v, h2v]

private theorem bridgeDvd_MC_zero {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) : (bridgeDvdMC B) 0 := by
  intro v
  simp only [smul_zero, map_zero, mul_zero, rootSum_zero]

private theorem bridgeDvd_MC_all {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ xi : Ω[XHTop M H (M * q)⁄ℂ], (bridgeDvdMC B) xi := by
  intro xi
  let : Algebra (XH M H) (XHTop M H (M * q)) := algebraAlong B.β
  have : Module.Finite (XH M H) (XHTop M H (M * q)) := B.hfinβ
  have : Algebra.IsSeparable (XH M H) (XHTop M H (M * q)) := B.hsepβ
  have : Algebra.FormallyEtale (XH M H) (XHTop M H (M * q)) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨t, rfl⟩ :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      ℂ (XH M H) (XHTop M H (M * q))).surjective xi
  induction t using TensorProduct.inductionOn with
  | tmul u' eta =>
      rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul]
      exact bridgeDvd_MC_smul B _ (bridgeDvd_MC_base B eta) u'
  | add x y hx hy =>
      rw [map_add]
      exact bridgeDvd_MC_add B _ _ hx hy

theorem bridgeDvdKeyInduction {q : ℕ} [NeZero q]
    (B : WitnessBridgeDataDvd M H q) :
    ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (q : ℂ) *
          qExpand ℂ q
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence B.β B.α eta)) =
        rootSum B.ζ q (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
  let α := B.α
  let β := B.β
  let hαcoe := B.hαcoe
  let hfinβ := B.hfinβ
  let hsepβ := B.hsepβ
  let ζ := B.ζ
  intro eta
  have key : ∀ eta : Ω[XH M H⁄ℂ],
      eta ∈ Submodule.span (XH M H)
        (Set.range (KaehlerDifferential.D ℂ (XH M H))) →
      ∀ f : XH M H,
        HahnSeries.C (q : ℂ) * qExpand ℂ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.correspondence β α (f • eta))) =
        rootSum ζ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • eta)) := by
    intro eta heta
    induction heta using Submodule.span_induction with
    | mem eta h =>
        obtain ⟨g, rfl⟩ := h
        intro f
        have hM := bridgeDvd_MC_all B
          (KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g)) (α f)
        have hleft : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.correspondence β α
              (f • KaehlerDifferential.D ℂ (XH M H) g)) =
            diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.traceAlong β
                ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g))) := by
          rw [Differential.correspondence_apply, Differential.pullbackAlong_smul,
            Differential.pullbackAlong_D]
        have hroot : rootSum ζ q
            (((α f : XHTop M H (M * q)) : LaurentSeries ℂ) *
              diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
                (KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g))) =
            rootSum ζ q
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (f • KaehlerDifferential.D ℂ (XH M H) g)) := by
          rw [diffQExp_D, diffQExp_smul_D]
          congr 1
          rw [hαcoe f, hαcoe g]
        calc
          HahnSeries.C (q : ℂ) * qExpand ℂ q
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.correspondence β α
                  (f • KaehlerDifferential.D ℂ (XH M H) g))) =
              HahnSeries.C (q : ℂ) * qExpand ℂ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (Differential.traceAlong β
                    ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g)))) := by
                rw [hleft]
          _ = rootSum ζ q
                (((α f : XHTop M H (M * q)) : LaurentSeries ℂ) *
                  diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
                    (KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g))) := hM
          _ = rootSum ζ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (f • KaehlerDifferential.D ℂ (XH M H) g)) := by
                rw [hroot]
    | zero =>
        intro f
        simp [rootSum_zero]
    | add x y hx hy ihx ihy =>
        intro f
        have hfs : f • (x + y) = f • x + f • y := smul_add f x y
        have hc : Differential.correspondence β α (f • (x + y)) =
            Differential.correspondence β α (f • x) +
              Differential.correspondence β α (f • y) := by
          rw [hfs, map_add]
        have hL_add : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence β α (f • (x + y))) =
            diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.correspondence β α (f • x)) +
              diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.correspondence β α (f • y)) := by
          rw [hc, map_add]
        have hR_add : rootSum ζ q
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (f • (x + y))) =
            rootSum ζ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • x)) +
              rootSum ζ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • y)) := by
          rw [hfs, map_add, rootSum_add]
        rw [hL_add, map_add (qExpand ℂ q), mul_add, hR_add, ihx f, ihy f]
    | smul a x hx ihx =>
        intro f
        rw [smul_smul]
        exact ihx (f * a)
  have h := key eta (by rw [KaehlerDifferential.span_range_derivation]; trivial) 1
  simpa using h

noncomputable def heckeLevelWitness_standard
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    HeckeLevelWitness M H ℓ
      (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
      (ModularCurve.heckeBetaHBar ℂ M H ℓ) := by
  classical
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  let α : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeAlphaHBar ℂ M H ℓ
  let β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeBetaHBar ℂ M H ℓ
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  have h0 : HeckeBetaHDefined M H ℓ :=
    ModularCurve.HeckeInputsHAll.heckeBetaHDefined (M := M) (H := H) (ℓ := ℓ)
  have hExists := exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar M H hℓM
      (heckeDiamondInputsHAll M H)
  let w := Classical.choose hExists
  have hw := Classical.choose_spec hExists
  have hwα := hw.1
  have hwβ := hw.2
  let WQ : ↥(laurentBaseChange (AlgebraicClosure ℚ)
        (xHTopFunctionFieldC ℚ M H (M * ℓ))) ≃ₐ[AlgebraicClosure ℚ]
      ↥(laurentBaseChange (AlgebraicClosure ℚ)
        (xHTopFunctionFieldC ℚ M H (M * ℓ))) := w.symm
  have hWQβ : ∀ y : xHFunctionFieldBar M H,
      WQ (ModularCurve.heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ y) =
        ModularCurve.heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ y := by
    intro y
    exact w.symm_apply_eq.mpr (hwα y).symm
  have hWQα : ∀ y : xHFunctionFieldBar M H,
      WQ (ModularCurve.heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ y) =
        ModularCurve.heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ
          (diamondAutHBar M H d⁻¹ y) := by
    intro y
    refine w.symm_apply_eq.mpr ?_
    rw [hwβ]
    have hu : (ZMod.unitOfCoprime ℓ
        ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓM) : (ZMod M)ˣ) = d := by
      apply Units.ext
      simp [d, CohCarrier.unitOfPrimeNotDvd]
    rw [hu]
    have hσ : diamondAutHBar M H d (diamondAutHBar M H d⁻¹ y) = y := by
      rw [diamondAutHBar_inv]
      exact AlgEquiv.apply_symm_apply _ y
    rw [hσ]
  let WC : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ) :=
    Classical.choose (JHDescent.exists_extend
      (F₀ := xHTopFunctionFieldC ℚ M H (M * ℓ)) WQ)
  have hWCspec : ∀ y : ↥(laurentBaseChange (AlgebraicClosure ℚ)
        (xHTopFunctionFieldC ℚ M H (M * ℓ))),
      WC (JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ)) y) =
        JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ)) (WQ y) :=
    Classical.choose_spec (JHDescent.exists_extend
      (F₀ := xHTopFunctionFieldC ℚ M H (M * ℓ)) WQ)
  have hWC_beta_phi : ∀ y : xHFunctionFieldBar M H,
      WC (β (JHDescent.phi (xHFunctionField M H) y)) =
        α (JHDescent.phi (xHFunctionField M H) y) := by
    intro y
    have hβphi := JHDescent.phi_heckeBetaHBar (M := M) (H := H) (ℓ := ℓ) h0 y
    rw [show β (JHDescent.phi (xHFunctionField M H) y) =
      JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ))
        (ModularCurve.heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ y) from hβphi.symm]
    rw [hWCspec, hWQβ]
    exact JHDescent.phi_heckeAlphaHBar (M := M) (H := H) (ℓ := ℓ) y
  have hWC_beta : ∀ x : XH M H, WC (β x) = α x := by
    have hEq : WC.toAlgHom.comp β = α :=
      algHom_ext_of_agree_phi_bottom M H ℓ (fun y => hWC_beta_phi y)
    intro x
    exact DFunLike.congr_fun hEq x
  have hWC_alpha_phi : ∀ y : xHFunctionFieldBar M H,
      WC (α (JHDescent.phi (xHFunctionField M H) y)) =
        β (diamondAutXH M H d (JHDescent.phi (xHFunctionField M H) y)) := by
    intro y
    have hαphi := JHDescent.phi_heckeAlphaHBar (M := M) (H := H) (ℓ := ℓ) y
    rw [show α (JHDescent.phi (xHFunctionField M H) y) =
      JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ))
        (ModularCurve.heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ y) from hαphi.symm]
    rw [hWCspec, hWQα]
    have hβphi := JHDescent.phi_heckeBetaHBar (M := M) (H := H) (ℓ := ℓ) h0
      (diamondAutHBar M H d⁻¹ y)
    rw [hβphi]
    rw [diamondAutXH_spec M H d y]
  have hWC_alpha : ∀ x : XH M H,
      WC (α x) = β (diamondAutXH M H d x) := by
    have hEq : WC.toAlgHom.comp α =
        β.comp (diamondAutXH M H d).toAlgHom :=
      algHom_ext_of_agree_phi_bottom M H ℓ (fun y => hWC_alpha_phi y)
    intro x
    exact DFunLike.congr_fun hEq x
  have hfinβ : FiniteAlong ℂ β := by
    have hrank : AlgebraicCurve.finrankAlong ℂ β = ℓ + 1 := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H ℓ
      change AlgebraicCurve.finrankAlong ℂ
        (ModularCurve.heckeBetaHBar ℂ M H ℓ) = if ℓ ∣ M then ℓ else ℓ + 1 at h
      rw [ite_eq_right hℓM] at h
      exact h
    let : Algebra (XH M H) (XHTop M H (M * ℓ)) := algebraAlong β
    apply Module.finite_of_finrank_pos
    change 0 < AlgebraicCurve.finrankAlong ℂ β
    rw [hrank]
    exact Nat.succ_pos ℓ
  have hβint : β.toRingHom.IsIntegral :=
    ModularCurve.isIntegral_of_finiteAlong β hfinβ
  have hsepβ : SeparableAlong ℂ β :=
    AlgebraicCurve.separableAlong_of_charZero β hβint
  have : NeZero ((ℓ : ℕ) : ℂ) := NeZero.charZero
  let ζc := Classical.choose (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ ℓ)
  have hζc := Classical.choose_spec (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ ℓ)
  let ζ : ℂˣ := Units.mk0 ζc (hζc.ne_zero (NeZero.ne ℓ))
  have hζ : IsPrimitiveRoot (ζ : ℂ) ℓ := hζc
  let emb : Option (Fin ℓ) → (XHTop M H (M * ℓ) →ₐ[ℂ] LaurentSeries ℂ)
    | none => (qExpandAlg ℂ ℓ).comp
        ((topValuationHom M H ℓ).comp WC.toAlgHom)
    | some j => (twist (ζ ^ (j : ℕ))).comp (topValuationHom M H ℓ)
  have emb_beta_proof : ∀ (o : Option (Fin ℓ)) (x : XH M H),
      emb o (β x) = qExpand ℂ ℓ (x : LaurentSeries ℂ) := by
    intro o x
    cases o with
    | none =>
        change qExpand ℂ ℓ ((WC (β x) : XHTop M H (M * ℓ)) : LaurentSeries ℂ) =
          qExpand ℂ ℓ (x : LaurentSeries ℂ)
        rw [hWC_beta x]
        rw [ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x]
    | some j =>
        change twist (ζ ^ (j : ℕ)) (β x : LaurentSeries ℂ) =
          qExpand ℂ ℓ (x : LaurentSeries ℂ)
        rw [ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x]
        have hpow : (ζ ^ (j : ℕ) : ℂˣ) ^ ℓ = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
          change ((ζ : ℂ) ^ (j : ℕ)) ^ ℓ = 1
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        exact twist_qExpand_of_pow_eq_one (ζ ^ (j : ℕ)) ℓ hpow (x : LaurentSeries ℂ)
  have hβcoe : ∀ x : XH M H,
      (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x
  have hαcoe : ∀ x : XH M H,
      (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x
  have trace_qExp_proof : ∀ v : XHTop M H (M * ℓ),
      (letI := algebraAlong β;
       qExpand ℂ ℓ
         ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v : XH M H) :
           LaurentSeries ℂ)) =
      rootSum ζ ℓ (v : LaurentSeries ℂ) + qExpand ℂ ℓ (WC v : LaurentSeries ℂ) := by
    intro v
    let Om := AlgebraicClosure (LaurentSeries ℂ)
    have iota_inj : Function.Injective (algebraMap (LaurentSeries ℂ) Om) :=
      (algebraMap (LaurentSeries ℂ) Om).injective
    let : Algebra (XH M H) Om :=
      ((((algebraMap (LaurentSeries ℂ) Om).comp
          ((algebraMap (XHTop M H (M * ℓ)) (LaurentSeries ℂ)).comp β.toRingHom))).toAlgebra)
    let : Algebra (XH M H) (XHTop M H (M * ℓ)) := algebraAlong β
    have : Module.Finite (XH M H) (XHTop M H (M * ℓ)) := hfinβ
    have : Algebra.IsSeparable (XH M H) (XHTop M H (M * ℓ)) := hsepβ
    let tau (o : Option (Fin ℓ)) : XHTop M H (M * ℓ) →ₐ[XH M H] Om :=
    { toFun := fun w => (algebraMap (LaurentSeries ℂ) Om) (emb o w)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun x => by
        change (algebraMap (LaurentSeries ℂ) Om) (emb o (β x)) =
          (algebraMap (LaurentSeries ℂ) Om)
            ((β x : XHTop M H (M * ℓ)) : LaurentSeries ℂ)
        rw [emb_beta_proof o x, hβcoe x] }
    have hfinrank : Module.finrank (XH M H) (XHTop M H (M * ℓ)) = ℓ + 1 := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H ℓ
      change AlgebraicCurve.finrankAlong ℂ β = if ℓ ∣ M then ℓ else ℓ + 1 at h
      rw [ite_eq_right hℓM] at h
      exact h
    have hcard : Fintype.card (XHTop M H (M * ℓ) →ₐ[XH M H] Om) = ℓ + 1 := by
      rw [AlgHom.card (XH M H) (XHTop M H (M * ℓ)) Om, hfinrank]
    let x1 : XH M H := cuspJqXH M H
    have hx1coeff : (x1 : LaurentSeries ℂ).coeff (-1) = 1 := by
      change (coeffEmb ℂ jq).coeff (-1) = 1
      exact coeff_coeffEmb_jq_neg_one
    have hnotdvd : ¬ ((ℓ : ℤ) ∣ (-1 : ℤ)) := by
      intro h
      obtain ⟨k, hk⟩ := h
      have h1 : (ℓ : ℤ) ∣ 1 := by
        refine ⟨-k, ?_⟩
        linear_combination -hk
      have h2 : (ℓ : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact hℓ.one_lt.ne' (by exact_mod_cast h2)
    have hnone_coeff : ((emb none (α x1) : LaurentSeries ℂ).coeff (-1)) = 0 := by
      change ((qExpandAlg ℂ ℓ) ((topValuationHom M H ℓ) (WC (α x1)))).coeff (-1) = 0
      rw [qExpandAlg_apply]
      change (qExpand ℂ ℓ ((WC (α x1) : XHTop M H (M * ℓ)) : LaurentSeries ℂ)).coeff (-1) = 0
      rw [hWC_alpha x1]
      rw [hβcoe (diamondAutXH M H d x1)]
      exact qExpand_coeff_of_not_dvd (N := ℓ) (f :=
        qExpand ℂ ℓ ((diamondAutXH M H d x1 : XH M H) : LaurentSeries ℂ)) hnotdvd
    have hsome_coeff : ∀ j : Fin ℓ,
        ((emb (some j) (α x1) : LaurentSeries ℂ).coeff (-1)) =
          (((ζ ^ (j : ℕ))⁻¹ : ℂˣ) : ℂ) := by
      intro j
      change (twist (ζ ^ (j : ℕ)) (α x1 : LaurentSeries ℂ)).coeff (-1) = _
      rw [twist_coeff, zpow_neg_one, hαcoe x1, hx1coeff, mul_one]
    have hinj_tau : Function.Injective tau := by
      intro o1 o2 h
      have h' := congrArg (fun σ : XHTop M H (M * ℓ) →ₐ[XH M H] Om => σ (α x1)) h
      change (algebraMap (LaurentSeries ℂ) Om) (emb o1 (α x1)) =
        (algebraMap (LaurentSeries ℂ) Om) (emb o2 (α x1)) at h'
      have h'' : emb o1 (α x1) = emb o2 (α x1) := iota_inj h'
      rcases o1 with _ | j1 <;> rcases o2 with _ | j2
      · rfl
      · exfalso
        have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
        rw [hnone_coeff, hsome_coeff j2] at hc
        have hu : (((ζ ^ (j2 : ℕ))⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        exact hu hc.symm
      · exfalso
        have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
        rw [hnone_coeff, hsome_coeff j1] at hc
        have hu : (((ζ ^ (j1 : ℕ))⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        exact hu hc
      · have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
        rw [hsome_coeff j1, hsome_coeff j2] at hc
        have hcu : (ζ ^ (j1 : ℕ))⁻¹ = (ζ ^ (j2 : ℕ))⁻¹ := by
          apply Units.ext
          exact hc
        have hcu' : (ζ ^ (j1 : ℕ)) = ζ ^ (j2 : ℕ) := by
          rw [← inv_inj]
          exact hcu
        have hv : (ζ : ℂ) ^ (j1 : ℕ) = (ζ : ℂ) ^ (j2 : ℕ) := by
          have := congrArg (fun u : ℂˣ => (u : ℂ)) hcu'
          simpa [Units.val_pow_eq_pow_val] using this
        exact congrArg some (Fin.ext (hζ.pow_inj j1.2 j2.2 hv))
    have hbij : Function.Bijective tau :=
      (Fintype.bijective_iff_injective_and_card tau).mpr
        ⟨hinj_tau, by rw [Fintype.card_option, Fintype.card_fin, hcard]⟩
    have hnone_eval : tau none v =
        (algebraMap (LaurentSeries ℂ) Om) (qExpand ℂ ℓ (WC v : LaurentSeries ℂ)) := by
      simp [tau, emb, topValuationHom, qExpandAlg_apply]
    have hsome_eval : ∀ j : Fin ℓ, tau (some j) v =
        (algebraMap (LaurentSeries ℂ) Om)
          (twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ)) := by
      intro j
      simp [tau, emb, topValuationHom]
    have halgtrace : (algebraMap (XH M H) Om)
        (Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v) =
        (algebraMap (LaurentSeries ℂ) Om)
          (qExpand ℂ ℓ ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v :
            XH M H) : LaurentSeries ℂ)) := by
      change (algebraMap (LaurentSeries ℂ) Om)
          ((β (Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v) :
            XHTop M H (M * ℓ)) : LaurentSeries ℂ) = _
      rw [hβcoe (Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v)]
    apply iota_inj
    rw [← halgtrace]
    rw [trace_eq_sum_embeddings (K := XH M H) (L := XHTop M H (M * ℓ))
      (E := Om) (x := v)]
    rw [← (hbij.sum_comp (fun σ : XHTop M H (M * ℓ) →ₐ[XH M H] Om => σ v))]
    rw [Fintype.sum_option]
    simp only [hnone_eval, hsome_eval]
    rw [rootSum_apply, map_add, map_sum, Finset.sum_range]
    rw [add_comm]
  have key_identity_proof : ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence β α eta)) =
        rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) +
          HahnSeries.C (ℓ : ℂ) *
            (HahnSeries.C (ℓ : ℂ) *
              qExpand ℂ ℓ (qExpand ℂ ℓ
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom eta)))) := by
    let B : WitnessBridgeData M H ℓ :=
      { α := α
        β := β
        hαcoe := hαcoe
        hβcoe := hβcoe
        d := d
        WC := WC
        hWC_beta := hWC_beta
        hWC_alpha := hWC_alpha
        hfinβ := hfinβ
        hsepβ := hsepβ
        ζ := ζ
        hζ := hζ
        trace_qExp_proof := trace_qExp_proof }
    exact bridgeKeyInduction B
  refine
    { ζ := ζ
      hζ := hζ
      W := WC
      diamond := diamondAutXH M H d
      alpha_coe := fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x
      beta_coe := fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x
      W_beta := fun x => hWC_beta x
      W_alpha := fun x => hWC_alpha x
      beta_integral := hβint
      beta_finite := hfinβ
      beta_separable := hsepβ
      emb := emb
      emb_none := by
        intro v
        simp [emb, topValuationHom, qExpandAlg_apply]
      emb_some := by
        intro j v
        simp [emb, topValuationHom]
      emb_beta := emb_beta_proof
      trace_qExp := trace_qExp_proof
      key_identity := key_identity_proof }

noncomputable def heckeLevelWitnessDvd_standard
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (q : ℕ) [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    HeckeLevelWitnessDvd M H q
      (ModularCurve.heckeAlphaHBar ℂ M H q)
      (ModularCurve.heckeBetaHBar ℂ M H q) := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  let α : XH M H →ₐ[ℂ] XHTop M H (M * q) := ModularCurve.heckeAlphaHBar ℂ M H q
  let β : XH M H →ₐ[ℂ] XHTop M H (M * q) := ModularCurve.heckeBetaHBar ℂ M H q
  have h0 : HeckeBetaHDefined M H q :=
    ModularCurve.HeckeInputsHAll.heckeBetaHDefined (M := M) (H := H) (ℓ := q)
  have hfinβ : FiniteAlong ℂ β := by
    have hrank : AlgebraicCurve.finrankAlong ℂ β = q := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H q
      change AlgebraicCurve.finrankAlong ℂ β = if q ∣ M then q else q + 1 at h
      rw [ite_eq_left hqM] at h
      exact h
    let : Algebra (XH M H) (XHTop M H (M * q)) := algebraAlong β
    apply Module.finite_of_finrank_pos
    change 0 < AlgebraicCurve.finrankAlong ℂ β
    rw [hrank]
    exact hq.pos
  have hβint : β.toRingHom.IsIntegral :=
    ModularCurve.isIntegral_of_finiteAlong β hfinβ
  have hsepβ : SeparableAlong ℂ β :=
    AlgebraicCurve.separableAlong_of_charZero β hβint
  have : NeZero ((q : ℕ) : ℂ) := NeZero.charZero
  let ζc := Classical.choose (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ q)
  have hζc := Classical.choose_spec (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ q)
  let ζ : ℂˣ := Units.mk0 ζc (hζc.ne_zero (NeZero.ne q))
  have hζ : IsPrimitiveRoot (ζ : ℂ) q := hζc
  let emb : Fin q → (XHTop M H (M * q) →ₐ[ℂ] LaurentSeries ℂ) :=
    fun j => (twist (ζ ^ (j : ℕ))).comp (topValuationHom M H q)
  have emb_twist_proof : ∀ (j : Fin q) (v : XHTop M H (M * q)),
      emb j v = twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ) := by
    intro j v
    simp [emb, topValuationHom]
  have emb_beta_proof : ∀ (j : Fin q) (x : XH M H),
      emb j (β x) = qExpand ℂ q (x : LaurentSeries ℂ) := by
    intro j x
    change twist (ζ ^ (j : ℕ)) (β x : LaurentSeries ℂ) =
      qExpand ℂ q (x : LaurentSeries ℂ)
    rw [ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x]
    have hpow : (ζ ^ (j : ℕ) : ℂˣ) ^ q = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
      change ((ζ : ℂ) ^ (j : ℕ)) ^ q = 1
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact twist_qExpand_of_pow_eq_one (ζ ^ (j : ℕ)) q hpow (x : LaurentSeries ℂ)
  have hβcoe : ∀ x : XH M H,
      (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x
  have hαcoe : ∀ x : XH M H,
      (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H q x
  have trace_qExp_proof : ∀ v : XHTop M H (M * q),
      (letI := algebraAlong β;
       qExpand ℂ q
         ((Algebra.trace (XH M H) (XHTop M H (M * q)) v : XH M H) :
           LaurentSeries ℂ)) =
      rootSum ζ q (v : LaurentSeries ℂ) := by
    intro v
    let Om := AlgebraicClosure (LaurentSeries ℂ)
    have iota_inj : Function.Injective (algebraMap (LaurentSeries ℂ) Om) :=
      (algebraMap (LaurentSeries ℂ) Om).injective
    let : Algebra (XH M H) Om :=
      ((((algebraMap (LaurentSeries ℂ) Om).comp
          ((algebraMap (XHTop M H (M * q)) (LaurentSeries ℂ)).comp β.toRingHom))).toAlgebra)
    let : Algebra (XH M H) (XHTop M H (M * q)) := algebraAlong β
    have : Module.Finite (XH M H) (XHTop M H (M * q)) := hfinβ
    have : Algebra.IsSeparable (XH M H) (XHTop M H (M * q)) := hsepβ
    let tau (j : Fin q) : XHTop M H (M * q) →ₐ[XH M H] Om :=
    { toFun := fun w => (algebraMap (LaurentSeries ℂ) Om) (emb j w)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun x => by
        change (algebraMap (LaurentSeries ℂ) Om) (emb j (β x)) =
          (algebraMap (LaurentSeries ℂ) Om)
            ((β x : XHTop M H (M * q)) : LaurentSeries ℂ)
        rw [emb_beta_proof j x, hβcoe x] }
    have hfinrank : Module.finrank (XH M H) (XHTop M H (M * q)) = q := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H q
      change AlgebraicCurve.finrankAlong ℂ β = if q ∣ M then q else q + 1 at h
      rw [ite_eq_left hqM] at h
      exact h
    have hcard : Fintype.card (XHTop M H (M * q) →ₐ[XH M H] Om) = q := by
      rw [AlgHom.card (XH M H) (XHTop M H (M * q)) Om, hfinrank]
    let x1 : XH M H := cuspJqXH M H
    have hx1coeff : (x1 : LaurentSeries ℂ).coeff (-1) = 1 := by
      change (coeffEmb ℂ jq).coeff (-1) = 1
      exact coeff_coeffEmb_jq_neg_one
    have hsome_coeff : ∀ j : Fin q,
        ((emb j (α x1) : LaurentSeries ℂ).coeff (-1)) =
          (((ζ ^ (j : ℕ))⁻¹ : ℂˣ) : ℂ) := by
      intro j
      change (twist (ζ ^ (j : ℕ)) (α x1 : LaurentSeries ℂ)).coeff (-1) = _
      rw [twist_coeff, zpow_neg_one, hαcoe x1, hx1coeff, mul_one]
    have hinj_tau : Function.Injective tau := by
      intro j1 j2 h
      have h' := congrArg (fun σ : XHTop M H (M * q) →ₐ[XH M H] Om => σ (α x1)) h
      change (algebraMap (LaurentSeries ℂ) Om) (emb j1 (α x1)) =
        (algebraMap (LaurentSeries ℂ) Om) (emb j2 (α x1)) at h'
      have h'' : emb j1 (α x1) = emb j2 (α x1) := iota_inj h'
      have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
      rw [hsome_coeff j1, hsome_coeff j2] at hc
      have hcu : (ζ ^ (j1 : ℕ))⁻¹ = (ζ ^ (j2 : ℕ))⁻¹ := by
        apply Units.ext
        exact hc
      have hcu' : (ζ ^ (j1 : ℕ)) = ζ ^ (j2 : ℕ) := by
        rw [← inv_inj]
        exact hcu
      have hv : (ζ : ℂ) ^ (j1 : ℕ) = (ζ : ℂ) ^ (j2 : ℕ) := by
        have := congrArg (fun u : ℂˣ => (u : ℂ)) hcu'
        simpa [Units.val_pow_eq_pow_val] using this
      exact Fin.ext (hζ.pow_inj j1.2 j2.2 hv)
    have hbij : Function.Bijective tau :=
      (Fintype.bijective_iff_injective_and_card tau).mpr
        ⟨hinj_tau, by rw [Fintype.card_fin, hcard]⟩
    have hsome_eval : ∀ j : Fin q, tau j v =
        (algebraMap (LaurentSeries ℂ) Om)
          (twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ)) := by
      intro j
      simp [tau, emb, topValuationHom]
    have halgtrace : (algebraMap (XH M H) Om)
        (Algebra.trace (XH M H) (XHTop M H (M * q)) v) =
        (algebraMap (LaurentSeries ℂ) Om)
          (qExpand ℂ q ((Algebra.trace (XH M H) (XHTop M H (M * q)) v :
            XH M H) : LaurentSeries ℂ)) := by
      change (algebraMap (LaurentSeries ℂ) Om)
          ((β (Algebra.trace (XH M H) (XHTop M H (M * q)) v) :
            XHTop M H (M * q)) : LaurentSeries ℂ) = _
      rw [hβcoe (Algebra.trace (XH M H) (XHTop M H (M * q)) v)]
    apply iota_inj
    rw [← halgtrace]
    rw [trace_eq_sum_embeddings (K := XH M H) (L := XHTop M H (M * q))
      (E := Om) (x := v)]
    rw [← (hbij.sum_comp (fun σ : XHTop M H (M * q) →ₐ[XH M H] Om => σ v))]
    simp only [hsome_eval]
    rw [rootSum_apply, map_sum, ← Fin.sum_univ_eq_sum_range
      (fun i => (algebraMap (LaurentSeries ℂ) Om)
        (twist (ζ ^ i) (v : LaurentSeries ℂ)))]
  have key_identity_proof : ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (q : ℂ) *
          qExpand ℂ q
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence β α eta)) =
        rootSum ζ q (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
    let B : WitnessBridgeDataDvd M H q :=
      { α := α
        β := β
        hαcoe := hαcoe
        hβcoe := hβcoe
        hfinβ := hfinβ
        hsepβ := hsepβ
        ζ := ζ
        hζ := hζ
        trace_qExp_proof := trace_qExp_proof }
    exact bridgeDvdKeyInduction B
  refine
    { ζ := ζ
      hζ := hζ
      alpha_coe := fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H q x
      beta_coe := fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x
      beta_integral := hβint
      beta_finite := hfinβ
      beta_separable := hsepβ
      emb := emb
      emb_twist := emb_twist_proof
      emb_beta := emb_beta_proof
      trace_qExp := trace_qExp_proof
      key_identity := key_identity_proof }


/-- The diamond automorphism of the standard level-`ℓ` witness is the diamond
automorphism attached to the unit `ℓ mod M`. -/
theorem heckeLevelWitness_diamond (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    (heckeLevelWitness_standard M H ℓ hℓ hℓM).diamond =
      diamondAutXH M H (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) := rfl

end ModularCurve

end

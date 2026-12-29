/-
  Compatibility module for the `Γ₀(N)` index and the Dedekind-ψ count.

  The mathematics now lives in the pure algebraic layer:

  * `FLTForHuman/Modular/Algebra/SL2Lift.lean` — `exists_coprime_lift`,
    `exists_sl2_int_lift`, `sl2_surj`;
  * `FLTForHuman/Modular/Algebra/Gamma0Index.lean` —
    `card_projectiveLine_prime_pow`, `card_projectiveLine_mul`,
    `card_projectiveLine_zmod`, `Gamma0_index`, and the one-line corollary
    `card_primCosetReps_eq_dedekindPsi`;
  * `FLTForHuman/Modular/Algebra/PrimCosetReps.lean` — the constructive
    bijections with `SL₂(ℤ) ⧸ Γ₀(N)` and `ℙ¹(ℤ/N)`.

  This file re-exports the historical public names under `ModularCurve` (and
  also exposes the promoted lifting lemmas `exists_coprime_lift` / `sl2_surj`).
  See `topics/modular/TOPIC-modular-algebra.md` for the public-API register.
-/
module

public import FLTForHuman.Modular.Algebra.SL2Lift
public import FLTForHuman.Modular.Algebra.Gamma0Index
public import FLTForHuman.ModularCurve.Defs.ProjectiveLine -- shake: keep
public import FLTForHuman.ModularCurve.Defs.DedekindPsi

@[expose] public section

set_option autoImplicit false

namespace ModularCurve

export Modular.Algebra (
  exists_coprime_lift exists_sl2_int_lift sl2_surj
  card_projectiveLine_prime_pow card_projectiveLine_mul
)

/-- The projective line over `ℤ/N` has `ψ(N)` points, at the historical
`ModularCurve` name and with the historical `ModularCurve.dedekindPsi` RHS. -/
theorem card_projectiveLine_zmod (N : ℕ) (hN : N ≠ 0) :
    Nat.card (ProjectiveLine (ZMod N)) = dedekindPsi N :=
  Modular.Algebra.card_projectiveLine_zmod N hN

/-- `[SL₂(ℤ) : Γ₀(N)] = ψ(N)`, at the historical `ModularCurve` name and with the
historical `ModularCurve.dedekindPsi` RHS. -/
theorem Gamma0_index (N : ℕ) [NeZero N] :
    (CongruenceSubgroup.Gamma0 N).index = dedekindPsi N :=
  Modular.Algebra.Gamma0_index N

end ModularCurve

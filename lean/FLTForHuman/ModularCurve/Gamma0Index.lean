/-
  Compatibility module for the `Γ₀(N)` index and the Dedekind-ψ count.

  The mathematics now lives in the pure algebraic layer:

  * `FLTForHuman/Modular/Algebra/SL2Lift.lean` — `exists_coprime_lift`,
    `exists_sl2_int_lift`, `sl2_surj`;
  * `FLTForHuman/Modular/Algebra/ProjectiveLineCount.lean` —
    `card_projectiveLine_prime_pow`, `card_projectiveLine_mul`,
    `card_projectiveLine_zmod`;
  * `FLTForHuman/Modular/Algebra/Gamma0Index.lean` — `Gamma0_index`;
  * `FLTForHuman/Modular/Algebra/PrimCosetReps.lean` (imported through
    `ModularCurve/Defs/PrimCosetReps.lean`) — the independent
    `card_primCosetReps_eq_dedekindPsi`.

  This file re-exports the historical public names under `ModularCurve` (and
  also exposes the promoted lifting lemmas `exists_coprime_lift` / `sl2_surj`).
  See `topics/modular/TOPIC-modular-algebra.md` for the public-API register.
-/
import FLTForHuman.Modular.Algebra.SL2Lift
import FLTForHuman.Modular.Algebra.ProjectiveLineCount
import FLTForHuman.Modular.Algebra.Gamma0Index
import FLTForHuman.ModularCurve.Defs.ProjectiveLine
import FLTForHuman.ModularCurve.Defs.PrimCosetReps
import FLTForHuman.ModularCurve.Defs.DedekindPsi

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

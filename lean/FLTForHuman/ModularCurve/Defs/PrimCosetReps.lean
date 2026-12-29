/-
  Compatibility module for the primitive coset representatives.

  The pure finite index-set algebra now lives in
  `FLTForHuman/Modular/Algebra/PrimCosetReps.lean`: the Finset
  `primCosetReps`, `mem_primCosetReps`, the divisor-sum Dedekind-ψ count, and
  `primCosetRepsEquivProjectiveLine` are re-exported below under the historical
  `ModularCurve` names.

  The `q`-expansion side (`cosetConj`, `cosetConj_eq`, `cosetTwoVarPoly`) stays
  here because it depends on `PhiGen` and `LaurentSeries`; it is not part of the
  pure algebraic layer.  See
  `topics/modular/TOPIC-modular-algebra.md` for the public-API register.
-/
module

public import FLTForHuman.Modular.Algebra.Gamma0Index
public import FLTForHuman.Modular.Algebra.PrimCosetReps
public import FLTForHuman.ModularCurve.Defs.DedekindPsi
public import FLTForHuman.ModularCurve.Defs.PhiGen

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries HahnSeries IntermediateField Polynomial

namespace ModularCurve

export Modular.Algebra (
  primCosetReps mem_primCosetReps PrimCosetRep
  primCosetRepsEquivGamma0Quotient primCosetRepsEquivProjectiveLine
  instMulActionPrimCosetRep
  primCosetRepsEquivGamma0Quotient_smul primCosetRepsEquivProjectiveLine_smul
  card_primCosetReps_eq_card_projectiveLine
)

/-- `(primCosetReps N).card = ψ(N)`, at the historical `ModularCurve` name and
with the historical `ModularCurve.dedekindPsi` spelling of the right-hand side. -/
theorem card_primCosetReps_eq_dedekindPsi (N : ℕ) (hN : N ≠ 0) :
    (primCosetReps N).card = dedekindPsi N :=
  Modular.Algebra.card_primCosetReps_eq_dedekindPsi N hN

section Conjugates

variable {K : Type*} [Field K]

/-- The conjugate `J` under the coset `(a, b, d)`; zero when `a = 0`. -/
noncomputable def cosetConj (ζ : Kˣ) (J : LaurentSeries K) (t : ℕ × ℕ × ℕ) : LaurentSeries K :=
  if h : t.1 = 0 then 0 else
    haveI : NeZero t.1 := ⟨h⟩
    cosetSubst ζ t.1 t.2.1 J

theorem cosetConj_eq (ζ : Kˣ) (J : LaurentSeries K) (a b d : ℕ) [NeZero a] :
    cosetConj ζ J (a, b, d) = cosetSubst ζ a b J := by
  unfold cosetConj
  rw [dite_eq_right (NeZero.ne a)]

/-- The degree-`#primCosetReps N` polynomial whose roots are the conjugates of
`J`; the `q`-expansion side of the level-`N` modular polynomial. -/
noncomputable def cosetTwoVarPoly (ζ : Kˣ) (N : ℕ) (J : LaurentSeries K) : Polynomial (LaurentSeries K) :=
  (primCosetReps N).prod fun t => Polynomial.X - Polynomial.C (cosetConj ζ J t)

end Conjugates

end ModularCurve

end

/-
The `q`-Euler derivation and the `q`-expansion differential of a modular function field,
after FLT's `Definitions/Def_ModularCurve_HeckeDifferential.lean` (186 ln)
(<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_HeckeDifferential.lean>).

The pin's four sections split across two port modules:

* the Hecke-free `Euler`/`Shortcuts`/`QExpansion` calculus (`qEulerFun`/`qEuler`,
  `qEulerOn`, `diffQExp`/`diffQExp_D`/`diffQExp_smul_D`) now lives in
  `FLTForHuman/ModularCurve/QExpCalculus.lean`, so the analytic–algebraic bridge can
  import it without importing a Hecke-named module;
* this module keeps the pin's `Hecke`/`Bar` rows — `heckeDiffAlong` and its
  `AlgebraicClosure ℚ` specialisation `heckeDiffBar`, together with the two `abbrev`s
  `diffQExpBar` and `regularDifferentialsBar`.

Its own pin imports resolve to the ported `Defs/Laurent.lean` (via
`Defs/HeckeOperator.lean`), `Defs/Fields.lean`, `Defs/ArithmeticGalois.lean` (for
`modularFunctionFieldBar`, which the pin keeps in `Def_ModularCurve_HeckeOperator.lean`),
`Defs/RegularDifferentials.lean`, and — for `Differential.correspondence`,
`traceAlong`, `pullbackAlong` — the push-pull layer
`AlgebraicCurve/Differential/PushPull.lean`, ported from
`Definitions/Def_AlgebraicCurve_DifferentialPushPull.lean`.

Statements are transcribed verbatim; the pin's `import Mathlib` is replaced by the
specific imports below.
-/
module

public import FLTForHuman.Modular.Series.QExpCalculus
public import FLTForHuman.ModularCurve.Defs.HeckeOperator
public import FLTForHuman.ModularCurve.Defs.ArithmeticGalois
public import FLTForHuman.AlgebraicCurve.Differential.PushPull
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials

@[expose] public section

set_option autoImplicit false

-- The pin's `letI`/`haveI` walls are load-bearing (SET-1 §3); keep them literal.
set_option linter.style.haveILetI false

noncomputable section

open HahnSeries KaehlerDifferential AlgebraicCurve

namespace ModularCurve

section Hecke

variable (L : Type*) [Field L] [Algebra ℚ L] (N ℓ : ℕ) [NeZero N] [NeZero ℓ]

def heckeDiffAlong :
    Ω[laurentBaseChange L (modularFunctionFieldFull N)⁄L] →ₗ[L]
      Ω[laurentBaseChange L (modularFunctionFieldFull N)⁄L] :=
  Differential.correspondence (heckeBetaBar L N ℓ) (heckeAlphaBar L N ℓ)

theorem heckeDiffAlong_apply (ω : Ω[laurentBaseChange L (modularFunctionFieldFull N)⁄L]) :
    heckeDiffAlong L N ℓ ω =
      Differential.traceAlong (heckeBetaBar L N ℓ) (Differential.pullbackAlong (heckeAlphaBar L N ℓ) ω) :=
  rfl

end Hecke

section Bar

variable (N : ℕ)

variable [NeZero N]

def heckeDiffBar (ℓ : Nat.Primes) :
    Module.End (AlgebraicClosure ℚ) Ω[modularFunctionFieldBar N⁄AlgebraicClosure ℚ] :=
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  heckeDiffAlong (AlgebraicClosure ℚ) N ℓ

theorem heckeDiffBar_eq (ℓ : Nat.Primes) :
    heckeDiffBar N ℓ = (haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩;
      Differential.correspondence (heckeBetaBar (AlgebraicClosure ℚ) N ℓ)
        (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ)) :=
  rfl

abbrev diffQExpBar : Ω[modularFunctionFieldBar N⁄AlgebraicClosure ℚ] →ₗ[modularFunctionFieldBar N]
    LaurentSeries (AlgebraicClosure ℚ) :=
  diffQExp (modularFunctionFieldBar N)

abbrev regularDifferentialsBar : Submodule (AlgebraicClosure ℚ)
    Ω[modularFunctionFieldBar N⁄AlgebraicClosure ℚ] :=
  regularDifferentials (AlgebraicClosure ℚ) (modularFunctionFieldBar N)

end Bar

end ModularCurve

end

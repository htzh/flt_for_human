# QCoeffGrowth: the adelic detour and the direct classical proof

**Status: scoping note, 2026-12-25.** This note records why
`FLTForHuman/DeligneSerre/QCoeffGrowth.lean` currently pulls in a very large
dependency cone, what of that cone is genuinely used by the headline, and what
assets and effort a direct classical proof would need. No Lean module is
changed by this note.

The headline under discussion is

```lean
DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen
```

in [QCoeffGrowth.lean](../../FLTForHuman/DeligneSerre/QCoeffGrowth.lean).
Its conclusion is a purely classical statement about
`f : CuspForm (Gamma1 N) 1`: the good-prime coefficients `a_p(f)` satisfy a
summable square-mass bound with `log (1 / (s - 1))` for every `1 < s < 2`.

## 1. The current dependency cost

Measured from the current port import graph on 2026-12-25:

| quantity | current read |
|---|---:|
| direct imports of `QCoeffGrowth.lean` | 6 |
| transitive project modules | **754** |
| transitive project lines | **385,597** |

The six direct imports and the size of each import closure (including the root
module) are:

| direct import | closure modules | closure lines |
|---|---:|---:|
| `AutomorphicForm.Adelic.RankinSelbergCoefficientGrowth` | 602 | 311,438 |
| `LanglandsTunnell.WeightOneLiftFactorizationBound` | 413 | 180,498 |
| `ModularForms.PrimitiveFormExistence` | 126 | 58,746 |
| `AutomorphicForm.Adelic.Siegel.FiniteCover` | 82 | 25,348 |
| `ModularForms.QCoeffClass` | 2 | 363 |
| `RingTheory.DedekindDomain.HeightOneSpectrumRat` | 1 | 62 |

Those closures overlap, so the column is not additive; the union is the 754
modules above. The current area breakdown of that union is:

| area | modules | lines |
|---|---:|---:|
| `AutomorphicForm.Adelic` | 298 | 186,551 |
| `NumberTheory` | 158 | 63,050 |
| `ModularForms` (other) | 78 | 48,665 |
| other | 156 | 54,938 |
| `LanglandsTunnell` | 41 | 19,953 |
| `AutomorphicForm` (other) | 15 | 6,599 |
| `ModularForms.PrimitiveForm*` | 4 | 4,215 |
| `ModularForms.Analytic.Petersson*` | 4 | 1,626 |

In particular, the `LanglandsTunnell` + `AutomorphicForm.Adelic` + project
Petersson slice alone is **343 modules / 208,130 lines** in the current tree
(the older “275 modules” figure is stale). The project's Petersson cone is only
four modules here, but it is part of the adelic detour; the direct proof below
does not need the project Petersson development.

## 2. What the current proof actually does

The proof in `QCoeffGrowth.lean` makes the following chain:

1. From `hf₁` and the good-prime Hecke relation `hT`, invoke
   `CuspForm.exists_isPrimitiveForm_of_qCoeff_hecke_eigen` to replace `f` by a
   primitive form `g` at some level `M ∣ N` with the same coefficients away
   from a finite bad set.
2. Package `g` as a `HeckeEigensystem ℚ ℂ` using `thetaOf`, whose `a` values are
   `qCoeff g p` and whose `b` values are the Dirichlet character at the prime.
3. Use
   `exists_agrees_isArithGenuineCuspRealizable_of_isPrimitiveForm` to produce an
   `IsArithGenuineCuspRealizable` adelic object agreeing with `thetaOf` away
   from finitely many places. This is the point where
   `AutomorphicForm.Adelic`, the Siegel finite cover, and the Langlands–Tunnell
   factorization bound enter the closure.
4. Apply the adelic coefficient-growth theorem
   `exists_tsum_norm_a_sq_mul_rpow_absNorm_le_log_of_isArithGenuineCuspRealizable`
   to obtain the `log` bound plus a correction from finite places.
5. Pay back the finite-place correction with a finite sum `K` and compare the
   adelic places `HeightOneSpectrum (𝓞 ℚ)` with rational primes via
   `primeOf`, `placeOf`, `absNorm_placeOf`, and `primeOf_placeOf`.

The local namespace `RankinWeightOneReduction` contains 21 helper
declarations besides the headline. They are:

* 16 `HeightOneSpectrum (𝓞 ℚ)` / `primePlace` / `primeOf` / `placeOf` plumbing
  declarations;
* 4 `thetaOf` / `thetaOf_a` / `thetaOf_b` / `AgreesAwayFromFinite`
  realization declarations;
* 1 standalone norm lemma,
  `norm_dirichletCharacter_apply_prime_eq_one`, which is just the unit norm of
  a Dirichlet character on a prime not dividing its modulus.

No Lean module outside `QCoeffGrowth.lean` mentions any of those helper
declarations; the only importer is `DeligneSerre.QCoeffDensity`, which uses only
the headline. The 21 declarations are pinned public surface, however, so
deleting them is a checker-surface decision, not merely a Lean-cleanup
decision. See §7.

## 3. The key observation: the signature already contains the classical input

The headline assumes only

```lean
(f : CuspForm (Gamma1 N) 1)
(hf₁ : qCoeff f 1 = 1)
(hT : ∀ p, p.Prime → ¬ p ∣ N → ∀ n,
    qCoeff f (p * n) + ε (p) * (if p ∣ n then qCoeff f (n / p) else 0) =
      qCoeff f p * qCoeff f n)
```

There is **no `HasNebentypus f ε` assumption**. Therefore:

* the proof must use only `Γ₁(N)`-invariance of `f`, not a nebentypus slash
  rule;
* `hT` is already the good-prime `T_p` eigenrelation for the coefficients. It
  immediately gives, by induction on the prime factorization (for primes
  `p ∤ N`):

  ```text
  a_{m n} = a_m a_n                for coprime m, n with (mn, N) = 1,
  a_{p^{k+1}} = a_p a_{p^k} - ε(p) a_{p^{k-1}}    for p ∤ N.
  ```

  In particular no primitive-form splitting and no adelic realization is
  needed to get multiplicativity or the prime-power recurrence.

The current proof converts `f` to a primitive form only to feed the adelic
machinery. That conversion is not a hypothesis of the theorem and is not
needed by the classical argument.

## 4. Direct proof blueprint

The direct proof can keep the exact headline statement and remove every
`HeightOneSpectrum (𝓞 ℚ)` / `thetaOf` / `IsArithGenuineCuspRealizable` object
from the proof. The cleanest route has four parts.

### 4.1 Global Parseval bound

For `f : CuspForm (Gamma1 N) 1`, use the existing Mathlib bound

```lean
CuspFormClass.exists_bound
  -- ∃ C, ∀ τ, ‖f τ‖ ≤ C / τ.im ^ (k / 2 : ℝ)
```

at `k = 1`. This gives `‖f τ‖² * τ.im ≤ C²` for every `τ : ℍ`. This is the
global boundedness needed for the horizontal-line Parseval argument; it is
already in Mathlib and does not require the project Petersson development.

Use Mathlib's Parseval identity

```lean
UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp
  (h := 1)
  -- HasSum (fun n ↦ ‖(qExpansion 1 f).coeff n‖² * exp (-(4*π*n*y)))
  --        (∫ x in 0..1, ‖f ⟨x + y*I⟩‖²)
```

with the width-one strict period from `CongruenceSubgroup.strictPeriods_Gamma1`.
The `n = 0` term vanishes because `f` is cuspidal at infinity. The cusp bound
gives, uniformly in `y > 0`,

```text
∑_{n ≥ 1} ‖a_n(f)‖² exp (-4π n y) ≤ C² / y .
```

Use the Gamma integral identity (`Real.Gamma_eq_integral` or
`Complex.integral_cpow_mul_exp_neg_mul_Ioi`) and Tonelli/Fubini to interchange
the `y`-integral with the nonnegative sum. The result is the lemma

```text
∃ C₁, ∀ s, 1 < s → s < 2 →
  Summable (fun n : ℕ => ‖qCoeff f n‖² * (n : ℝ)⁻ˢ)
  ∧ ∑' n, ‖qCoeff f n‖² * (n : ℝ)⁻ˢ ≤ C₁ / (s - 1).
```

The constant `C₁` is independent of `s`; splitting the `y`-integral at `y = 1`
gives the `1 / (s - 1)` term and a bounded remainder. This is the only analytic
step of the direct proof.

### 4.2 Coefficient arithmetic from `hT`

Prove the multiplicativity and prime-power recurrence above directly from
`hf₁` and `hT`, using strong induction on `n` and the prime factorization of
`n` (the port already has extensive `Nat.primeFactors` / `Nat.factorization`
usage in `ModularForms/`). No primitive-form API is used.

### 4.3 Local Rankin–Selberg finite identity

Fix a prime `p ∤ N`. Let `α_p, β_p` be the roots of
`X² - a_p(f) X + ε(p)` in `ℂ`. Since `‖ε(p)‖ = 1` and the local coefficient
series `∑_k ‖a_{p^k}(f)‖² p^{-ks}` is a subseries of the global summable
series for every `1 < s < 2`, choose `s` arbitrarily close to `1` to deduce

```text
‖α_p‖² ≤ p,   ‖β_p‖² ≤ p.
```

The denominator factors must be the four roots of the local Rankin–Selberg
factor, not `α_p, β_p, conj α_p, conj β_p` themselves. Put

```text
A = ‖α_p‖²,   B = ‖β_p‖²,   C = α_p * conj β_p,   D = conj C.
```

Then prove the local generating identity (with the diagonal case handled
separately)

```text
∑_{k ≥ 0} ‖a_{p^k}(f)‖² X^k
  = (1 - X²) / ((1 - A X)(1 - B X)(1 - C X)(1 - D X)),
```

and hence, for `X = p^{-s}`,

```text
(1 - p^{-2s})⁻¹ ∑_{k ≥ 0} ‖a_{p^k}(f)‖² p^{-ks}
  = exp (∑_{m ≥ 1} (A^m + B^m + C^m + D^m) / (m p^{ms}))
  = exp (∑_{m ≥ 1} ‖α_p^m + β_p^m‖² / (m p^{ms})).
```

Dropping the terms `m ≥ 2` gives the single-prime inequality

```text
‖a_p(f)‖² p^{-s}
  ≤ log (1 - p^{-2s})⁻¹
    + log (∑_{k ≥ 0} ‖a_{p^k}(f)‖² p^{-ks}).
```

This is finite algebra and power-series/log estimates; no infinite Euler
product over primes is introduced.

### 4.4 Finite-set passage

For a finite set `S` of primes `p ∤ N`, finite multiplicativity and
`Finset.prod_tsum` (or `summable_finsetProd_of_summable_nonneg`) give

```text
∏_{p ∈ S} ∑_{k ≥ 0} ‖a_{p^k}(f)‖² p^{-ks}
  ≤ ∑_{n ≥ 1} ‖a_n(f)‖² n^{-s}
  ≤ C₁ / (s - 1).
```

Also bound the finite product of `(1 - p^{-2s})⁻¹` by the full positive series
`∑ n^{-2s}` and then by `ζ(2) = π²/6 < 2` (Mathlib
`hasSum_zeta_two` or the standard `p`-series summability lemmas). Taking logs
gives, uniformly in `S`,

```text
∑_{p ∈ S} ‖a_p(f)‖² p^{-s}
  ≤ log (1 / (s - 1)) + log (ζ(2) C₁).
```

Finally apply `Real.summable_of_sum_le` and `Real.tsum_le_of_sum_le` (or
`summable_of_sum_le` / `tsum_le_of_sum_le`) to the directed finite sets `S` to
obtain both the `Summable` conjunct and the `≤ log (1/(s-1)) + C` conjunct of
the headline. The proof is unchanged for `s` in the open interval `(1, 2)`.

## 5. Asset inventory

### Already present

| asset | where | role in the direct proof |
|---|---|---|
| `CuspFormClass.exists_bound` | [Mathlib Bounds.lean v4.34.0](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/NumberTheory/ModularForms/Bounds.lean#L220) | global `‖f τ‖²` bound for weight 1; removes the need for a new Eisenstein unfolding |
| `UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp` | [Mathlib Bounds.lean](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/NumberTheory/ModularForms/Bounds.lean#L292) | Parseval for the `q`-expansion |
| `UpperHalfPlane.qExpansion_coeff_eq_exp_mul_fourierCoeffOn`, `fourierCoeffOn_neg_eq_zero` | same file | support for Parseval and the cusp constant term |
| `Real.Gamma_eq_integral`, `Real.Gamma_pos_of_pos`, `Complex.integral_cpow_mul_exp_neg_mul_Ioi` | [Mathlib Gamma/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L405) | Mellin/Gamma form of `n^{-s}` |
| `MeasureTheory.lintegral_tsum`, `MeasureTheory.integral_tsum` | Mathlib measure theory | Tonelli/Fubini interchange |
| `summable_finsetProd_of_summable_nonneg` | [Mathlib Log/Summable.lean](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Analysis/SpecialFunctions/Log/Summable.lean#L104) | finite Euler product over a `Finset` |
| `EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers` | Mathlib `NumberTheory/EulerProduct/Basic.lean` | finite-factor passage without an infinite `tprod` (used in the scratch trial) |
| `hasSum_zeta_two` | [Mathlib ZetaValues.lean](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/NumberTheory/ZetaValues.lean#L453) | `ζ(2) = π²/6` |
| `Real.summable_of_sum_le`, `Real.tsum_le_of_sum_le` | Mathlib infinite-sum API | finite-uniform bound to `Summable` and `tsum` bound |
| `CongruenceSubgroup.strictPeriods_Gamma1` | Mathlib `NumberTheory/ModularForms/Cusps.lean` | width-one period for `Γ₁(N)` |
| `ModularFormClass.qCoeff`, `qCoeff_add'`, `qCoeff_const_smul'` | [QCoeff.lean](../../FLTForHuman/ModularForms/QCoeff.lean), [QCoeffClass.lean](../../FLTForHuman/ModularForms/QCoeffClass.lean) | coefficient vocabulary and linearity |
| `one_mem_strictPeriods`, `qExpansion` coefficient API | [HeckeTGL.lean](../../FLTForHuman/ModularForms/HeckeTGL.lean), [QExpansionCoeff.lean](../../FLTForHuman/ModularForms/QExpansionCoeff.lean) | `Γ₁(N)` period and `q`-expansion facts |
| `ModularFormClass.qCoeff_heckeT`, `PowerSeries.heckeT`, `coeffHeckeT` | [HeckeQCoeff.lean](../../FLTForHuman/ModularForms/HeckeQCoeff.lean), [HeckeOperator.lean](../../FLTForHuman/ModularForms/Defs/HeckeOperator.lean) | optional: identify `hT` with the `T_p` eigenvalue relation; the direct proof can also use `hT` algebraically |
| `DirichletCharacter.unit_norm_eq_one` (Mathlib) or existing `norm_dirichletCharacter_apply_prime_eq_one` | current `QCoeffGrowth.lean` / Mathlib | `‖ε(p)‖ = 1` for `p ∤ N` |
| `Nat.primeFactors`, `Nat.factorization` | Mathlib; many port uses | coprime multiplicativity and prime-power induction |

### Missing / would have to be built

1. **Global coefficient power-sum lemma.** No existing port or Mathlib lemma
   turns `hasSum_norm_sq_qExpansion_coeff_mul_exp` plus the cusp bound into
   `∑' n, ‖a_n‖² n^{-s} ≤ C₁ / (s - 1)` uniformly in `1 < s < 2`. This is the
   main new analytic bridge, roughly 100–180 lines.
2. **Local finite-product/log identity.** No existing lemma packages the
   quadratic recurrence roots, the `(1 - X²)` numerator, and the logarithm
   inequality for a single prime. This is the main new algebra/series lemma,
   roughly 100–160 lines.
3. **Coefficient multiplicativity/recurrence from `hT`.** Existing port code
   derives these from primitive-form/Hecke API; no standalone packaged lemma
   from the raw `hT` form is present. Roughly 40–80 lines.
4. **Nonholomorphic Eisenstein series `E(z,s)`.** It is **not** in Mathlib
   (Mathlib's `EisensteinSeries` development is holomorphic: `E2`, `E4`, `E6`,
   general holomorphic `eisensteinG`) and not in the port. The unfolding route
   proposed in the brief would need to build a level-one real-analytic
   Eisenstein series, its fundamental-domain integral, and the Parseval/Tonelli
   estimate. That is not needed if `CuspFormClass.exists_bound` is used as in
   §4.1; it should be treated as an alternative route, not a prerequisite.

## 6. Effort estimate

The 150-line intuition is a reasonable estimate for the *core mathematical
argument*, but the Lean proof will carry the following bookkeeping:

| work package | estimated new/changed Lean lines | risk |
|---|---:|---|
| global Parseval → `∑ ‖a_n‖² n^{-s}` bound | 120–180 | medium: Gamma/Tonelli interchange, `s`-uniform constant |
| coefficient multiplicativity and prime-power recurrence | 50–80 | low: algebra + `Nat.factorization` induction |
| local roots, finite Euler product, log inequality | 110–170 | medium: finite product and log bounds; avoid `tprod` |
| finite-set → `tsum` assembly and constants | 40–70 | low: Mathlib summability API |
| cleanup / surface / imports | 30–60 | depends on the checker decision in §7 |
| **total** | **~350–560** | one new focused module or rewrite of `QCoeffGrowth.lean` |

With the existing Mathlib Parseval and cusp bound reused directly, the initial
estimate was a one-day focused Lean task plus build/checker time. The completed
scratch trial (§9) came in at 2020 lines, so the polished-port estimate should
be revised to roughly 1–2 focused days: the extra size is mostly the analytic
Tonelli/lintegral bridge and local complex-root/log bookkeeping, not new
mathematics. The current `QCoeffGrowth.lean` is 258 lines but its proof is
carried by the adelic API; the direct proof replaces that with a much longer
self-contained classical development while removing the 754-module closure from
this file's imports.

If one insists on proving the horizontal-line cusp bound from scratch via the
unfolding/Eisenstein route, add a separate work package of at least several
hundred lines for `E(z,s)`; the Mathlib `CuspFormClass.exists_bound` route
avoids that cost.

## 7. Interface and checker consequences

* **Downstream Lean signatures:** none change. `QCoeffDensity.lean` only uses
  the headline; the headline's binders and statement remain identical.
* **Internal helper declarations:** the 21 helpers in
  `RankinWeightOneReduction` are not used outside `QCoeffGrowth.lean`. If the
  direct proof removes the adelic objects, those helpers can be deleted or moved
  to `lean/Reserve/` with their `spec-pin:` lines parked in the reserve pin file.
* **`check_port` surface:** `SET-AF131.md` records `QCoeffGrowth.lean` as
  `22 ok / 0 / 0` against its pin sources. Removing the 21 helper declarations
  changes that module's public surface even though no Lean consumer depends on
  them. The implementation plan should therefore decide explicitly between:
  1. **Full cut:** remove the 21 detour declarations and move their pin surface
     to `Reserve/ModularForms/PortOwnedSpecPins.lean`; keep only the headline and
     move `norm_dirichletCharacter_apply_prime_eq_one` to a small classical home
     if its pin row must stay; or
  2. **Minimal cut:** keep the helper declarations in `QCoeffGrowth.lean` and
     prove the headline directly, but then the detour imports still stay in the
     cone unless the helpers are moved out.
* The headline's `spec-pin:` lines stay in place and its statement check is
  unchanged in either case.

## 8. Recommended next step

Dispatch a focused implementation order with one new/rewritten module whose
imports are limited to the Mathlib modular-forms analysis layer
(`Bounds`, `Gamma`, `AddCircle`/measure theory, `Log.Summable`, `ZetaValues`)
and the small port `QExpansion`/`HeckeQCoeff` layer. Prove in order:

1. global power-sum bound from Parseval + cusp bound;
2. coefficient multiplicativity/recurrence from `hT`;
3. finite local Rankin–Selberg identity and log inequality;
4. finite-set `tsum` passage.

Keep the exact headline statement and run the normal targeted build and
`check_port` gates; decide the helper-surface cut (§7) before editing the
imports.

## 9. Scratch trial outcome (2026-12-25)

A background trial implemented the complete direct proof in the gitignored
scratch file

```text
lean/tmp/qcoeff-direct/QCoeffGrowthDirect.lean
```

and verified it with targeted elaboration:

```bash
cd lean
LEAN_NUM_THREADS=3 lake env lean tmp/qcoeff-direct/QCoeffGrowthDirect.lean
```

Result: exit 0, no `sorry`, no failed obligations, no warnings, and no
`maxHeartbeats` or linter-suppression options beyond the standard
`set_option autoImplicit false`. No git-tracked file was modified by the trial.

The scratch file is **2020 lines** and proves all four parts, including the
exact headline
`DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen`.
Its tested minimal imports are:

```lean
FLTForHuman.ModularForms.QCoeffClass
Mathlib.NumberTheory.ModularForms.Bounds
Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
Mathlib.Analysis.Real.Pi.Bounds
Mathlib.NumberTheory.DirichletCharacter.Bounds
Mathlib.Analysis.Complex.Polynomial.Basic
Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
Mathlib.NumberTheory.EulerProduct.Basic
Mathlib.NumberTheory.ZetaValues
```

Two corrections to the earlier blueprint were necessary:

* the local generating-function denominator uses the four Rankin–Selberg roots
  `A = ‖α_p‖²`, `B = ‖β_p‖²`, `C = α_p * conj β_p`, `D = conj C`, not
  `α_p, β_p, conj α_p, conj β_p` directly; the diagonal root case is separate;
* the finite-set passage is cleaner via
  `EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers` with a
  good-index coefficient function zeroed on non-coprime indices, still without
  any infinite `tprod`.

The scratch proof has now been promoted verbatim into
`FLTForHuman/DeligneSerre/QCoeffGrowth.lean` (with its header/provenance block
and the same two `spec-pin:` lines retained). The old adelic helper namespace
and the old six direct imports were removed. After rebuilding the import graph,
`QCoeffGrowth` has only one direct project import and two transitive project
modules (`QCoeff` and `QCoeffClass`, 363 lines total); the
`LanglandsTunnell`, `AutomorphicForm`, project `Petersson`, `PrimitiveForm`, and
`HeightOneSpectrumRat` cones are all at zero. The remaining work is the
surface/checker decision in §7 and the normal `check_port` gate.

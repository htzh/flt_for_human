# WORKORDER-MM1 — the Hecke row of the modular mouth: `exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`

**Status: landed and reviewed 2026-12-06** — `FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean`
(359 lines, 21 declarations): checker `21 ok / 0 mismatch / 0 missing / 0 own`, axioms
`[propext, Classical.choice, Quot.sound]` on the headline and on `main`, build
`✔ [5117/5117] … (6.9 s)`, dedup 0, `move_dead` 0. `Reserve/AbelJacobi/Mouth.lean`'s last
`sorry` is closed from it and `Interface.lean`'s row moved `.route` → `.stated`; the
measurement is recorded in [PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md)
under the 2026-12-06 update. `sum_slash_heckeTFamilyH` (a row of this pin file **and** of
`S_…periodLatticeOf_gammaH_heckeDiamondStable:348`) is not declared here: it is **promoted** in
`ModularCurve/Period/HeckeStability.lean`, where the port already had it `private`, and the
exception lives on that declaration as an `own:` row in `spec/decl_markers.tsv` — the pin spells
`CuspForm.gammaLift`/`CuspForm.unitOfPrimeNotDvd` where the port homes that block under
`CohCarrier`, and the policy puts the exception in the table, not in the source. One home, no
copy. Promoting it re-elaborates `HeckeStability`'s 24-module dependent cascade (16,199 lines,
≈201 s); that was paid once, one module per command.

This is the last owed row of the `Path`-free mouth: see
[PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md) §3 and §7.
The proposal's §7 already priced it ("a port of a proved coset computation plus a thin
assembly"); this order is that price, measured.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

**One pin node, taken whole**: 684 pin lines, 47 declarations. But the measurement is the
order's whole point:

```bash
python tools/deps/port_advise.py --targets tmp/mm1_nodes.txt
```

→ **25 declarations are byte-identical to declarations the port already has** (≈393 lines),
all in `FLTForHuman/ModularCurve/Period/HeckeStability.lean` under
`ModularCurve.HeckePeriod`. They are the `PeriodLatticeHStableProof` engine
(`IsPrimitive` and its four lemmas, `exists_isPrimitive`, `integral_segment_eq`, `slash_two`,
the two `slash_zero_apply_*`, `GammaHGL`, `Φ`, `Φ_apply_of_isPrimitive`, `period_eq_Φ`,
`Φ_smul_sub_Φ`, `Φ_smul_sub_Φ_mem`, `mkQ_Φ_smul`, `dualMap_period_eq`,
`sum_mkQ_Φ_smul_eq`, `dualMap_period_mem`, `heckeU_eq_sum`, `heckeTFamilyH`,
`det_heckeTFamilyH`, `heckeTLinH_dualMap_period_mem`, `heckeULinH_dualMap_period_mem`,
`diamondLinH_dualMap_period_mem`). **Import them; do not restate one line of them.**

So the work is the pin's second block, `ModularCurve.HeckeAbelJacobiH` (`S_:436–620`),
plus the headline: **≈22 declarations, ≈290 written lines**, in one new module.

**Not this order**: `HeckeStability.lean` (frozen — see §4 for the one lemma it keeps
`private`), `Reserve/AbelJacobi/Mouth.lean` (the manager closes its `sorry` from this module
afterwards; `FLTForHuman` must never import `Reserve` anyway), and
`HeckeDivHBarSinglePt.lean` (a landed premise, frozen).

## 2. The statement

Verbatim from the wrapper
`Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean:18-37`:

```
theorem ModularCurve.ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h0 : ModularCurve.HeckeBetaHDefined M H ℓ)
    (hα : ModularCurve.HeckeAlphaHBarIntegral ℂ M H ℓ) (hβ : ModularCurve.HeckeBetaHBarIntegral ℂ M H ℓ)
    [AlgebraicCurve.HasPrincipalDivisors ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ c' : UpperHalfPlane →₀ ℤ,
      Finsupp.mapDomain D.pt c' = ModularCurve.heckeDivHBar hα hβ (Finsupp.mapDomain D.pt c) ∧
      (∀ hℓM : ¬ ℓ ∣ M,
        (c'.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
            (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap
              (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
          ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) ∧
      (ℓ ∣ M →
        (c'.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) -
            (CuspForm.heckeULinH 2 ℓ).dualMap
              (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
          ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
```

The mathematics, in one paragraph: for a degree-zero divisor `E = mapDomain D.pt c` off the
cusps, the Hecke divisor `heckeDivHBar hα hβ E` is again a sum of points
(`heckeDivHBar_single_pt`, already landed), so the exponent `c'` **is** `liftAHom A c` for the
coset family `A` — `heckeUFamily ℓ` when `ℓ ∣ M`, `heckeTFamilyH M hℓ hℓM` otherwise. The
period sum of `c'` is `aj (liftAHom A c)`, and the whole content is that
`aj (A • τ) − T^∨(aj τ)` is a *constant* (`aj (liftA A I)`), so it lies in the period lattice
once the total coefficient is zero. That constant-vanishing is `dualMap_Φ_eq` plus
`IsPrimitive.sum`/`slash_two`.

## 3. The module

`lean/FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean` (new), imports:

```lean
import FLTForHuman.ModularCurve.Period.HeckeStability
import FLTForHuman.ModularCurve.HeckeDivHBarSinglePt
import FLTForHuman.ModularForms.Defs.GammaH
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
import FLTForHuman.ModularCurve.XH.PrincipalClosure
import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality
```

Never `import Mathlib` (an umbrella-importing probe costs ~100 s per `lake env lean` run;
FR-0384 in [../../logs/frictions.md](../../logs/frictions.md)).

Wire (leading `/- … -/` block, two lines):

```
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean
```

Namespace `ModularCurve.HeckeAbelJacobiH` (the pin's subject namespace; `p2m_*` plumbing is
not transcribed), with the headline at its wrapper name in
`ModularCurve.ComplexPlaceDictionaryOf`. `open ModularCurve.HeckePeriod` — that is where all
25 engine rows are (the pin's `PeriodLatticeHStableProof` label comes off; the file's
`section Engine` creates no namespace).

## 4. The 22 rows, with the port names they sit on

Pin lines in parentheses; all under `variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)`
or the pin's own local variables.

| pin row | what it is | the port pieces it sits on |
|---|---|---|
| `aj` (436) | `(ℍ →₀ ℤ) →+ Dual ℂ (CuspForm Γ_H 2)`, `Finsupp.liftAddHom fun τ => zmultiplesHom _ (Φ M H τ)` | `HeckePeriod.Φ` |
| `aj_apply` (439) | `aj c = c.sum fun τ n => n • periodAlongOf Γ I τ` | `periodAlongOf`, `Φ` |
| `aj_single` (444) | `@[scoped simp]`; `aj (single τ n) = n • Φ τ` | |
| `liftA` (450) | `τ ↦ ∑ i, single (A i • τ) 1` | |
| `liftAHom` (452) | `Finsupp.liftAddHom fun τ => zmultiplesHom _ (liftA A τ)` | |
| `liftAHom_single` (455) | `@[scoped simp]` | |
| `aj_liftA` (458) | `aj (liftA A τ) = ∑ i, Φ (A i • τ)` | |
| `dualMap_Φ_eq` (461) | the constant-vanishing: `T.dualMap (Φ τ) = ∑ i, (Φ (A i • τ) − Φ (A i • I))` | `exists_isPrimitive`, `IsPrimitive.sum`, `IsPrimitive.slash_two`, `Φ_apply_of_isPrimitive` |
| `aj_liftA_sub_dualMap` (475) | the same statement at `aj` | |
| `aj_liftAHom_sub_dualMap` (481) | `aj (liftAHom A c) − T.dualMap (aj c) = (c.sum fun _ n => n) • aj (liftA A I)`, by `Finsupp.addHom_ext` on single-vs-sum | |
| `aj_liftAHom_sub_dualMap_mem` (501) | the `∈ periodLatticeOf Γ` form, using `hsum : c.sum (fun _ n => n) = 0` | `periodLatticeOf` |
| `heckeUFamily` (511) | `Fin ℓ → GL (Fin 2) ℝ`, `fun j => heckeMatrix ℓ j` | `ModularForm.heckeMatrix` |
| `aj_liftAHom_heckeT_sub_mem` (513) | the `T_ℓ` clause: `A := heckeTFamilyH M hℓ hℓM`, `T := heckeTLinH 2 hℓ hℓM` | `HeckePeriod.{heckeTFamilyH, det_heckeTFamilyH}`, `CuspForm.coe_heckeTLinH_apply`, `CuspForm.stableT` |
| `aj_liftAHom_heckeU_sub_mem` (524) | the `U_ℓ` clause: `A := heckeUFamily ℓ`, `T := heckeULinH 2 ℓ` | `HeckePeriod.heckeU_eq_sum`, `CuspForm.coe_heckeULinH_apply`, `CuspForm.stableU`, `ModularForm.det_heckeMatrix` |
| `mapDomain_liftAHom` (557) | `mapDomain pt (liftAHom A c) = T (mapDomain pt c)` from the single-point law `T (single (pt τ) 1) = ∑ i, single (pt (A i • τ)) 1` | `Finsupp.mapDomain_*` |
| `exists_transcendental_xH` (578) | `∃ x, Transcendental ℂ x ∧ FiniteDimensional ℂ.adjoin {x} …` | `JOneES.exists_transcendental_finiteDimensional_laurentBaseChange` |
| `isCurveOver_xH` (588) | `IsCurveOver ℂ (laurentBaseChange ℂ (xHFunctionField M H))` | `AlgebraicCurve.isCurveOver_of_transcendental` |
| `deg_pt_eq_one` (596) | every place of the `X_H` function field has degree one | `IsCurveOver.deg_eq_one_of_isAlgClosed` (`AlgebraicCurve/Place/OrbitCardinality.lean:246`) |
| `degree_mapDomain_pt` (602) | `Divisor.degree (mapDomain D.pt c) = c.sum fun _ n => n`, by `Finsupp.induction` | `Divisor.degree_single` (`Defs/Divisor.lean:42`), `deg_pt_eq_one` |
| `main` (620) | the pin's `by_cases hdvd : ℓ ∣ M` assembly over `heckeDivHBar_single_pt` | `ComplexPlaceDictionaryOf.heckeDivHBar_single_pt`, `mapDomain_liftAHom`, the two `_sub_mem` rows, `degree_mapDomain_pt` |
| `solution` (663) | the headline; the pin's `solution` is `main` applied | `main` |

**Two rows need care, and they are the two the pin sets options for.**

1. `sum_slash_heckeTFamilyH` (`S_:356`) is a pin row, and the port keeps it **`private`** in
   `HeckeStability.lean:456`, so it is not importable. **Declare it in your module** at the
   pin's text (3 lines: `rw [Fintype.sum_option, heckeU_eq_sum, add_comm]; rfl`) — it is then
   a checked row, and `aj_liftAHom_heckeT_sub_mem`'s `hT` is one `rw`. Do **not** edit
   `HeckeStability.lean` to promote it; if a second consumer ever wants it, that is a
   manager's hub edit, not this order's.
2. `degree_mapDomain_pt` also exists as `AbelJacobi.Mouth.degree_mapDomain_pt`
   (`Reserve/AbelJacobi/Mouth.lean:227`) — **transcribe it**. `FLTForHuman` must never import
   `Reserve`, and the two statements differ in the dictionary's spelling.

The pin puts `set_option synthInstance.maxHeartbeats 1600000 in` and
`set_option maxHeartbeats 3200000 in` on `isCurveOver_xH`. **Neither is transcribed**: no
module carries `set_option maxHeartbeats`. The proof is six lines over a real instance
(`Algebra.IsAlgebraic.isSeparable_of_perfectField`); if it does not fit the 200 000 edit-loop
cap, that is an instance-inference defect to fix (playbook §3.5/§6), not a cap to raise.

## 5. Route and risks

Route: transcription plus one assembly (`main`). The one genuinely delicate step is
`aj_liftAHom_sub_dualMap`'s `Finsupp.addHom_ext` with the two locally-defined additive homs
(`Φ₁`, `Ψ`) — the pin's `let` + `DFunLike.congr_fun` shape transcribes, but if `isDefEq`
struggles with the `let`s, state the two homs at their explicit terms (playbook §6's zeta
rule). `dualMap_Φ_eq`'s final `ring` over duals is the pin's own step.

Stop-early list — one short message to the manager, then continue on the rest:

* a wrapper statement you cannot match, or the headline's frozen name must move;
* an engine row from §1 that is not where this order says, or whose statement differs from
  the pin's (say which, with the pin `:line`);
* an edit you believe `HeckeStability.lean`, `Defs/GammaH.lean` or another existing module
  needs — say so and stop;
* a declaration that will not fit `-DmaxHeartbeats=200000` after the playbook's two
  `sorry`-stub probes. Report what you stubbed; never a table of caps.

## 6. Build discipline (copied, no exceptions)

> Edit loop `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>`
> — the cap is **low on purpose**: a declaration that exceeds it has an
> instance-inference defect, and the low cap is what finds it. Never raise
> `maxHeartbeats`, never add a module `set_option maxHeartbeats`, and never measure a
> blow-up: the cap aborts it, the two `sorry`-stubs attribute it, and the fix is in the
> inference. **No command outlives two minutes, under any condition** — every `lake` and
> Lean invocation carries `timeout 110`, including the per-file `lake build`, which is
> serialized with `flock .lake/flt_build.lock` **run from `lean/`** (the lock lives in the
> lake tree and persists between calls; `/tmp` is tmpfs here and does not). **One module per
> command**: several modules are several invocations, one after another — never a loop of
> builds in one shell command, never several folded into one background job, and never a
> larger bound for one module than another. **Never a whole-tree `lake build`**: it does not
> fit the cap, so it is the user's action, not the agent's.

Log long output to `lean/tmp/mm1-*.log`.

## 7. Verification

1. edit loop on the file — silent, zero warnings;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularCurve.Period.HeckeAbelJacobi`;
3. `python3 spec/check_port.py --force FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean` —
   `0 mismatch / 0 missing` (the engine rows are imported, so they are not declared and not
   diffed; the module's own ≈22 rows are);
4. `#print axioms` on the headline and on `main` — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. `python3 ../tools/deps/dedup.py --module '*HeckeAbelJacobi*'` — 0 clusters;
   `python3 ../tools/deps/move_dead.py --source <file> --target <scratch>/Dead.lean --select dead --dry-run`
   — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; nothing outside
   the one new file (plus `lean/tmp/` scratch); no commit, no push.

## 8. Report back

The checker summary, the two axioms lines, the build log's last two lines, the line count, the
declarations kept `private` and why, **the list of the 25 engine rows you imported (confirmed
absent as declarations)**, whether `sum_slash_heckeTFamilyH` transcribed cleanly, and the one
or two declarations that cost wall time with what the cost was.

# The narrow ray class L-function — the consumer statements, port record

This is the record of the definition layer and of the rounds that built the χ-side θ-pair: what was
done, and the mathematical facts those rounds established. Prices, line counts, checker tallies and
status projections from those rounds have been **removed as unreliable** — they described states that
no longer exist and were being read as commitments. The state of the row, and the two obligations that
remain in their corrected shapes, are in [handover-ray-row.md](handover-ray-row.md); the register is
[../CARRY-FORWARD.md](../CARRY-FORWARD.md) (ray entry).

`NumberField.HasCommonPole` and its reduction were **deleted**: the per-class coset theta they served
lands on the *wide* fiber of the ray class. The Out-of-cone consumer
(`exists_completedRayL_functionalEquation_of_primitive` together with `exists_isGaussDatum`) lives in
`spec/RayClassArtinLConsumer.lean`, outside the library, with `sorry` bodies and no `spec-pin` wire
(§5).

## 1. Measured table

Removed. The tabulated line counts, declaration counts, build timings and checker tallies measured a
state that no longer exists and were being read as commitments.

## 2. What was delivered

The definition layer (1,105 pin lines) is transcribed whole and renamed out of the pin's block tokens:
`Deep.NTSupply` → `NumberField.RayClass`, `M4aP2` → `NumberField.RayClassCharacter`, `M4aTorus` →
`NumberField.RayClassLSeries`. The statements are verbatim (the last two are no longer in this module; see §5):

| statement | role |
|---|---|
| `NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one` | the D–S cone's row (102 silo) |
| `NumberField.exists_completedRayL_functionalEquation_of_primitive` | the Artin-L column's row (283 silo) — **stated only, out of cone, parked in `spec/RayClassArtinLConsumer.lean`** (see §5) |
| `NumberField.exists_isGaussDatum` | a premise of the second — **stated only, parked with it** |
| `NumberField.exists_completedRayL_functionalEquation_of_modulus_top` | **not** stated at all (see §5) |

Plus two declarations of the port's own (both `own:` rows in `spec/decl_markers.tsv`):

* `NumberField.HasCommonPole` — the obligation, as a `Prop`. Every per-class Dirichlet series
  `rayZeta 𝔣 C` is an entire function plus **one and the same** pole function, on the convergence
  half-plane `1 < s.re` (the punctured-plane form was false; see the repair note in §6).
* `NumberField.exists_differentiable_of_commonPole` — the reduction, **proved, no `sorry`**, axioms
  `[propext, Classical.choice, Quot.sound]`: given the decomposition and `χ ≠ 1`, the class sum is
  entire, because the pole term factors out and the character sums to zero over the ray class group.

So the first consumer's proof is `obtain ⟨g, pole, hg, hdec⟩ := (show HasCommonPole K 𝔣 from sorry)`
followed by the reduction — the single `sorry` *is* the obligation, and nothing else is missing.

## 3. The frontier movement

Removed. These were dependency counts of a state that no longer exists; they measured the port's
footprint, not its mathematics.

## 4. Instrument change (checker-wide)

The port homes the pin's supply blocks under subject namespaces, so a port statement says `IsParity`
where the pin says `M4aP2.IsParity`. `spec/lean_parser.py`'s `norm` now erases the three pin
qualifiers (`M4aTorus.`, `M4aP2.`, `Deep.NTSupply.`) on both sides, exactly as it already erased
`ModularCurve.` and `AlgebraicCurve.` for the same reason, and with the same monotone-direction
argument (it can only turn a mismatch into a match). Only the pin spelling carries a prefix, since the
port `open`s the namespaces; erasing a port namespace wholesale would also eat the `NumberField.` in
front of a fully qualified occurrence, which is why the erasure is one-sided.

Consequence for other work: the statement corpus must be rebuilt after this change
(`python3 spec/statement_db.py build`, 48 s) — a stale corpus keeps the pin's tokens and reports false
mismatches.

## 5. What was not delivered, and why

* `NumberField.exists_completedRayL_functionalEquation_of_primitive` (the abelian Artin-L column's
  283-line row) and its premise `NumberField.exists_isGaussDatum` — **out of the D–S cone and not
  deliverable at this time.** Both are parked as `sorry`-bodied statements in
  `spec/RayClassArtinLConsumer.lean`, outside the `FLTForHuman` library, with no `spec-pin` wire: a
  statement that is not proved claims no verification. They were moved out of the delivery module on
  2026-11-29 so that the module's only `sorry` is the in-cone obligation.
* `NumberField.exists_completedRayL_functionalEquation_of_modulus_top` (the `𝔣 = ⊤` sibling) — it is a
  premise of the second consumer in the pin's proof, not a consumer of this column. It stays on the
  shelf; wiring it would take the same treatment (statement verbatim, `sorry` body) if a column needs it.
* `NumberField.exists_continuousOn_exp_eq_rayClassLSeries` (684 silo) — a different subject (the Euler
  product and the logarithmic derivative), independent of the obligation above. It is not in this
  module and remains in the demand.
* Every other declaration of the pin's `S_M4aTorus_completedRayL_fe.lean` — the 12,126-line file's
  internal API (the partial zeta functions, the Gauss transform, the unit torus, the parity arithmetic).
  Delivering the consumers does not require it, and the note above is explicit that the pin's route to
  them is not the route the port took.

## 6. Residual obligation

The residual is recorded in [handover-ray-row.md](handover-ray-row.md); this section keeps the
definition-level facts that the next attempt needs.

*Merged into `CompletedRayL/RayKernel.lean` in the 2026-11-29 second round* (axioms `[propext,
Classical.choice, Quot.sound]`): the dual half of the rapid decay (`exists_rayDualTheta_bound`), the
continuity of both kernels (`rayKernel_continuousOn`), the coefficient dictionary
`rayClassLSeries_eq_tsum_chiIdeal`, and — in `CompletedRayL/FunctionalEquation.lean` — the class-group
`L`-series entireness (`exists_differentiable_eq_sum_partialDedekindZeta`, with its `dslope` pole
cancellation and the entire archimedean inverse).

**Definition repair, 2026-11-29.** `rayScale` (`CompletedRayL/RayTheta.lean`) was missing the archimedean
factor `2^{-2 r₂}`: the correct relation is `c^{-nK} = |disc K|·N𝔣·N𝔞²·2^{-2 r₂}`, which is the factor the
wide case gets from `covol_discr_cpow`. With the old value the unfold was false by `2^{s·r₂}`, and the
statement now carries the polar-term condition `hpol` explicitly, since without it the kernel only decays
like `t^{-nK/2}` at the origin and the Mellin integral does not converge on `1 < s.re` for `nK > 2`.

**The `HasCommonPole` quantifier repair** (kept for the record; that module is deleted): the quantifier
was cut from `s ≠ 0 → s ≠ 1 →` to `1 < s.re →`. The whole-plane form cannot hold: `rayZeta` is `LSeries`,
i.e. a `tsum`, whose value is `0` where the family is not summable, so a `∀ s` identity forces
`g C + pole` and `g C' + pole` to vanish on the open set `s.re < 0`, hence (identity theorem)
`g C = g C'` for all classes, hence `rayZeta C = rayZeta C'` off `{0, 1}` — false.

## 7. Third round (2026-11-29, late): the inversion moves onto the existing Poisson vocabulary

**Route.** `rayTheta_poisson` is no longer sought on the pin's ambient route (a Schwartz/ambient-Gaussian
Poisson development). The identity is the *shift-derivative* of the Poisson law the port already owns
(`thetaTerm`/`dualTerm`/`PoissonLaw`, `CompletedDedekindZeta/{Lattice,Poisson}.lean`): differentiating in
the shift `b` along `i • γ j` once per place produces the moment `γ j ⬝ v` on the primal side and
`-(i/t)(γ j ⬝ A⁻¹(w + i b))` on the dual side; the Wick contractions are the *mixed* second derivatives
`γ j ⬝ A⁻¹ *ᵥ γ j'`, which vanish because the real place functionals are orthonormal for the dual form;
and the affine constants of a translate cancel the shift in `b := -t·Aσ`, which is why the dual integrand
carries the polynomial in the dual point only and the translate appears as `addChar` of the coset
representative. Recorded in `topics/deligneSerre/TOPIC-grh-lean-overlap.md` §4.1d; the scratch derivation
is `tmp/m4a-route/INVERSION-DESIGN.md`.

**Landed this round.**

* `CompletedDedekindZeta/ThetaKernel.lean` — `multiIdealTheta_translate_poly` **proved** (the trace-dual
  bridge section): per-place parameters, translate, parity polynomial, dual sum over `traceDualIdeal`
  with the `(mult w)²` form. Generalises `multiIdealTheta_transformation` and the wide case's
  `heckeKernel_transformation_bridged` (`s = 0`, `T = ∅`). Eight public helpers with it:
  `placeFunctional_orthogonal` (the place functionals are `δ_{jj'}/y_j` for the dual form),
  `placeFunctional_dualForm` (a place functional on the dual form — where `(mult w)²` and the `-i/y_v`
  weight come from), `coordMatrixTranspose_inv_mulVec_eq_bridge` (Euclidean dual ↔ trace dual),
  `coordMatrix_mul_scaledGram_inv_mul_transpose`, `quadForm_scaledGram_eq_sum_normAtPlace` (the
  real-coordinate quadratic form, which is what admits a non-integral translate) and
  `idealLatticeSubEquiv` (+ its `[simp]` coercion lemma), the `K`-side ↔ ambient-lattice bridge that
  supersedes the private `latEquivSub` in `RayKernel`.
* `CompletedDedekindZeta/Poisson.lean` — `poissonLaw_poly` **proved** (the polynomial-weighted Poisson
  law: moments, arbitrary complex shift, pairwise `A⁻¹`-orthogonal functionals), by induction on the
  weight set with both derivative-under-`tsum` steps. `poissonLaw_poly_shift` has its two shift
  identities proved and is down to the `Finset.prod_add` subset expansion and the `tsum` exchanges.
  Public API added: `norm_thetaTerm`, `norm_dualTerm`, `dualForm`, `dualForm_shift`, `cQuad_sub_smul`,
  `liftToComplex_inv_transpose`, `dualLin_liftToComplex`; the twelve domination lemmas are `private`.
  `CompletedDedekindZeta/Lattice.lean` gained the five `realQuadForm_*` facts and `intCastVec_dot`,
  homed with the quadratic form rather than with the Poisson law.
* `CompletedRayL/RayKernel.lean` — `rayArchBlock_const` **proved**: the archimedean constant identity
  `2^{r₂}(√c)^{|S|} c^{-(nK s+|S|)/2} rayArchBlock = rayGammaFactor s · N𝔞^s` (in the `s`-form
  `N𝔞^s`), from the four existing `rayScale`/`ofReal_cpow` lemmas and no new helpers;
  `rayGammaFactor` moved above it (definition and docstring unchanged). `rayMellin_unfold_eq` now takes
  **one** hypothesis: `hIntω` is derived from `hMaster` by the unit-lattice tiling
  (`lintegral_rayMellinSummand_eq_tsum_shift`, stated over the free lattice because torsion cancels out
  of the domination; `integrableOn_orbitRepr_of_box`).
* `CompletedRayL/RayFold.lean` — `placeParam_one_div_neg` (`placeParam (1/t,-u) = placeParam (t,u)⁻¹`)
  exported from `private`: the assembly cannot state the primal/dual correspondence without it.
* `CompletedRayL/FunctionalEquation.lean` — a duplicated root-namespace `exists_…_of_modulus_top`
  removed (with its stale marker row); `CompletedRayL/RayKernel.lean` — the four L2 sub-lemmas
  (`rayScale_cpow_neg_nK`, `rayScale_sqrt_pow_mul_cpow_neg`, `ofReal_cpow_nat_mul`,
  `ofReal_cpow_int_mul`) spliced in from `tmp/m4a-route/u/u/splice/3_l2_parts.lean`.

**Open.** `poissonLaw_poly_shift` (engine, near done); `completedRayL_eq_sum_mellin` — `hMaster` (five
ingredients, none in the tree: `∏ unitPart^mult = 1`, weighted AM–GM, the numeric lattice-Gaussian
bound, the per-element `∫⁻_box` bound, and `∑' latQ^{-α} < ∞` for `α > rank/2`) and then the
orbit↔ideal `Equiv` and class sum; `rayTheta_poisson` and the `𝔣 = ⊤`, `S ≠ ∅` branch (assembly plan in
`INVERSION-DESIGN.md` §6–§8, and the same instantiation with the constant Gauss layer for `𝔣 = ⊤`).
Neither `hS`, `hχ` nor `hpol` is used by the unfold's route; the public statement stays
hypothesis-free.

**Frictions worth remembering.** Concurrent `lake build`s corrupt each other in `.lake` (one build
deleted a dependency's `olean` mid-flight); every build is now wrapped in
`flock tmp/m4a-route/.lake.lock`. A dependency module must never be left non-compiling while iterating:
iterate with `lake env lean` (writes no `olean`) and revert to `sorry` before stopping. A declaration
used above its own definition is a hard error, not a warning — inserting a helper block before the
theorem that uses it is the wrong order to grow a file.

**Pause point (2026-11-29, late), with the quota exhausted.** Both engine statements are now **proved**
and their modules have zero `sorry`: `poissonLaw_poly` and `poissonLaw_poly_shift` in
`CompletedDedekindZeta/Poisson.lean`, and `multiIdealTheta_translate_poly` in
`CompletedDedekindZeta/ThetaKernel.lean` (the latter's `sorryAx` is gone once
`poissonLaw_poly_shift` is in, which it now is). So the inversion's analytic engine and its number-field
refinement are complete.

`RayKernel.lean` builds with four `sorry`s, two of which are the parked remains of the `hIntω`-into-
`hMaster` collapse: the unfold port was interrupted mid-edit and its tiling lemma
(`lintegral_rayMellinSummand_eq_tsum_shift`) and its consequence
(`integrableOn_orbitRepr_of_box`) were left with failing `rw` steps, so both bodies are parked as
`sorry` with `rayMellin_unfold_eq` already rewritten to take only `hMaster`. **Resume here**: the two
`rw`s fail on (i) the `Prod.snd ⁻¹' unitBox` ↔ `Ioi 0 ×ˢ unitBox` measure restriction and (ii) the
`g +ᵥ (p.1, p.2)` ↔ `(p.1, p.2 + g)` point identity; both are local measure/coercion repairs, not
mathematical gaps. Everything else in the module is green and the statement checker is clean
(`0 mismatch / 0 missing` on `RayKernel`, `RayFold`, `FunctionalEquation`).

## 8. Fourth round (2026-11-29): the fold closes, and the duplicated layer goes

**The pause point is taken.** `lintegral_rayMellinSummand_eq_tsum_shift` and
`integrableOn_orbitRepr_of_box` are proved and merged, so `RayKernel.lean` stands at **two** `sorry`s
(`rayTheta_poisson`, `completedRayL_eq_sum_mellin`), not four. Neither gap was a `rw` repair of the
kind §7 predicted:

* the *measure* step is `IsAddFundamentalDomain.lintegral_eq_tsum''` on `Prod.snd ⁻¹' unitBox` for
  the product measure `ν = volume|_{(0,∞)} ⊗ volume`, and then one rewrite of the restricted measure,
  `ν.restrict (Prod.snd ⁻¹' unitBox) = volume.restrict (Ioi 0 ×ˢ unitBox)`. The identity is the
  unsigned twin of the one the signed fold already performs, and its scaffolding is the same five
  `have`s.
* the *real* gap was **injectivity**: `∑_{g : unit lattice} ≤ ∑_{x : nonzeroIdeal}` needs the
  parametrisation `g ↦ η_g • a` to be injective. It is `stabilizer_eq_bot` (the units act freely on
  the lattice) composed with `dirichletUnitEquiv` (an equivalence, so an arbitrary unit's exponent
  vector is `spanEquiv`-read off) — `injective_rayFundUnit_smul`, 20 lines. This is exactly the input
  the wide case's `rankinSelberg_unfold` does without, because it takes the orbit integrability as a
  hypothesis.
* the point identity `g +ᵥ (p.1, p.2) = (p.1, p.2 + g)` is the one the signed fold already uses
  (`Prod.ext rfl` + `AddSubmonoid.vadd_def` + `add_comm`); it never was the obstruction.

**Interface reduction.** `rayMellin_unfold_eq` now takes **one** hypothesis, `hMaster`: `hIntω` is
derived from it (tiling + `ENNReal.tsum_comp_le_tsum_of_injective` + `ne_top_of_le_ne_top`). Its two
unused hypotheses `h𝔣` and `hs : 1 < s.re` are deleted — the fold is an identity of integrals and
needs neither. What `completedRayL_eq_sum_mellin` still owes is therefore stated in one place:
`hMaster`, the orbit→ideal reindexing, and the class sum.

**Standards pass (`topics/refactor.md`), same round.** The private layer of `RayKernel` had been grown
as a fresh development: 12 of its helpers were *verbatim restatements* of lemmas already proved in
`RayTheta`/`RayFold`/`RayCoefficients`, hidden only because those modules kept them `private` (a
later module cannot see a `private` lemma, so it re-proves it; the trailing `'` in the name is the
scar). Fixed at the root — the sources are public, the copies are gone:

| deleted from `RayKernel` | now taken from |
|---|---|
| `latEquivSub` (a verbatim copy of the public `idealLatticeSubEquiv`) | `CompletedDedekindZeta/ThetaKernel` |
| `norm_rayPolyWeight_apply`, `chiIdeal_zero'`, `norm_uWeight_le_one'` | `RayTheta` |
| `prod_le_prod_nonneg'`, `r_mul_exp_neg_mul_sq_le'`, `prod_place_le'` | `RayTheta` |
| `signAt_mul_rayPolyWeight_embedding`, `signAt_mul_rayPolyWeight_mul`, `chiIdeal_unit_mul`, `placeParam_add_single_sq`, `rayParityWeight_add_single` | `RayFold` |
| `norm_chiIdeal_le_one'` | `RayCoefficients` |

Also in the same pass: the duplicated `variable (K …)` block at the head of `RayKernel` (the trace of
an interrupted edit, with its orphaned `/-! ## The kernels' rapid decay -/` banner), the stale
"Splice kit" comment that introduced the copied helpers, and the two same-named parity bounds
`norm_rayParityWeight_le` (on `1 ≤ t`) / `norm_rayParityWeight_le'` (on `Icc a b`), the second now
`…_on_Icc`. The `uWeight_zero'`/`uWeight_zero` rename follows the same rule.

Un-privating a lemma has a checker consequence: the nine newly public statements became *public
declarations without a wire*, so `spec/check_port.py` reported them `MISSING` (4 on `RayTheta`, 5 on
`RayFold`). They are registered as `own:` rows in `spec/decl_markers.tsv` — the table is checker
metadata, so this does not touch the build — and all eleven `CompletedRayL` modules are back to
`0 mismatch / 0 missing` (`RayKernel` 1 ok / 9 own, `FunctionalEquation` 1 ok / 3 own,
`ClassGroupBranch` 57 own).

**One duplication is left standing, and it is not a repair.** `CompletedRayL/RayGauss.lean` (731
lines, 28 declarations, no `sorry`) is a *second* development of the polynomial × Gaussian transform
and its odd Poisson summation — the subject that `CompletedDedekindZeta/Poisson.lean`'s
`poissonLaw_poly`/`poissonLaw_poly_shift` already carries, and the route §7 of this record adopted.
It is imported by nothing in the library (only by untracked scratch in `tmp/`), it is wired as 28
`own:` rows in `spec/decl_markers.tsv`, and its `spec-pin` is the same
`P2M/Sol/S_M4aTorus_completedRayL_fe.lean` that `RayKernel` already carries — so removing it moves no
frontier figure and costs no pin wire. It also violates hygiene independently (`namespace
RayGaussLattice` opened twice, three top-level `#print axioms`). Deleting an untracked module is not a
refactor a round may take on its own: **the call is the reader's**, and the two options are (a)
delete it, (b) keep it out of the library and let `RayKernel`/`RayGauss` merge once
`rayTheta_poisson` is proved from `poissonLaw_poly_shift`.

**State of the three named statements.** Unchanged in count (one analytic identity, the unfold, the
Hecke-sign half of the unit-modulus branch), but the unfold's residue is now one hypothesis instead of
two, and the `hIntω` ingredient is off the ledger:

| statement | residue |
|---|---|
| `rayTheta_poisson` | the pointwise shifted-Poisson evaluation, from `poissonLaw_poly_shift` (`Poisson.lean`'s poly law at the place functionals) — the analytic heart |
| `completedRayL_eq_sum_mellin` | `hMaster` (the Tonelli bound over the lattice), the orbit→ideal `Equiv` and the class sum; the fold, the per-orbit value `rayOrbitIntegral_eq` and `rayArchBlock_const` are proved |
| `exists_differentiable_eq_rayClassLSeries_of_modulus_top_of_ne_empty` | `rayTheta_poisson` with the **constant** Gauss layer |

## 9. Fifth round (2026-11-29): the shelf, the wiring rule, and the per-coset inversion

**`RayGauss` leaves the library.** The 731-line second development of the polynomial × Gaussian
transform is now `Reserve/NumberTheory/CompletedRayL/RayGauss.lean`: imported by nothing, superseded by
`CompletedDedekindZeta/Poisson.lean`'s `poissonLaw_poly_shift`, and inflating the row's cost by a
module that the row does not use. It builds green from `Reserve` and keeps its declarations, so the
argument stays readable; what it no longer does is count as live cost.

**One wiring rule for a theory (2026-11-29, adopted this round).** Only the module that *delivers* the
row is statement-checked: `CompletedRayL/FunctionalEquation.lean` keeps its two `spec-pin:` lines and
is the only wired module of the eleven. The other nine lost their wires, and their pin sources moved
to one header-only record, `Reserve/NumberTheory/CompletedRayL/PinRecord.lean`, so `frontier.py` still
counts them as ported. The reason is the one this log has recorded piecemeal for two rounds: below the
row, the port writes the mathematics in its own uniform vocabulary (`placeParam`, `unitBox`, `mellin`,
`traceDualIdeal`, `latQ`) while the pin writes it in torus coordinates, so there is nothing to diff —
and the per-declaration `own:` registry that said so was 156 rows of bookkeeping, now deleted (the
three of the wired module stay). Consequence for the next round: names and shapes inside the silo are
free, and a lemma made public costs no marker.

**The per-coset inversion is now an instantiation, not a port.** Two lemmas landed:

* `rayTheta_coset_eq` — for one coset representative, the lattice sum over `𝔣𝔞` of the parity
  polynomial times the Gaussian at the reciprocal parameter is the archimedean constant times the
  trace-dual sum carrying `addChar (genPoint a * z)`. The proof is `multiIdealTheta_translate_poly` at
  `y w = rayScale · placeParam (1/t, -u) w` plus exactly two rewrites: `rayPolyWeight` against the
  polynomial product, and `normAtPlace_apply` against the place value (on both sides — the primal
  exponent and the dual). No reindexing, no second coordinate system: `rayLat` *is* the theorem's
  index type by definition.
* `summable_rayPolyWeight_dualGauss` — the dual series without its Gauss layer is summable, which is
  what makes the finite `a`-sum and the `z`-tsum interchangeable in the assembly.

**What is left of the pointwise inversion** is now only assembly, and it is written out as a `calc`:
per coset apply `rayTheta_coset_eq`; `tsum_fintype` because `𝓞 K ⧸ 𝔣` is finite; `uWeight_add_mem` to
read `uWeight (genPoint a) = chiFin (out a) · uWeight x₀`; `Summable.tsum_finsetSum` for the
interchange; the definition of `gaussSummand` for the Gauss collapse; and one constant identity,
`rayInvConst` against the Poisson constant `(∏_w y_w^{mult w} · covol²)^{-1/2} ∏_{v∈S}(-i)/y_v`,
whose content is `∏_w placeParam (1/t,-u)_w^{mult w} = t^{-nK}` and `y_v^{-1} = placeParam (t,u)_v`.
The constant identity is ordinary `rpow` arithmetic and is the only part of the row that is not
mathematics.

**Also in flight:** the `hMaster` Tonelli bound for `completedRayL_eq_sum_mellin` — the estimate
`∑_x ∫⁻_{box} ‖rayMellinSummand s x‖ ≠ ⊤` for `1 < s.re`, whose ingredients are the box bounds on
`unitPart` (`unitPart_lower_bound`), the per-place absorption `r e^{-λ r²} ≤ (λ e)^{-1/2}` (**not**
`prod_place_le`'s `(1+1/λ)^{|S|}`, which produces a factor that grows in `x`), the `t`-integral
`∫ t^{σ-1} e^{-β L t} dt = Γ σ (β L)^{-σ}`, and `∑_x (latQ x)^{-σ} < ∞` for `σ > 1`.

**§9 continued: the inversion's constant is now named and evaluated.** The per-coset identity is
stated in terms of three named objects — `rayPoissonScale` (`∏_w y_w^{mult w} · covol²`),
`rayPoissonConst` (its inverse square root) and `rayPoissonPhase` (`∏_{v∈S}(-i)/y_v`) — and each is
evaluated: `rayPoissonScale = rayScale^{nK} t^{-nK} covol²` (`rayPoissonScale_eq`, from
`prod_placeParam_pow_mult`), `rayPoissonConst = rayScale^{-nK/2} t^{nK/2} covol⁻¹`
(`rayPoissonConst_eq`), `rayPoissonPhase = (-i)^{|S|} rayScale^{-|S|} ∏_{v∈S} placeParam (t,u)_v`
(`rayPoissonPhase_eq`, from `placeParam_one_div_neg` at the reciprocal parameter). The constant chain
then closes as `rayInvConst_mul_eq`:
`uWeight x₀ · rayPoissonConst · rayPoissonPhase = rayInvConst · t^{nK/2} · ∏_{v∈S} placeParam (t,u)_v`
— the row's own constant, with the `t`-power appearing as the complex `cpow` the statement writes.
`rayDualExponent_eq` pins the last bridge: `y_w^{-1} = rayScale^{-1} placeParam (t,u)_w`, so the
trace-dual Gaussian *is* `rayDualSummand`'s, `π` associativity and all.

What is left of `rayTheta_poisson` is the assembly's last three rewrites: the finite-`a`/`z`-tsum
interchange (`Summable.tsum_finsetSum` over `Finset.univ`), the per-`a` `uWeight_add_of_mem_eq_chiFin_mul`
step (it is stated for `x₀ * ↑α + 0`, which needs one `show` to meet `genPoint`), and the closing
`ring`. The `h1` per-coset equation and the `hcollapse` Gauss-collapse lemma are written; the failures
are shape mismatches in those three steps, not gaps.

**The three "shape mismatches" were API, and are now fixed at the API.** Recorded because the
diagnosis is the point: none of the three was a proof obligation, and each was a lemma of *ours*
stated in a different normal form from the object it is about — exactly what "one vocabulary" is
meant to prevent.

1. `uWeight_add_of_mem_eq_chiFin_mul` is stated for `x₀ * ↑α + m`, while the assembly's object is
   `genPoint a`, a `Subtype` whose coercion is `x₀ * ↑(out a)`; the lemma the assembly *wants* — the
   weight at a coset representative — did not exist. Added: `RayTheta.uWeight_genPoint`,
   `uWeight (genPoint a) = chiFin (out a) · uWeight x₀`, public, in the module that owns `genPoint`.
2. `rayDualExponent_eq` had the `π` outside the sum on one side and inside on the other, so the
   exponent's *association* differed from `rayDualSummand`'s. Restated with the `π` and the exact
   association (`(π · rayScale⁻¹) · ∑ …`), which is the form both `rayDualSummand` and
   `rayTheta_coset_eq` write.
3. `rayTheta_coset_eq`'s primal exponent was `∑ w, (rayScale · placeParam) · …` while the coset
   partition produces `rayScale · ∑ w, placeParam · …`. Restated in the partition's form, with the
   one `Finset.mul_sum` moved into the proof.

The lesson generalises: the normal form of an exponent (where a constant sits relative to a `∑`, and
how a `π` associates) must be *fixed once*, in the statement of the lemma that introduces the object
— `rayDualSummand`, `rayDualFamily` and `rayTheta_poisson` now all write it the same way.

**What the class sum actually owes (measured, not guessed).** The unit orbits of `nonzeroIdeal K 𝔞`
correspond to the ideals `J` with `J𝔞` *principal*, not to all integral ideals — so the orbit sum is
**per class group**: for each `C`, the orbits of `nonzeroIdeal K (classRepr C)` cover the ideals of one
class, and `chiIdeal J = 0` off the coprime-to-`𝔣` ones. Hence the statement's `∑_{C : ClassGroup}` and
the `classRepr` in `rayGammaConst`. The wide case already proved this reindexing:
`completedDedekindZeta_classSum` in `CompletedDedekindZeta/CompletedZeta.lean` is the same
decomposition (`∑_C partialDedekindZeta K C`), so the template for the ray case is a per-class copy of
it at `rayOrbitIntegral_eq`'s value, with `|N x|^{-s} = |N𝔞|^{-s} |NJ|^{-s}` supplying the scale.

**`masterBound` landed (the unfold's last analytic ingredient).** 472 lines, eleven declarations,
spliced before `rayMellin_eq_boxIntegral`; `#print axioms` = `[propext, Classical.choice,
Quot.sound]` (verified by the agent in its copy). Two things about it are worth keeping:

* the surviving exponent of the `t`-integral is `ν + 1` with `ν := ((nK : ℂ)·s/2 - 1).re`, i.e.
  `nK·s.re/2` — **not** `s.re`. `latQ` is a positive-definite form in the `Fin (nK) → ℤ` coordinates,
  so `∑_x (latQ x)^{-σ}` converges only for `σ > nK/2`; pricing the lattice sum with `s.re` is wrong
  for `nK ≥ 3`.
* the polynomial weight is absorbed by the **half-Gaussian** (`r e^{-μ r²} ≤ 1/√μ`,
  `mul_exp_neg_mul_sq_le_inv_sqrt`), not by `prod_place_le`'s `(1 + 1/μ)^{|S|}`: the `t^{-|S|/2}` of
  the former cancels the `(√t)^{|S|}` of `rayMellinWeight` exactly, while the latter leaves a `t`-power
  that is not integrable at `0`.

**The fold is now unconditional.** `rayMellin_unfold_eq` takes `(h𝔣 : 𝔣 ≠ ⊥) (hs : 1 < s.re)` and
derives the Tonelli bound from `masterBound`; `hMaster` survives only as the hypothesis of the two
inner steps (`rayMellin_eq_boxIntegral`, `rayMellin_boxIntegral_unfold`), which is where it belongs.

**Where the two branch statements stand (measured, not assumed).** `rayKernel_functionalEquation` and
both `thetaInversion` variants carry `h𝔣' : 𝔣 ≠ ⊤`, so closing `rayTheta_poisson` closes the row's
`hpol` branch only at `𝔣 ≠ ⊤`: the `𝔣 = ⊤`, `S ≠ ∅` statement needs its own inversion (the coset
structure degenerates there and the Gauss layer is constant), which is not a consequence of the
non-unit-modulus one.

**`rayTheta_poisson` landed: the analytic heart of the row is done.** 151 proof lines, spliced
verbatim from the scratch copy; statement, name and `private`-ness untouched; no new top-level
declarations. Verified in the live module:

```
rayKernel_functionalEquation  [propext, Classical.choice, Quot.sound]
exists_rayPair                [propext, Classical.choice, Quot.sound]
rayKernel_continuousOn        [propext, Classical.choice, Quot.sound]
rayKernel_isBigO              [propext, Classical.choice, Quot.sound]
rayClassLSeries_eq_tsum_chiIdeal [propext, Classical.choice, Quot.sound]
```

So the strong pair of the functional equation — decay at both ends, continuity, the inversion and the
pair — is **proved**, not conditional, on `𝔣 ≠ ⊤`. `RayKernel.lean` carries **one** `sorry`
(`completedRayL_eq_sum_mellin`) and `FunctionalEquation.lean` one
(`…_of_modulus_top_of_ne_empty`).

**Four instance-level traps the proof hit. They are properties of the definitions, so they are
mathematics once the shapes are right: they record that a shape decision had been made implicitly.**

1. `summable_norm_rayPolyWeight_dualGauss` has no `χ` parameter — `χ` does not occur in its type, so
   naming `(χ := χ)` is an error, not a courtesy.
2. Summability of a per-coset summand is not `Summable.mul_right` (that takes a *constant* factor,
   while `addChar` depends on `z`): go through the norm and `Summable.of_norm`.
3. The outer finite `∑'` over `𝓞 K ⧸ 𝔣` must be converted with `exact tsum_fintype _`, never
   `rw [tsum_fintype]` — the rewrite also fires on the inner lattice `∑'` and then fails for want of
   `Fintype (rayLat …)`.
4. `gaussSummand`'s *body* installs its own `Fintype (𝓞 K ⧸ 𝔣)` (`Fintype.ofFinite`), so after
   unfolding it the two finite sums range over different `Finset.univ` instances and any
   `tsum_fintype` juggling fails; bridge them with
   `Finset.univ = @Finset.univ _ (Fintype.ofFinite _)` proved by `ext x; simp`. The general lesson:
   where a definition supplies its own instance, the instance is part of the statement's shape.

The four cost more time than the mathematics did, which is the same diagnosis as §9's three "shape
mismatches": in each case a shape had been chosen implicitly (a definition supplying its own instance,
a factor that is not constant, a sum that is not the one the rewrite selects), and the proof then had
to work around a shape that the statement should have fixed.

## 10. State

**Closed.** The silo carries no `sorry`; the headline is axiom-clean. The two holes were closed by
dropping `hpol` from the unfold (it was never needed) and by giving the unit modulus its layer-`1`
dual (`exists_rayPair_top`). The proof is §13 of
[../../math/031-why-the-ray-class-row-needs-everything.md](../../math/031-why-the-ray-class-row-needs-everything.md).

The per-module tally that stood here was removed with the other projections: it counted lines and
`sorry`s in a shape of the silo that the corrected statements replace.

What the last four rounds established, in one line each: the fold and the orbit integrability (§8); the
inversion's constant named and evaluated, and the per-coset Poisson identity as an instantiation of
`multiIdealTheta_translate_poly` (§9); `masterBound`, the Tonelli bound, with the fold made
unconditional; `rayTheta_poisson`, whose dual sum runs over the whole dual lattice and therefore
carries the polar term already.

The statements that remain, in the shape the mathematics and the pin give them, together with the
instance traps, the build discipline and the normal forms not to regress, are in
[handover-ray-row.md](handover-ray-row.md).

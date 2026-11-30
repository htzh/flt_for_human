# The narrow ray class L-function's entireness row — closed

**Closed.** `NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one` is proved. The silo
`NumberTheory/NumberField/CompletedRayL/` contains no `sorry`, no `admit`, no `axiom` and no
`native_decide`; the transitive cone of the headline (19 local modules) is clean; and the headline's
axioms are `[propext, Classical.choice, Quot.sound]`. Single-target build:
`lake build FLTForHuman.NumberTheory.NumberField.CompletedRayL.FunctionalEquation` — success, no
`sorry` warning.

Proof in ordinary mathematics, every case and every constant:
[../../math/031-why-the-ray-class-row-needs-everything.md](../../math/031-why-the-ray-class-row-needs-everything.md) §13.

## What closed the two holes

**`completedRayL_eq_sum_mellin`** — `hpol` was never needed. The identity is
`rayMellin_unfold_eq` (unconditional on `1 < s.re`) composed with `rayOrbitIntegral_eq`, the
orbit→ideal dictionary (`orbitQuotEquiv`, `absNorm_orbitToIdeal`), `rayArchBlock_const`, and
`rayClassLSeries_eq_tsum_chiIdeal`. The statement now carries neither `hpol` nor the unused
`IsParity`/`[Fintype (𝓞 K ⧸ 𝔣)]` hypotheses, and it holds uniformly in `𝔣`, the unit modulus included.

**`𝔣 = ⊤`, `S ≠ ∅`** — the Gauss layer is replaced by the constant `1`, because at the unit modulus the
character has no finite part: `uWeight_top_eq` (`IsParity` at `⊤` makes `uWeight` the constant
`chiIdeal (𝔞⁻¹)`), then the unshifted Poisson law at shift `0` with `I = 𝔞`
(`multiIdealTheta_translate_poly`) gives the pointwise inversion `rayTopPointwise` and the kernel
inversion `rayKernel_functionalEquation_top`; since `S ≠ ∅` forces `rayPolyWeight S 0 = 0`, the
layer-`1` dual has no constant term and decays like a Gaussian, so `exists_rayPair_top` is a **strong**
`WeakFEPair` with `k = nK/2`. The row then assembles exactly as in the `hpol` branch: `Λ` entire from
the pair, multiplied by the entire `(rayGammaFactor)⁻¹`.

The `¬hpol` (class-character) branch was already closed through `ClassGroupBranch` +
`ClassGroupLSeries`, so all three branches of the row are now proved.

## Two corrections the closure forced

* **`hpol` is not a convergence condition.** It is exactly the hypothesis under which the *clipped*
  dual satisfies the functional equation, i.e. under which the strong pair on the clipped kernels
  exists. The Mellin integral converges on `1 < s.re` in every case: the lattice bound (`masterBound`)
  gives absolute summability there, so the unfold identity needs no hypothesis on the polar term.
* **`S = ∅` is not a branch.** The polar residue is a class-character sum and vanishes by orthogonality
  (`sum_classCharacter_eq_zero`), so one argument covers every `S`; the landed class-group route is a
  second proof of the same statement, not a separate case.

## Toolchain facts (measured)

* Serialize every Lean process: `flock tmp/.lake.lock …`; two concurrent runs corrupt `.lake`.
* Never write a source file while a build reads it.
* `lake env lean` does not apply the lakefile's `maxHeartbeats`; `RayKernel.lean` carries
  `set_option maxHeartbeats 4000000` for that reason.
* Single-target builds only (`lake build FLTForHuman.…CompletedRayL.FunctionalEquation`); no tree build.
* Run checks as background jobs; a check of `RayKernel.lean` takes a minute or more.

**Instance traps** (they cost more than the mathematics):

1. `gaussSummand`'s body installs its own `Fintype (𝓞 K ⧸ 𝔣)` via `Fintype.ofFinite`, so after
   unfolding it two finite sums range over different `Finset.univ` instances; bridge with
   `Finset.univ = @Finset.univ _ (Fintype.ofFinite _)` (`ext x; simp`).
2. An outer finite `∑'` over `𝓞 K ⧸ 𝔣` takes `exact tsum_fintype _`; `rw [tsum_fintype]` also fires on
   the inner lattice `∑'` and then fails for want of a `Fintype` instance.
3. `summable_norm_rayPolyWeight_dualGauss` has no `χ` parameter — `χ` does not occur in its type.
4. Summability of a per-coset summand is not `Summable.mul_right` (that takes a constant factor, while
   `addChar` depends on `z`): go through the norm, `Summable.of_norm`, then `mul_left`.

## API normal forms (do not regress)

* the dual exponent is `(π · rayScale⁻¹) · ∑ …` in every statement;
* the coset identity's primal exponent is `rayScale · ∑ w, placeParam … · …`;
* `RayTheta.uWeight_genPoint` splits the weight at `genPoint a`;
* `rayPoissonScale`/`rayPoissonConst`/`rayPoissonPhase` are the inversion's constant, and the constant
  chain is `rayInvConst_mul_eq`;
* the inversion's constant carries `c^(-n/2-|S|)`, one `c⁻¹` per place of `S` — not
  `c^(-(n+|S|)/2)`, which is what §12.1 of the math note said before §13 corrected it.

## What comes next, and it is not in this silo

The row is the entireness premise of Hecke's density theorem for prime norms in a residue class
(`NumberField.exists_forall_abs_tsum_absNorm_rpow_neg_sub_inv_finrank_mul_log_le_of_isCyclotomicExtension`,
and its sibling `…_of_isCyclotomicExtension`), both in the D–S cone, neither yet ported. Of that
theorem's seven premises the port already has `FrobeniusDensity.primeSum_toReal_add_log_isBigO`,
`FrobeniusDensity.tailSum_le`, `FrobeniusDensity.idealSum_ne_top`,
`InfinitePlace.sign_norm_eq_prod_sign_embedding_of_isReal` and
`Complex.exists_norm_le_of_continuousOn_of_exp_eq_of_tendsto`. The two missing ones are
`NumberField.exists_continuousOn_exp_eq_rayClassLSeries` (log of the L-series as a prime sum — the
sibling of this module: Euler product rather than functional equation) and
`ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one`.

The pin is `aa2d8b3`; the module's own anchors:
`https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_M4aTorus_completedRayL_fe.lean`
(`completedRayL_eq_sum_rayFoldMellin` at `#L10173`, `uWeight_top_of_ne_zero` at `#L10435`,
`topInvDual` at `#L10382`, `wallConj_top` at `#L11918`, `hole_top` at `#L11982`).

## Records

* the mathematics: [../../math/031-why-the-ray-class-row-needs-everything.md](../../math/031-why-the-ray-class-row-needs-everything.md) — §13 is the proof
* landing record: [ray-class-obligations.md](ray-class-obligations.md)
* route: [../topics/deligneSerre/TOPIC-grh-lean-overlap.md](../topics/deligneSerre/TOPIC-grh-lean-overlap.md) §4.1c
* wiring rule: only the headline module carries `spec-pin:`; the rest of the silo is unwired and its
  pins are parked in `Reserve/NumberTheory/CompletedRayL/PinRecord.lean`

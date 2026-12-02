# One home for the path-integral calculus

**Status: done (2026-12-04).** This note records a duplication that the port's own instruments could not
see, what it cost, and the two leftovers. The calculus is homed once; the plan and the measurement detail
are dropped, since they are executed.

## 1. The duplication

The pin copies a private prelude into every `S_` file that consumes it. For the integral's calculus that
prelude is the whole interval-path development — `IsPrimitiveAlong`, primitive uniqueness, the endpoint
law, reversal, concatenation — and the port, which is a library rather than a family of self-contained
files, carried it **two to four times across four modules**: ≈690 lines for one 266-line development.

Two of the copies were *public homonyms of one proposition*: the endpoint law was stated twice in the same
namespace under two names, and the reversal and concatenation laws of primitives were public once in
`CellPeriods` and once as `SpanRealProof.IsPrimitiveAlong.{symm,trans}` — which the pin declares `private`.

## 2. Why nothing caught it

Three shields, each a real property of the tree and none a reason to keep the duplication.

* **`private`.** Most copies were private, and the statement checker skips private declarations; private
  names also cannot clash, so nothing forced the issue.
* **The namespaces.** The pin states the block in three namespaces and the port has **two `CellPeriods`
  namespaces** (root, where the `CellDissection` files and the interface's call sites live; nested
  `AlgebraicCurve.CellPeriods`, where the finite-sum calculus lives). A law can therefore be stated once
  per namespace with no tool complaining.
* **The granularity of measurement.** The duplication report had been taken **per directory**, and the
  family straddles two of them: per directory it read 9 clusters / 85 lines and 0 / 0, while both together
  read 41 / 349, of which 19 clusters / ≈185 lines were this family. The instrument also missed the
  `SpanRealProof` copies even in one run, because the same statement is spelled `g ∘ unitInterval.symm` on
  one side and `fun t => g (unitInterval.symm t)` on the other.

The lesson is in the third item, and it is the one worth keeping: **a duplication gate scoped to a
directory is not a gate.** The pin's files are self-contained by construction, so every pin prelude is a
cross-file family, and the port's module boundaries do not coincide with the pin's file boundaries.

## 3. What was done

One public home, `FLTForHuman/AlgebraicCurve/AbelJacobi/PathPrimitive.lean` (266 lines, 22 declarations, in
the weakest context the calculus admits — a field, a topological space of places, complex charts, and
nothing else), at the pin's names, in the namespace the rest of the port's path-integral vocabulary uses,
with the **unconditional** form of the reversal law. The four carriers then import it and their copies are
deleted: 53 declarations / 674 lines removed, no statement changed anywhere.

Verification: the statement checker reads 60 rows with 0 mismatch / 0 missing over the touched modules; the
three headlines and the home's laws are `[propext, Classical.choice, Quot.sound]`; every module of the
downstream cone builds; and the duplication report over both directories drops to 23 clusters / 177 lines
with no calculus row left.

## 4. The two leftovers

* **The two `CellPeriods` namespaces.** Root `CellPeriods` holds the home, `Residue`, `Jumps`, `ArcValues`,
  `PeriodsResidues`, `ReciprocityRaw`; nested `AlgebraicCurve.CellPeriods` holds the finite-sum calculus
  (`pathIntegral_add`, `_smul`, `_sum`, the combination laws of primitives, the order-nonnegativity
  family). Unifying them is a cross-cutting rename of about thirty call sites in six files — worth doing
  before the next sweep, since until then the same trap can be walked again.
* **The small second tier.** What remains in the report is the deliberate `Assembly` ↔ `CellFamily`
  overlap (two different carriers: sharing a body would re-parent a public structure) plus about a dozen
  one-or-two-line adaptations, of which the `pathIntegral_sum` adapter and the `periodic_apply_arg`,
  `cell_bdry_periodic`, `nxt_bijective` and `wordMatrix_of_not_mem` pairs are the candidates for a single
  home. Each needs its statement read before an edit: shape clusters in this hemisphere have
  instance-context false positives.

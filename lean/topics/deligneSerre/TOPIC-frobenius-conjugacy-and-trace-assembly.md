# Topic: Frobenius conjugacy and the abstract trace assembly

**Status: landed.** The Galois-theory glue in `DeligneSerre/Assembly.lean` and
`DeligneSerre/NatCardRange.lean` is separated from the algebraic core, and the missing
place/Frobenius-conjugacy interface now lives in `NumberTheory/FrobeniusAtPlace.lean`.

## 1. The public Frobenius interface

`FrobeniusAtPlace.lean` now exposes:

- `ValuationSubring.exists_smul_eq_of_liesOverPrime` — places over the same rational prime are
  conjugate under `Γℚ`;
- `ValuationSubring.IsFrobeniusAt.mul_inv_mem_inertiaSubgroupIn` — two Frobenii at one place
  differ by an inertia element;
- `ValuationSubring.IsFrobeniusAt.smul_conj` — conjugating a place and a Frobenius element
  preserves the Frobenius property;
- `ValuationSubring.IsFrobeniusAt.exists_conj_eq` — if `ρ : Γℚ →* H` kills inertia at every place
  over `p`, then any two Frobenii over `p` have conjugate images in `H`:
  `ρ σ = h * ρ σ₀ * h⁻¹`.

The last statement is the reusable bridge: it turns one chosen Frobenius per prime into the
statement for all places and all Frobenii, for any conjugation-invariant property of the image.

## 2. The abstract complex-trace core

New module `FLTForHuman/DeligneSerre/AbstractTraceAssembly.lean`.

Its input is `DeligneSerre.TraceAssemblyData G N R m ι p g I bad`:

- `G` is an arbitrary group;
- `ι` indexes the test primes, with `p : ι → ℕ` and `g : ι → G`;
- `I : ι → Set G` is the pass-through inertia predicate;
- `bad : ℕ → Set ι` marks the prime excluded from a residual representation;
- the residual family `ρbar` is an explicit dependent function
  `∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ), G →* GL₂(ZMod ℓ)` with finite range,
  order dividing `m`, inertia pass-through, and characteristic-polynomial data at `g i`.

The main theorem
`DeligneSerre.exists_pair_complex_trace_frobenius_eq_of_forall_residual` returns the pair of
good complex lifts `ρ₀`, `ρ₁`, their residuals `ρbar ℓ₀ φ₀`, `ρbar ℓ₁ φ₁`, the factorization
witnesses `ρ₀ = ρG₀.comp (ρbar ℓ₀ φ₀).rangeRestrict` and the analogue for `ρ₁`, inertia killing
away from the respective excluded primes, and trace/determinant agreement with `t` and `d`
away from the respective excluded primes. It does not quantify over arbitrary finite-image
complex representations of `Γℚ`.

The residual function is a parameter rather than an existential inside the abstract theorem, so
the Galois wrapper can retain the finite-level witness for the exact residuals used by the
pair.

## 3. The Assembly wrapper

`DeligneSerre/Assembly.lean` now only supplies the Galois data:

- chooses one `(A_p, σ_p)` per good prime via
  `ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure`;
- sets `I i` to the union of the inertia subgroups over all places over `p i`;
- builds `TraceAssemblyData` from `hfam` using choice, keeping
  `GaloisFactorsThroughFiniteLevel` outside the abstract structure;
- recovers finite level of the returned `ρ₀`, `ρ₁` from the returned residual factorizations;
- uses `IsFrobeniusAt.exists_conj_eq` to upgrade pointwise agreement at `g i` to all places and
  Frobenii;
- calls
  `GaloisRep.exists_conj_eq_of_charpoly_frobenius_eq_of_galoisFactorsThroughFiniteLevel` on
  the pair and patches the single missing prime `p = ℓ₀`.

The public headline
`DeligneSerre.exists_galoisRep_complex_trace_frobenius_eq_of_forall_residual` is unchanged.

## 4. The NatCardRange split

The pure density lemmas `tsum_subtype_le_of_subset_union` and `le_of_density` are stated for an
arbitrary index type and an arbitrary nonnegative summable family `f s i`. The extracted
finite-group density-to-proportion lemma is `DeligneSerre.card_le_of_density`; its test set is

```text
{ i | i ∈ P ∧ π (g i) ∈ C }
```

for an injective weight `p : ι → ℕ` and a predicate `P` on indices. The predicate keeps the
wrapper's total function `g : ℕ → Γℚ` from contributing non-prime indices.

The Galois wrapper in `NatCardRange.lean` still chooses one Frobenius per rational prime and
uses `IsFrobeniusAt.exists_conj_eq` to relate the Chebotarev set `Tc` to the chosen test family
`T`. The inclusion `Tc ⊆ T ∪ S` transfers the Chebotarev lower bound to `T` by
`lower_bound_of_subset_union`. The final `GL₂(ZMod ℓ)` order bound still calls
`SemisimpleOrderBound`, and the Chebotarev instantiation still calls
`GaloisRep.sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective`.

The public headline
`DeligneSerre.exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le` is
unchanged.

## 5. Verification

- `LEAN_NUM_THREADS=5 timeout 110 lake build FLTForHuman.NumberTheory.FrobeniusAtPlace
  FLTForHuman.DeligneSerre.AbstractTraceAssembly FLTForHuman.DeligneSerre.NatCardRange
  FLTForHuman.DeligneSerre.Assembly` succeeds.
- `lake env lean` on the four modules reports no target warnings or errors.
- Public declaration names and signatures were checked with a temporary `#check` file; the two
  Deligne–Serre headlines retain their original binders.
- The touched modules use plain `section` with explicit `public` markers on their exported API;
  there is no `@[expose]` or `public section` in these files.
- `lake shake --force --add-public --fix --only <module>` was run on the four touched modules.
  It removed only redundant transitive imports in those modules; the four modules were rebuilt
  successfully afterwards.
- No `sorry` was introduced.

## 6. Direct IWYU imports

The four modules now carry direct imports obtained from the public/private split of their
compiled `.olean` and `.olean.private` data, not from transitive project re-exports. Project
modules used only by proof bodies are imported privately, project modules appearing in public
signatures are imported publicly, and `Mathlib.*` dependencies are reduced only within the
external public-import DAG.

The direct project imports are:

- `FrobeniusAtPlace.lean`: public `GaloisRep.Defs.FrobeniusTrace`,
  `GaloisRep.Defs.Ramification`; private `NumberTheory.ValuationAtPlace`.
- `AbstractTraceAssembly.lean`: private `GaloisRep.RepLift`,
  `NumberTheory.FrobeniusDensity.DegreeOnePrimesInfinite`; no direct project public imports.
- `NatCardRange.lean`: public `GaloisRep.Defs.FrobeniusTrace`,
  `GaloisRep.Defs.MatrixRepresentation`, `GaloisRep.Defs.Ramification`,
  `GaloisRep.Defs.Residual`; private `DeligneSerre.Irreducibility`,
  `GaloisRep.Chebotarev`, `GaloisRep.Prelude`, `NumberTheory.FrobeniusAtPlace`,
  `ModularCurve.SerreImage.SemisimpleOrderBound`.
- `Assembly.lean`: public `GaloisRep.Defs.FrobeniusTrace`,
  `GaloisRep.Defs.Ramification`, `GaloisRep.Defs.Residual`; private
  `DeligneSerre.AbstractTraceAssembly`, `GaloisRep.ConjFromFrobenius`,
  `GaloisRep.Prelude`, `NumberTheory.FrobeniusAtPlace`.

The four modules and the direct consumers of `FrobeniusAtPlace` that were built after the split
(`Chebotarev`, `ConjFromFrobenius`, `ExistsFrobeniusConjPow`, `GenusEquality`,
`FunctionFieldIsAlgClosed`, `FunctionFieldIndex`, `HeckeGalois.Surjective`,
`ModularityLifting`) all compile.

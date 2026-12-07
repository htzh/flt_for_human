# WORKORDER HS3 — the residue-sum row for a slash-invariant form, and the top node's headline

**Status: landed, 2026-12-07 — the cone is closed.** The last unported node of the cone
`frontier.py --target UpperHalfPlane.exists_residue_cuspForm_div_sub --include-leaves`:
`UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` (435 pin lines, the
wrapper `Theorems/Thm_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`),
plus the restoration of the top node's headline at the pin's statement, which this node discharges.

Four of the cone's five nodes are in: `PeriodicVanishing.lean` (the two boundary rows, `9 ok / 0 own`),
`LevelOneResidue.lean` (the level-one row, `112 ok / 0 own`), and `CuspFormResidue.lean` (the top
node's engine, `7 ok / 4 own`, the four central rows recording a rename only). The top node's headline
is deliberately not stated there yet, because its last conjunct is this node; it goes in at the pin's
text with no added hypothesis, as the final step of this order (§4).

**Landed.** `FLTForHuman/ModularForms/Analytic/SlashInvariantResidueSum.lean`: the sibling node's
fifteen declarations (14 engine rows in `UpperHalfPlane.ResidueTrace`, the headline in
`UpperHalfPlane`), plus — as §4 planned and §6.4 of the worker's report independently confirmed — the
top node's headline `exists_residue_cuspForm_div_sub` at the pin's statement, with no added
hypothesis. Checker **16 ok / 0 mismatch / 0 missing / 0 own / 0 kw**; the pin's own
`UpperHalfPlane.exists_residue_cuspForm_div_sub` row is the one the wrapper
`Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean` states. Silent under the low cap,
per-module build green, `#print axioms` clean on all 16.

Two things the worker settled and this order did not foresee:

* **`residue_smul` is a name collision, not a duplicate.** The level-one node's copy is the
  full-group row, this node's copy is the Γ-restricted one; the port keeps both, the general above
  (as `residue_smul_of_mem`) and the special case below, each at its pin statement — the import order
  is the pin's, so neither can be derived from the other in place. The checker matched the renamed
  copy at its content tier, so the rename cost no marker row.
* **`Fintype (SL(2,ℤ) ⧸ Γ)` without `haveI`**: mathlib's `Subgroup.fintypeQuotientOfFiniteIndex` is
  registered once as a `local` instance — no `set_option`, no exported instance, no linter warning.

And the structural finding, which changed §4's plan: the top node's headline cannot live in
`CuspFormResidue.lean` (the pin's top node imports this node, while this module imports the engine
below it — a cycle), so the headline is stated here, in the module that consumes it, rather than in a
module holding nothing else.

## 1. Scope

**In scope.** The pin file above, whole. **Out:** everything else — the engine it uses is landed (see
§2.3), and the headline restoration is a manager step (§4) that must not change any statement.

**No new mathematics.** The pin's content is a reduction: symmetrise the general-`Γ` residue data over
`SL(2,ℤ) ⧸ Γ`, apply the level-one row to the symmetrised form, and transport the sum back through
the orbit/stabiliser count. If a step looks like it needs an argument the pin does not have, report it.

## 2. Source and route

### 2.1 Files

[`P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean)
(435 lines) and its wrapper. Local clone `~/proj/fermats-last-theorem`; a copy of the `S_` file in
`lean/tmp/aj2-w1/pin/`. The module's wire is the wrapper and the `S_` file (two `spec-pin:` lines),
plus the header's pinned raw URLs.

### 2.2 The statement (from the wrapper; this is what the checker diffs)

```lean
theorem UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (ω : ℍ → ℂ) (c : ℍ → ℂ) (S : Finset ℍ)
    (hΓ : ∀ γ ∈ Γ, ω ∣[(2 : ℤ)] γ = ω)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
      (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im))
    (hloc : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = c τ / (z - τ) + g z)
    (hS : ∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ)
    (hinj : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ') :
    ∑ σ ∈ S, c σ / Nat.card (MulAction.stabilizer Γ σ) = 0
```

### 2.3 Deliverable

**Module** `FLTForHuman/ModularForms/Analytic/SlashInvariantResidueSum.lean`. The headline in
`UpperHalfPlane`; the engine rows in `UpperHalfPlane.ResidueTrace`, the namespace `LevelOneResidue.lean`
already opens — a namespace is extended, not reopened by a second module, so declare into it and let
the module boundary be the file's.

**The engine is landed; declare only what is not there.** `LevelOneResidue.lean` already has, at the
pin's statements and all diffing `ok`: `residue_unique`, `residue_smul`, `loc_slash`,
`mob_sub_mob`, `mob_one`, `tendsto_mob`, `finite_stabilizer`, `finite_moving`, `det_entries`,
`num_mul_denom_sub`, `denom_eq`, `num_eq`, `denom_ne_zero'`, `analyticAt_num`, `analyticAt_denom`,
`eventually_im_pos`, `hasDerivAt_mob`, `mob_contDiffAt`, `ofComplex_mob`, `im_mob_pos`, and the
fundamental-domain geometry; `CuspFormResidue.lean` has `mob` (the total quotient),
`mob_coe`, `analyticAt_mob`, `deriv_mob_ne_zero`, `residue_transport`. `import` both and **do not
re-declare any of them** — in particular the pin's `det_entries` … `loc_slash`, `residue_unique` and
`finite_stabilizer` blocks are duplicates of landed rows and must not be transcribed again.

What is genuinely new, and is yours: the orbit/stabiliser block
(`stabilizer_smul_mk`, `mem_orbit_stabilizer_iff`, `mem_stabilizer_stabilizer_iff`, `stabEquiv`,
`card_orbit_mul_card_stabilizer`), `slash_inv_eq`, the representative block (`rep`, `rep_spec`,
`rep_congr`, `orbit_rep`, `rep_inj`, `residue_eq_sum_filter`, `sum_trace_residue_div`), and the
headline. Check each against mathlib first: `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`
exists in `Mathlib/GroupTheory/GroupAction/Quotient.lean` and `stabEquiv`/`card_orbit_mul_card_stabilizer`
are the pin's own general-group formulation — use mathlib where it is the same statement, and say in
the header which rows are mathlib and which are the pin's.

## 3. Route, drift, risks

* The pin's proof is: set `Ω := ∑ q : SL(2,ℤ) ⧸ Γ, ω ∣[2] q.out⁻¹` and `C x := ∑ q, c (q.out⁻¹ • x)`;
  show `Ω` is invariant under all of `SL(2,ℤ)` and decays, `C` is the residue function of `Ω`, the
  representative set `S.image (rep S)` covers and is injective; apply the level-one row; then the
  orbit/stabiliser count identifies `∑_x C x / card (stabilizer SL(2,ℤ) x)` with
  `∑_σ c σ / card (stabilizer Γ σ)`.
* Expect the usual drift: `ModularForm.SL_slash`/`SL_slash_apply` at the `ModularForm` namespace,
  `QuotientGroup.out_eq'`/`mk_out_eq_mul` under their current names, `SlashAction.sum_slash`,
  `Finset.sum_equiv`/`Fintype.sum_congr`, `SetLike`/`Subgroup` coercions. `#check` before transcribing.
* The two places to be careful: the `Fintype (SL(2,ℤ) ⧸ Γ)` instance from `[Γ.FiniteIndex]` (no
  `haveI` — it trips the `haveILetI` linter and the zero-warning gate), and `Nat.card` on
  `stabilizer Γ σ` (the landed `finite_stabilizer` gives the `Finite` instance).

## 4. The headline restoration (manager step — done, in this module)

`UpperHalfPlane.exists_residue_cuspForm_div_sub` is stated in this module, not in
`CuspFormResidue.lean`: the import order is `CuspFormResidue → LevelOneResidue → this module`, so a
headline that calls this module's row (and the top node is above it in the pin) belongs here, at the
pin's statement, with no added hypothesis. The proof is the pin's, its last line the single
application of this module's row to `ω = f / (F − t)`. The module's wire therefore carries the top
node's wrapper as a third `spec-pin:` line.

## 5. Build discipline

Edit loop `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>`; the cap is
low on purpose and is never raised; no `set_option maxHeartbeats`, no `sorry`, no `axiom`, zero
warnings, one module per command, `lake build` as
`timeout 110 flock .lake/flt_build.lock lake build <module>`, never a whole-tree build. Logs under
`lean/tmp/hs3/`; scratch in `lean/Scratch*.lean` (git-ignored), deleted at the end.

## 6. Verification

1. Edit loop silent, exit 0, no warnings.
2. `lake build FLTForHuman.ModularForms.Analytic.SlashInvariantResidueSum` green.
3. `python3 spec/check_port.py <module>`: **0 mismatch / 0 missing**, and **no marker rows** — no
   in-source `-- pin:`/`-- own:` comment, and no `spec/decl_markers.tsv` row unless a *public*
   declaration genuinely cannot be matched any other way (report any such row with its reason). A
   duplicate of a landed row is not a reason: import it instead.
4. `#print axioms` on every public declaration: `[propext, Classical.choice, Quot.sound]`, no
   `sorryAx`.
5. No `import Mathlib`, no `p2m_`/`kw_` tokens, no line comments; docstrings carry the mathematics; the
   header says the subject, the pin source and what is assumed from the landed modules.

## 7. Report

`lean/tmp/hs3/REPORT.md`: the module, the declaration table with lines written, which pin declarations
were imported rather than re-proved (the dedup list above, verified one by one), the checker and
axioms outputs verbatim, the build command, and the drift actually hit. A blocker is a four-line
message at first belief.

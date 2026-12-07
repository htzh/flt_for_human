# TOPIC — the Hecke correspondence on a point divisor of `X_H(M)`

The mathematics behind the `heckeDivHBar_single_pt` set. The plan, the measurement and the
schedule are [SET-HDH.md](SET-HDH.md); the orders are `WORKORDER-HDH1..6`. This note is the
subject: what the theorem says, why it is true, and where in the port each ingredient lives.

## 1. The statement

Fix `M ≥ 1`, a subgroup $`H \le (\mathbb{Z}/M)^\times`$, and let $`\Gamma_H(M) \le \mathrm{SL}_2(\mathbb{Z})`$
be the preimage of $`H`$ under the lower-right-entry character
$`\Gamma_0(M) \to (\mathbb{Z}/M)^\times`$. Let $`X_H(M)`$ be the modular curve, $`\mathbb{C}\cdot F_0`$
its function field over $`\mathbb{C}`$, and $`D`$ a complex place dictionary for
$`\Gamma_H(M)`$ and $`F_0 = F(\Gamma_H(M))`$: an assignment $`\tau \mapsto D.\mathrm{pt}(\tau)`$
of places to points of $`\mathbb{H}`$, with positive ramification numbers $`\mathrm{ram}(\tau)`$,
invariant under $`\Gamma_H(M)`$, whose valuation rings are cut out by boundedness of the
realisation $`\mathrm{realizeOf}`$, and satisfying the order law

```text
ord_{D.pt τ}(x) * ram(τ) = meromorphicOrderAt (realizeOf Γ x ∘ ofComplex) τ .
```

For a prime $`\ell`$ with `q ↦ q^ℓ` carrying $`F_0`$ into the function field of
$`\Gamma_H(M) \cap \Gamma_0(M\ell)`$, with both degeneracy maps integral and that field having
principal divisors, the divisor Hecke operator is

```text
heckeDivHBar = β_* ∘ α^*        (β : q ↦ q^ℓ,  α : the inclusion of function fields)
```

and the theorem is the classical description of $`T_\ell`$ (respectively $`U_\ell`$) on the
divisor of one non-cuspidal point:

* **`ℓ ∤ M`.** For every $`\rho \in \Gamma_0(M)`$ whose lower-right entry is $`\ell`$ mod
  $`M`$, and writing $`\beta_j = \begin{pmatrix} 1 & j \\ 0 & \ell\end{pmatrix}`$,

  ```text
  T_ℓ [D.pt τ] = Σ_{j=0}^{ℓ-1} [D.pt (β_j τ)] + [D.pt ((ρ · diag(ℓ,1)) τ)] .
  ```

* **`ℓ ∣ M`.**

  ```text
  U_ℓ [D.pt τ] = Σ_{j=0}^{ℓ-1} [D.pt (β_j τ)] .
  ```

Both are equalities of divisors, so coinciding points contribute with multiplicity.

References: Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*,
Prop. 3.36 and §7.2–7.3; Diamond–Shurman, *A First Course in Modular Forms*, §5.2 and §7.9.

## 2. Why it is true, in the port's vocabulary

Three independent facts meet.

**(a) A place of the function field *is* a point of the curve.** The dictionary gives
$`\tau \mapsto D.\mathrm{pt}(\tau)`$; the converse — every place is the point it was built
from — is `ComplexPlaceDictionaryOf.exists_pt_eq_of_mem`. Injectivity up to the group is the
statement

```text
D.pt τ = D.pt τ'  ↔  ∃ γ ∈ Γ_H(M), γ • τ = τ'
```

(`ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH`), and it is *not* formal: two points that
are not $`\Gamma_H(M)`$-conjugate must be separated by some function in the field. The
separating function is a ratio $`g/h`$ of two modular forms of one weight with
$`g(\tau)h(\tau') \ne g(\tau')h(\tau)`$; that is
`ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`, whose engine is the
`Γ₀(N)` case plus the diamond twist and the `Γ₁` power trick
(`ModularForm.exists_gamma1_coe_eq_pow_of_forall_slash_eq`). The `Γ_H` case additionally
consumes the division-values theorem: power sums of $`\wp(h/M)`$ over $`h \in H`$ determine
the $`\Gamma_H(M)`$-orbit up to the $`j = 0`$ and $`j = 1728`$ degeneracies — the `d = 1, 2, 3`
alternative of `CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq`.

**(b) The fibre of a place under `β` is counted by a ramification index.** For a finite
integral map $`\beta`$ of function fields, $`\beta_*`$ of a place $`w`$ is
$`e(w \mid \beta_* w)`$ copies of $`\beta_* w`$ as a divisor, so the computation needs

```text
D'.ram(τ) * (D'.pt τ).ramificationIndexAlong β = D.ram((diag(ℓ,1)) • τ)
```

together with $`(D'.pt \tau).\mathrm{restrictAlong}\,\beta = D.\mathrm{pt}(\mathrm{diag}(\ell,1)\tau)`$
— `ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand`. The companion lemma
`restrictAlong_pt_eq_pt_of_le` does the same for an arbitrary inclusion of groups, which is
what makes the tower $`F(\Gamma_H(M)) \subseteq F(\Gamma_H(M) \cap \Gamma_0(M\ell))`$ usable:
the intersection is $`\Gamma_{H'}(M\ell)`$ for $`H' = H.\mathrm{comap}(\mathrm{unitsMap})`$
(`CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap`), and the two function fields
coincide (`ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap`).

**(c) The ramification number is half a stabiliser order.** The dictionary's
$`\mathrm{ram}`$ is pinned down by

```text
2 * ram(τ) = #{γ ∈ Γ ⊔ ⟨-1⟩ : γ • τ = τ}
```

(`ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer`), which follows from the
orbit-stabiliser count

```text
#{stab_{Γ ⊔ ⟨-1⟩}(τ)} * #(Γ ⊓ ⟨-1⟩) = 2 * #{stab_Γ(τ)}
```

(`ModularCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer`,
pure group theory) and the divisibility
$`\#\mathrm{stab}_{\Gamma \sqcup \langle -1\rangle}(\tau) \mid 2\,\mathrm{ram}(\tau)`$
(`…card_stabilizer_dvd_two_mul_ramification`), which in turn is the elliptic-point count for
a meromorphic function on $`\mathbb{H}`$: the order at $`\tau`$ of a
$`\Gamma`$-invariant `F` is a multiple of half the stabiliser order
(`UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq`).

## 3. The two cases, and where the extra coset goes

The double coset $`\Gamma\,\mathrm{diag}(1,\ell)\,\Gamma`$ has $`\ell+1`$ classes when
$`\ell \nmid M`$, represented by the $`\beta_j`$ ($`j = 0, \dots, \ell-1`$) together with one
more, $`\rho\,\mathrm{diag}(\ell,1)`$ for any
$`\rho \in \Gamma_0(M)`$ with $`\rho_{11} \equiv \ell \pmod M`$ — such a $`\rho`$ exists
exactly because $`\ell`$ is a unit mod $`M`$, and changing $`\rho`$ by an element of
$`\Gamma_H(M)`$ changes the representative by an element of $`\Gamma`$ on the left, which
acts trivially on the point. When $`\ell \mid M`$ the bottom-right entry of every element of
$`\Gamma_0(M)`$ is divisible by $`\ell`$, so no such $`\rho`$ exists and the double coset
decomposition has only the $`\ell`$ classes $`\beta_j`$: $`T_\ell`$ degenerates to $`U_\ell`$.

The one genuinely new assembly is `HeckeDivHBarSinglePt.main`: it computes the stabiliser of
$`\tau`$ in $`\Gamma_H(M) \sqcup \langle -1 \rangle`$ by counting the points of the fibre of
`β` above $`D.\mathrm{pt}(\tau)`$ modulo the diamond action (the `idxSet`/`cover`/`disjoint`
block), then matches that count with the divisor $`\beta_*`$ of the single point using (b).

## 4. The port's layout

| mathematical role | module | headline |
|---|---|---|
| the dictionary, the realisation, the order law | `ModularCurve/ComplexPlaceDictionary{,Of,Point,Action}.lean` (landed) | `realizeOf_eq_div`, `exists_pt_eq_of_mem` |
| every place is a point; places separate orbits | `ModularCurve/ComplexPlaceDictionaryOrbit.lean` | `pt_eq_pt_iff_gammaH` |
| restriction of a place along a field inclusion, and along `q ↦ q^ℓ` | `ModularCurve/RestrictAlongPt.lean` | `restrictAlong_pt_eq_pt_of_le`, `restrictAlong_pt_qExpand` |
| elliptic-point orders: `#stab ∣ 2·ord` | `ModularForms/Analytic/PointStabilizer.lean` | `natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` |
| the group-theoretic count, and `2·ram = #stab` | `ModularCurve/OrbitStabilizer.lean`, `…/CardStabilizerRamification.lean`, `…/RamificationEqCardStabilizer.lean` | `card_stabilizer_sup_zpowers_…`, `card_stabilizer_dvd_two_mul_ramification`, `two_mul_ramification_eq_card_stabilizer` |
| separating `Γ_H`-orbits by ratios of forms | `ModularForms/Gamma0Separation.lean`, `…/GammaHSeparation.lean` | `exists_gamma0_apply_mul_apply_ne_…`, `exists_gammaH_apply_mul_apply_ne_…` |
| division values determine the orbit | `ModularForms/CohCarrier/DivisionValues.lean` | `exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` |
| the level dictionary `Γ_H(M) ∩ Γ₀(Mℓ)` | `ModularForms/CohCarrier/GammaHAlgebra.lean` (append), `ModularCurve/XH/FunctionFieldComap.lean` | `gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap`, `xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap` |
| `℘` and the invariants under scaling; `℘` separates up to sign | `Elliptic/PeriodPair/ScaleUnits.lean`, `…/Separation.lean` | `weierstrassP_scale`, `sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq` |
| the theorem | `ModularCurve/HeckeDivHBarSinglePt.lean` | `heckeDivHBar_single_pt` |

## 5. What is new mathematics and what is transcription

Transcription: the `PeriodPair` scaling leaves, the `restrictAlong` engine, the `Γ₀`/`Γ_H`
separation blocks (whose `exists_scalar`/`int_indep` core the port already has as
`ModularCurve.JSeparatesOrbits`), the group-counting block, and about 90 of the 108 engine
rows of the target file.

New mathematics, in the sense that the port has no copy to import: the division-values
argument (`ρ` built from `℘`-power sums, then `exists_unit`), the `q ↦ q^ℓ` ramification
computation (`realizeOf_qExpand_eventuallyEq` and the `shiftCoeff` block beneath it), the
`j`-line degree count inside `RamEqCard` (`jphi`, `JLine`, `sum_ord_eq_finrankAlong`,
`termwise`), and `HeckeDivHBarSinglePt.main` with its `idxSet`/`cover`/`disjoint` orbit count.

## 6. Recorded negatives

* mathlib has no complex-place dictionary for a congruence subgroup, and no statement of
  the Hecke correspondence on divisors; the whole dictionary layer is the port's own.
* The pin's `p2m_export`/`p2m_open` walls and its `attribute [-instance]`/`attribute [-simp]`
  blocks are generation plumbing, not mathematics, and are not part of the statement.
* The pin states the theorem for a *single* point divisor. The general divisor case is
  linearity of `heckeDivHBar` (a `Divisor` additive map) and is deliberately not restated.

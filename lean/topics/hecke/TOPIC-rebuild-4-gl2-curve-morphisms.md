# Rebuilt Hecke layer — the `GL₂⁺(ℚ)` curve-morphism theory

**Status: consolidated theory note; the `GL₂⁺(ℚ)` layer landed 2026-12-23/24 and this
note records it 2026-12-24.**
**Parent:** [TOPIC-rebuild-3-weight-two-switch.md](TOPIC-rebuild-3-weight-two-switch.md).
**Previous:** [TOPIC-rebuild-2-cellpair-adjoint-gaps.md](TOPIC-rebuild-2-cellpair-adjoint-gaps.md).
**Chronological audit:** rebuild-3 §6.8–6.14 (and §6.19 for the weight-one
decision). This note is the standing description of the resulting theory rather than
a log of individual audits.

**Strategic status.** The immediate reason for building this layer was to eliminate
one `S`-excluded lemma, `NormSqPow`, by replacing its auxiliary
fundamental-domain integral with cell-pair geometry. **That is not strictly
necessary for the current target**: the weight-one theory keeps the analytic
`ModularForms/Analytic/Petersson*` stack (rebuild-3 §6.19 records why no algebraic
"square to weight two" pairing replaces it), and the same Petersson pairing serves
all weights. The `GL₂⁺(ℚ)` work is therefore best read as a **structural discipline
layer**: it is landed, it gives the clean weight-two `NormSqPow` proof, and it
unifies several previously piecemeal modular-curve symmetries. It is not the
critical path to the weight-one endpoint.

## 0. Summary

1. **The layer is the ratio-field normalizer engine on the `X_H` family**, plus its
   instantiation for three kinds of `GL₂⁺(ℚ)` elements: the upper unipotent
   translates $`t_{q,u}`$, the lower unipotent normalizers $`\gamma_k`$, and the
   diagonal correspondence $`\mathrm{diag}(q)`$.
2. **All three live on one curve**, $`X_H(Mq, \ker)`$ with
   `diagKernel M q` $`= \ker\big((\mathbb{Z}/Mq)^\times \to (\mathbb{Z}/M)^\times\big)`$,
   which is exactly $`\Gamma_1(M) \cap \Gamma_0(Mq)`$.
   No ad-hoc auxiliary groups (`Lam0`, `Gamma(M)`) remain in the weight-two proof.
3. **The weight-two norm identity `‖a‖² = q` is now pure covering-degree +
   automorphism geometry**: $`t_{q,u}`$ and $`\gamma_k`$ are unitary curve
   automorphisms (degree $`1`$), $`\mathrm{diag}(q)`$ is the standard
   degeneracy correspondence with covering degree $`q`$ when $`q \mid M`$, and the
   remaining step is character orthogonality.
4. **The rational `q`-expansion model is not stable under `GL₂⁺(ℚ)`**, but the
   *complex ratio field* is. `NormalizerRatio` uses the complex ratio field
   precisely to avoid the cyclotomic twist obstruction.
5. **The full-level `X(N)` dictionary was not completed.** The sound full-level
   partial interface and the exact obstruction lemmas are landed; the successful
   proof lives entirely on the existing `X_H` family.
6. **Because weight one still needs Petersson, this layer is optional for the
   final theorem.** Its value is conceptual and hygiene: one normalizer engine
   instead of bespoke `diamondAutXH`/`FrickeAlgEquiv`/`tGL` arguments, and a
   weight-two proof whose mechanisms are visible.

## 1. What was built — module map

All modules below are in `FLTForHuman/` and were checked by direct
`lake env lean` / `lake build -q` in the sessions recorded in rebuild-3
§§6.8–6.14. The namespace is `ModularCurve.FullLevel` unless stated otherwise.

### 1.1 Normalizer ratio engine — `Modular/Interface/GammaHNormalizer.lean`

For a normalizer $`g \in \mathrm{GL}_2(\mathbb{R})`$ of $`\Gamma_H(N,H)`$:

* `modularFormSlashNormalizer` and `cuspFormSlashNormalizer` produce the slash
  $`f \mid_{[k]} g`$ as a form for the same group, given
  `Γ_H(N,H) ≤ conjGL Γ_H(N,H) g`; their underlying functions are recorded by
  `coe_modularFormSlashNormalizer` / `coe_cuspFormSlashNormalizer`.
* `NormalizerRatio.pull` defines the pullback on the complex `q`-expansion field
  $`\mathrm{qExpFunctionFieldC}\ \mathbb{C}\ \Gamma_H(N,H)`$ by slashing a
  numerator/denominator pair of modular forms. `pull_mem`, `pullField`, `homRing`,
  `homAlg` package it as a $`\mathbb{C}`$-algebra homomorphism; `pull_eq` computes.
* `normalizerHomXH` is the induced $`\mathbb{C}`$-algebra endomorphism of
  `XH N H` (one containment direction plus $`\det g \gt 0`$).
  `normalizerEquivXH` upgrades it to a $`\mathbb{C}`$-algebra automorphism when
  both $`\Gamma \le \mathrm{conjGL}\,\Gamma\,g`$ and
  $`\Gamma \le \mathrm{conjGL}\,\Gamma\,g^{-1}`$ hold.
* `coe_normalizerEquivXH_apply` records the underlying Laurent series;
  `coe_normalizerEquivXH_apply_eq_of_qL_slash` is the key comparison lemma: a ring
  endomorphism of `LaurentSeries ℂ` that matches the slash on the `q`-expansion of
  every modular form agrees with `normalizerEquivXH` on the whole function field.
* `tGLAutXH` specializes `normalizerEquivXH` to $`t_{q,u}`$ on
  `XH (M * q) (diagKernel M q)` for $`q \mid M`$, and
  `xhHermitianPair_tGL_unitary` proves its first-kind pullback is unitary for
  `xhHermitianPair`.

The engine is defined for arbitrary `Γ_H(N,H)` and arbitrary positive-determinant
normalizers. It therefore also covers proper-divisor Atkin–Lehner involutions
$`W_Q`$ in principle; a `W_Q` instance on this engine (and a replacement of the
existing bespoke Atkin–Lehner field equivalences) is not yet constructed.

### 1.2 The single curve `X_H(Mq, ker)` — `Modular/Interface/GammaHDiagKernel.lean`

* `diagKernel M q` is the kernel of
  $`(\mathbb{Z}/Mq)^\times \to (\mathbb{Z}/M)^\times`$
  (`diagKernel_eq_ker`).
* `fullLevelDiagSubgroup_eq_gammaH` proves the equality of subgroups
  $`\mathrm{fullLevelDiagSubgroup}\ M\ q = \Gamma_H(Mq, \mathrm{diagKernel}\ M\ q)`$,
  following from `fullLevelDiagSubgroup_eq_inf`, i.e. it is
  $`\Gamma_1(M) \cap \Gamma_0(Mq)`$. `mem_gammaH_diagKernel_iff` gives the
  entrywise description: $`(Mq) \mid A_{10}`$ and $`A_{11} \equiv 1 \pmod M`$.
  `gammaH_le_Gamma1` gives the inclusion into $`\Gamma_1(M)`$.
* `restrictToGammaH`, `diagSlashCusp`, `tGLSlashCusp` view
  $`F`$, $`F \mid_{[k]} \mathrm{diag}(q)`$, and (for $`q \mid M`$)
  $`F \mid_{[k]} t_{q,u}`$ as forms for this group, with the underlying slash
  functions recorded by `coe_restrictToGammaH`, `coe_diagSlashCusp`,
  `coe_tGLSlashCusp`.
* `gammaH_le_conjGL_tGL_of_dvd`, `gammaH_le_conjGL_tGL_inv_of_dvd`,
  `conjGL_gammaH_tGL_eq`, `conjGL_gammaH_tGL_inv_eq`: $`t_{q,u}`$ normalizes the
  group in both directions when $`q \mid M`$.
* `xHTopFunctionFieldC_bot_mul_eq_diagKernel`,
  `xHTopLBC_bot_mul_eq_diagKernel`, and
  `xHTopEquivXH : XHTop M ⊥ (M * q) ≃ₐ[ℂ] XH (M * q) (diagKernel M q)` identify
  the top curve of the degeneracy map with the single `X_H` curve.

### 1.3 Dictionary compatibilities

**`Modular/Interface/GammaHTGLDictionary.lean`** (`tGL` slash):

* `tGLUnit q u : ℂˣ`, the root of unity $`\exp(2\pi i u/q)`$, and
  `qParam_tGL_smul_int`.
* `qL_slash_tGL`: the `q`-expansion of $`f \mid_{[k]} t_{q,u}`$ is
  $`\mathrm{qTwist}\ (\mathrm{tGLUnit}\ q\ u)\ (\mathrm{qL}\ f)`$ — a
  coefficientwise root-of-unity twist.
* `diffEquiv_tGLSlashCusp`: under `periodNormalizedEquiv`, the $`t_{q,u}`$-slash
  corresponds to pullback along `normalizerEquivXH`. Its `diagKernel`
  specialization is `diffEquiv_tGLSlashCusp_diagKernel` in terms of `tGLAutXH`.

**`Modular/Interface/GammaHDiagDictionary.lean`** (`diag(q)`):

* `diagPullback M q := xHTopEquivXH ∘ heckeBetaHBar ℂ M ⊥ q`, with
  `coe_diagPullback` giving `q ↦ q^q` and `coe_xHTopEquivXH` recording that the
  top-field identification is the identity on Laurent series.
* `diffEquiv_diagSlashCusp`: under `periodNormalizedEquiv`, the diagonal slash
  $`F \mid_{[2]} \mathrm{diag}(q)`$ corresponds to pullback along
  `diagPullback`.
* `xhHermitianPair_diagSlashCusp`: for prime $`q \mid M`$,
  $`\langle \omega_{\mathrm{diag}}, \omega_{\mathrm{diag}} \rangle
  = q\, \langle \omega_F, \omega_F \rangle`$.
  This is `xhHermitianPair_pullbackAlong_eq_finrankAlong` applied to
  `diagPullback`, using `finrankAlong_heckeBetaHBar` ($`q`$ in the $`q \mid M`$
  branch) and `finrankAlong_algEquiv_eq_one_of_equiv` for `xHTopEquivXH`.

**`Modular/Interface/GammaHLowerUnipotent.lean`** ($`\gamma_k`$):

* `lowerUnipotentSL`, `lowerUnipotentGL`: the matrix
  $`\gamma_k = [[1, 0], [M k, 1]]`$.
* `gammaH_le_conjGL_lowerUnipotent_of_dvd` and the inverse direction: for
  $`q \mid M`$, $`\gamma_k`$ normalizes $`\Gamma_H(Mq, \mathrm{diagKernel})`$.
* `lowerUnipotentAutXH` (the induced automorphism), its unitarity
  `xhHermitianPair_lowerUnipotent_unitary`, and `lowerUnipotentAutXH_fixes_jX`
  (it fixes the $`j`$-invariant, proved via the ratio $`j = E_4^3/\Delta`$).
* `diffEquiv_lowerUnipotentSlashCusp`: the $`\gamma_k`$-slash dictionary
  compatibility.

**`Modular/Interface/LowerUnipotentCocycle.lean`** (character arithmetic):

* `exists_lowerCocycle`: for $`q \mid M`$ and
  $`q \mid w - w' - w w' k (M/q)`$, the product
  $`t_{q,w}\,\gamma_k\,t_{q,w'}^{-1}`$ lies in $`\Gamma_0(M)`$ and has explicit
  lower-right entry $`1 - k(M/q)w'`$.
* `lowerCocycle_product_congruence`, `lowerCocycle_d_eq_inv`: the multiplier is
  $`(1 + w k (M/q))^{-1} \bmod M`$.
* `slash_lowerUnipotent_eq_of_hasNebentypus` and
  `slash_lowerCocycle_of_hasNebentypus`: on a form with nebentypus, the
  $`\gamma_k`$-slash is trivial and the cocycle slash relation is
  $`(F \mid t_{q,w}) \mid \gamma_k = \varepsilon(\gamma'_{11}) \cdot
  (F \mid t_{q,w'})`$.

**`Modular/Interface/CellPairing.lean`** (new generic cell-pair facts):

* `finrankAlong_algEquiv_eq_one` / `finrankAlong_algEquiv_eq_one_of_equiv`:
  an isomorphism of function fields has $`\mathrm{finrankAlong} = 1`$.
* `xhHermitianPair_pullbackAlongFirstKind_algEquiv`: every
  $`\mathbb{C}`$-automorphism of `XH M H` is unitary for `xhHermitianPair`.
* `xhHermitianPair_pullbackAlong_eq_finrankAlong`: a finite separable integral
  morphism scales `xhHermitianPair` by
  $`(\mathrm{finrankAlong}\ \mathbb{C}\ \varphi : \mathbb{C})`$.

### 1.4 Final weight-two norm identity — `Hecke/WeightTwoNormSqPow.lean`

This module assembles the cell-pair proof of the headline

```text
weightTwo_norm_sq_eq_of_qCoeff_mul_eq_of_not_factorsThrough
```

in namespace `ModularCurve.FullLevel`, with the analytic-surface wrapper
`CuspForm.weightTwo_norm_sq_eq_of_qCoeff_mul_eq_of_not_factorsThrough`:
for prime $`q \mid M`$, a nonzero weight-two $`\Gamma_1(M)`$-cusp form with
nebentypus $`\varepsilon`$ not factoring through $`M/q`$, and coefficient law
$`\mathrm{qCoeff}\ g\ (q n) = a\,\mathrm{qCoeff}\ g\ n`$, one gets
$`‖a‖^2 = q`$.

Key declarations:

* `tGLOmega`, `tGLPhi`, `tGLOmega_eq_of_dvd`, `tGLOmega_eq_pullback`,
  `tGLPhi_sub`: the translates $`\omega_u`$ on `FirstKind (XH (Mq, ker))`,
  their periodicity modulo $`q`$, and translation invariance of the pairing
  $`\langle \omega_u, \omega_v \rangle = \Phi(u - v)`$.
* Pairing additivity: `xhHermitianPair_add_right`, `xhHermitianPair_smul_right`,
  `xhHermitianPair_zero_left`, `xhHermitianPair_zero_right`,
  `xhHermitianPair_sum_left`, `xhHermitianPair_sum_right`.
* `exists_unit_of_not_factorsThrough`: from
  $`\neg\,\varepsilon.\mathrm{FactorsThrough}(M/q)`$ get a unit $`d_0 \bmod M`$
  with $`d_0 \equiv 1 \pmod{M/q}`$ and $`\varepsilon(d_0) \ne 1`$.
* `tGLPhi_recurrence`, `tGLPhi_recurrence_of_ne`: the recurrence
  $`\Phi(w) = \varepsilon(d_0)\Phi(w d_0)`$ for nonzero residues.
* The sum over nonzero residues vanishes by the bijection $`w \mapsto w d_0`$;
  comparing with the diagonal norm scaling $`q`$ and cancelling the nonzero
  $`\langle \eta_F, \eta_F \rangle`$ proves $`‖a‖^2 = q`$.
* `xhHermitianPair_diagSlashCusp_of_coe`,
  `xhHermitianPair_restrictToGammaH`, `diffEquiv_restrictToGammaH`,
  `restrictPullback`, `coe_restrictPullback`: restriction/diagonal dictionary
  compatibility, including the restriction norm scaling by $`q`$.

The proof uses no `Petersson`, `pair`, `Lam0`, or analytic continuation. It
consumes the algebraic translate sum from `ModularForms/HeckeTGL.lean`
(`CuspForm.HeckeTGL.sum_slash_tGL`, extracted from the analytic `NormSqPow`).

### 1.5 Full-level `X(N)` partial layer and obstruction lemmas

**`Modular/Interface/FullLevel.lean`** provides `XN N = FractionRing (LevelN.ring N)`,
`qExpXN N`, `xnHermitianPair N`, `deckHomXN N` with kernel
$`\Gamma(N) \sqcup \{\pm 1\}`$ (`deckHomXN_ker`) and fixed field $`\mathbb{C}(j)`$,
plus the injective differential-to-cusp-form direction `xnDiffToCusp`.

**`Modular/Interface/FullLevelPullback.lean`** lands:

* `fullLevelIncludeHom M N hMN : XH M ⊥ →ₐ[ℂ] XN N` and
  `qExpXN_fullLevelIncludeHom`, plus `fullLevelPullback` on first-kind
  differentials and its `q`-expansion compatibility
  (`qExpansionDiffAlong_fullLevelPullback`).
* `qExpansionDiffAlong_qExpXN_injective`.
* `fullLevelDiagSubgroup M q := conjGL (Gamma1 M) (heckeDiagMatrix q)`,
  `T_mem_fullLevelDiagSubgroup`,
  `gamma_le_fullLevelDiagSubgroup` ($`\Gamma(Mq^2) \le`$),
  `fullLevelDiagSubgroup_eq_inf` ($`= \Gamma_1(M) \cap \Gamma_0(Mq)`$),
  `qExpand_mem_qExpFunctionFieldC_Gamma1`,
  `fullLevelDiagBase`, `fullLevelDiagHom`,
  `qExpXN_fullLevelDiagHom`,
  `fullLevelDiagPullback`, and
  `qExpansionDiffAlong_fullLevelDiagPullback` /
  `qExpansionDiffAlong_fullLevelDiagPullback_cuspFormFirstKindEquiv`.
  The differential formula carries $`C(N) \cdot C(q)`$; the $`C(q)`$ is the
  Jacobian of $`q \mapsto q^q`$, not the covering degree (see §4).

**`Modular/Interface/FullLevelTGLObstruction.lean`** lands the sound
matrix/subgroup layer:

* `fullLevelDiagSubgroup_le_Gamma1`, `fullLevelDiagSubgroup_le_Gamma0`;
* `fullLevelDiagSubgroup_relIndex_Gamma1_of_dvd`:
  $`[\Gamma_1(M) : \Gamma_1(M) \cap \Gamma_0(Mq)] = q`$ for $`q \mid M`$;
* `fullLevelDiagSubgroup_one_two` and
  `fullLevelDiagSubgroup_one_two_index`: for $`M=1, q=2`$ the group is
  $`\Gamma_0(2)`$ of index $`3`$;
* `not_exists_mapGL_eq_tGL` (for $`q \nmid u`$, $`t_{q,u}`$ is not in the
  image of $`\mathrm{SL}_2(\mathbb{Z})`$), `tGL_eq_mapGL_T_zpow_of_dvd`
  (when $`q \mid u`$, $`t_{q,u} = T^{u/q} \in \Gamma_1(M)`$ acts trivially
  on the $`X_1(M)`$-image), and `not_exists_mapGL_eq_heckeDiagMatrix`
  ($`\mathrm{diag}(q)`$ has a determinant obstruction for $`q \gt 1`$):
  these are the deck-obstruction facts;
* `heckeDiagMatrix_inv_mul_T_zpow_mul_heckeDiagMatrix`,
  `heckeDiagMatrix_mul_T_zpow_mul_inv`;
* `gamma_le_conjGL_tGL`, `gamma_le_conjGL_tGL_inv`: the weaker full-level
  conjugations into $`\Gamma(M)`$.

### 1.6 Algebraic `tGL` translate sum and downstream use

**`ModularForms/HeckeTGL.lean`** (namespace `CuspForm.HeckeTGL`) defines
$`t_{q,u} = [[1, u/q], [0, 1]]`$ and proves its
basic algebra plus the `q`-expansion identity

```text
∑ u < q, (F ∣[k] tGL q u) = a * q ^ (2 - k) • (F ∣[k] heckeDiagMatrix q)
```

(`sum_slash_tGL`), assuming `qCoeff F (q * n) = a * qCoeff F n`. The proof is the
root-of-unity sum on the `q`-expansion; no analytic input.

**Downstream.** `Hecke/WeightTwoNormBounds.lean` uses the new package to prove the
strict weight-two eigenvalue bound $`‖a‖^2 \lt (p+1)^2`$ at good primes, and
`Hecke/WeightTwoSMO.lean` invokes the `CuspForm` wrapper of
`weightTwo_norm_sq_eq_of_qCoeff_mul_eq_of_not_factorsThrough` in the clean
weight-two strong-multiplicity-one stack.

## 2. Structural insight 1 — the true geometry behind `NormSqPow`

In the analytic proof, $`|a_q|^2 = q`$ looked like an intricate measure-theory
computation on ad-hoc auxiliary groups `Lam0(M, q)` and `Gamma(M)`. The algebraic
rebuild exposed a much simpler picture.

* **One curve, no exotic subgroups.** $`F`$,
  $`F \mid_2 \mathrm{diag}(q)`$, and every
  $`F \mid_2 t_{q,u}`$ ($`q \mid M`$) are forms on the single curve
  `XH (M * q) (diagKernel M q)`, identified with
  `XHTop M ⊥ (M * q)` by `xHTopEquivXH`. Its group is exactly
  $`\Gamma_1(M) \cap \Gamma_0(Mq)`$ (`fullLevelDiagSubgroup_eq_gammaH`,
  `fullLevelDiagSubgroup_eq_inf`).
* **$`\mathrm{diag}(q)`$ is the standard degeneracy $`\beta_q`$.**
  `diagPullback` is `xHTopEquivXH ∘ heckeBetaHBar`, with `q`-expansion
  $`q \mapsto q^q`$. So the norm scaling
  $`‖F \mid_2 \mathrm{diag}(q)‖^2 = q ‖F‖^2`$ is not an analytic
  change-of-variables quirk: it is the covering degree of
  `XH(Mq, ker) → X₁(M)` applied to `cellPair_pullbackAlong`
  (`xhHermitianPair_pullbackAlong_eq_finrankAlong`), and
  `finrankAlong_heckeBetaHBar` gives $`q`$ when $`q \mid M`$,
  $`q+1`$ when $`q \nmid M`$.
* **`tGL q u` and $`\gamma_k`$ are curve automorphisms.** Both normalize
  $`\Gamma_1(M) \cap \Gamma_0(Mq)`$ when $`q \mid M`$, so
  `normalizerEquivXH` turns them into genuine $`\mathbb{C}`$-automorphisms of
  `XH(Mq, ker)`; their pullbacks have `finrankAlong = 1`
  (`finrankAlong_algEquiv_eq_one_of_equiv`) and are automatically unitary for
  `xhHermitianPair`
  (`xhHermitianPair_pullbackAlongFirstKind_algEquiv`,
  `xhHermitianPair_tGL_unitary`, `xhHermitianPair_lowerUnipotent_unitary`).
* **The estimate reduces to three transparent inputs.** Covering degree
  ($`q`$ for the diagonal), unitary symmetry ($`t_{q,u}`$ and $`\gamma_k`$),
  and character orthogonality (the single unit $`d_0`$ from
  `exists_unit_of_not_factorsThrough`). The lower cocycle supplies the
  recurrence $`\Phi(w) = \varepsilon(d_0)\Phi(w d_0)`$; the sum over nonzero
  residues vanishes because $`w \mapsto w d_0`$ is a bijection.

## 3. Structural insight 2 — rational structure versus complex automorphisms

Attempting to push $`t_{q,u}`$ onto the full-level model exposed a boundary that
informal accounts often gloss over.

* **Rational `q`-expansion fields are fragile under `GL₂⁺(ℚ)`.** The translate
  $`\tau \mapsto \tau + u/q`$ multiplies the coefficient of $`q^m`$ by
  $`\zeta_q^{um}`$. This leaves the rational model
  `qExpFunctionFieldC ℚ (Γ₁(M))` for general $`u, q`$. The same arithmetic is
  visible in the full-level deck action: `T^a` acts on the width-`N`
  parameter by $`\zeta_N^{-a}`$, and on $`q_1 = q_N^N`$ by a power of
  $`\zeta_q`$; no deck element produces the required twist on $`q_1`$
  (rebuild-3 §6.9.2).
* **The complex ratio field is completely flexible.** Determinant factors of
  weight-$`k`$ slash cancel in weight-zero ratios of modular forms, and
  $`\mathbb{C}`$ contains every root of unity $`\zeta_q`$. Therefore
  `NormalizerRatio` works over
  $`\mathrm{qExpFunctionFieldC}\ \mathbb{C}\ \Gamma_H(N,H)`$ with no
  rational-slash or integrality hypothesis beyond the conjugation containment.
  Any positive-determinant $`\mathrm{GL}_2(\mathbb{R})`$-normalizer of
  $`\Gamma_H(N,H)`$ induces a $`\mathbb{C}`$-algebra endomorphism of `XH N H`
  (`normalizerHomXH`), and an automorphism when it normalizes in both
  directions (`normalizerEquivXH`); the latter is unitary for `cellPair`.
* **Consequence.** The complex `q`-expansion dictionary
  (`qL_slash_tGL`, together with the `qEuler`/`qTwist` compatibility used in
  its proof) is what makes `diffEquiv_tGLSlashCusp` possible. The rational model and the full-level deck group are not the right
  carriers for the `GL₂⁺(ℚ)` action; the `X_H` ratio field is.

## 4. Structural insight 3 — automorphisms, correspondences, and chain-rule scalars

The full-level audit cleanly separates three mechanisms that are easy to
conflate.

1. **True automorphisms.** `SL₂(ℤ)` deck automorphisms of `X(N)`
   (`deckHomXN`), and $`t_{q,u}`$ / $`\gamma_k`$ on
   `XH(Mq, ker)` (`tGLAutXH`, `lowerUnipotentAutXH`). They preserve the group
   under conjugation, have `finrankAlong = 1`, and act unitarily on
   first-kind differentials.
2. **Correspondences.** $`\mathrm{diag}(q)`$ on `X₁(M)` shrinks the group
   to `fullLevelDiagSubgroup M q = Γ₁(M) ∩ Γ₀(Mq)`, changes the curve, and
   scales `cellPair` by `finrankAlong`. That factor is $`q`$ when
   $`q \mid M`$ and $`q+1`$ when $`q \nmid M`$ (`finrankAlong_heckeBetaHBar`).
   The landed counterexample `M = 1, q = 2` has group $`\Gamma_0(2)`$ of index
   $`3`$ (`fullLevelDiagSubgroup_one_two_index`), matching $`q+1`$ and not
   $`q`$. The ratio of the diagonal degree to the inclusion degree is the
   relative index $`[\Gamma_1(M) : \Gamma_1(M) \cap \Gamma_0(Mq)] = q`$
   (`fullLevelDiagSubgroup_relIndex_Gamma1_of_dvd`) when $`q \mid M`$; it is
   not a universal constant.
3. **Differential chain-rule scalars.** The factor $`C(q)`$ in
   `qExpansionDiffAlong` comes from differentiating $`q \mapsto q^q`$
   (`qEuler_qExpand`), and matches the weight-two slash scalar in
   $`(F \mid_{[2]} \mathrm{diag}(q))(\tau) = q F(q\tau)`$. This is a
   separate mechanism from the covering degree in `cellPair`; in
   `diffEquiv_diagSlashCusp` the form-level $`C(q)`$ and the differential
   Jacobian match on the two sides rather than cancelling against
   `finrankAlong`. The earlier blueprint's analytic `C q`-normalization
   confusion is therefore resolved by keeping these three factors distinct.

## 5. Structural insight 4 — a general normalizer engine

Before this layer, symmetries on `XH` were built piecemeal: `diamondAutXH` for
diamonds, `FrickeAlgEquiv` for the Fricke matrix, and separate arguments for
`tGL`/`γ_k`. `NormalizerRatio` (`normalizerHomXH` / `normalizerEquivXH`)
replaces the argument pattern for **any** positive-determinant
$`\mathrm{GL}_2(\mathbb{R})`$-normalizer of $`\Gamma_H(N,H)`$:

* the slash action is `modularFormSlashNormalizer`;
* the function-field map is the weight-zero ratio pullback, independent of the
  weight and of determinant scalars;
* the dictionary compatibility is proved once via
  `coe_normalizerEquivXH_apply_eq_of_qL_slash` and then instantiated for
  `tGL`, `γ_k`, or any future normalizer;
* on first-kind differentials, automorphisms are unitary by
  `xhHermitianPair_pullbackAlongFirstKind_algEquiv`, and finite correspondences
  scale by `finrankAlong`.

This is the geometric core of the Shimura/adelic picture: the $`\mathrm{GL}_2(\mathbb{Q})`$
action on modular curves is assembled from finite-level normalizer maps and
degeneracy correspondences, and the engine packages exactly the normalizer maps.
The actual $`\mathrm{GL}_2(\mathbb{A}_f)`$ tower action itself is not
formalized here, and the old specialized APIs (`diamondAutXH`, `FrickeAlgEquiv`)
were left in place rather than rewired. A proper-divisor Atkin–Lehner `W_Q`
instance on the engine is a natural future use, not a current asset.

## 6. Formalization boundary — what is *not* in the tree

1. **No full-level dictionary** `CuspForm (Γ N) 2 ≃ₗ[ℂ] FirstKind (XN N)`.
   `FullLevel.lean` has only the injection `xnDiffToCusp`; the reverse direction
   is missing (rebuild-3 §6.7). The working proof deliberately avoids it.
2. **No full-level `tGL q u` field map.** On `XN N` the rational twist
   obstruction and the deck-group analysis remain (`FullLevelTGLObstruction`).
   The `X_H` route supplies the needed map instead.
3. **No exact `finrankAlong` for `fullLevelIncludeHom` or
   `fullLevelDiagHom`.** Only subgroup-index consequences such as
   `fullLevelDiagSubgroup_relIndex_Gamma1_of_dvd` and the $`M=1,q=2`$ index
   counterexample are landed.
4. **No character orthogonality on full-level `XN N`.** The worked
   orthogonality step lives on `FirstKind (XH(Mq, ker))` in
   `WeightTwoNormSqPow.lean`.
5. **No compatibility of `deckHomXN`/diamond actions with**
   `fullLevelPullback`, and no general normalizer slash on `XN N`.
6. **No all-weights dictionary of normalizer actions.** The engine is defined
   for modular forms of any integral weight on `X_H`, and the dictionary
   compatibilities are written for weight two (`diffEquiv_*` for weight-2
   forms). General-weight dictionary compatibility is not packaged.
7. **No replacement of `diamondAutXH`/`FrickeAlgEquiv` by the general engine**
   and no proper-divisor Atkin–Lehner `W_Q` automorphism on it.

## 7. Why weight-one Petersson still serves all weights

The clean weight-two stack no longer needs the analytic `NormSqPow`, but the
weight-one target still needs the analytic Petersson pairing. Rebuild-3 §6.19
records the reason: at weight one there is no algebraic `Sym^{k-2}` Betti
pairing, and multiplication by a weight-one form (`Route B`) fails Hecke
adjointness and the $`q`$-scaling laws. The analytic
`ModularForms/Analytic/Petersson*` stack therefore stays live, and it already
serves all weights.

Two consequences for this note:

* **The `GL₂⁺(ℚ)` layer is not required to reach the weight-one endpoint.**
  Keeping `NormSqPow` on `Petersson*` would have been cheaper for that single
  leaf.
* **The layer is still worth keeping as theory.** It gives the weight-two
  `NormSqPow` a proof whose ingredients are covering degree, unitary
  automorphisms, and character orthogonality; it makes the `GL₂⁺(ℚ)` geometry
  of the `X_H` tower explicit; and it consolidates the normalizer machinery
  for other weight-two and modular-curve work. The discipline is the payoff,
  not the retirement of a Petersson lemma.

## 8. Verification and declaration index

Earlier sessions verified direct elaboration and builds of the new modules as
recorded in rebuild-3 §§6.8–6.14 (specifically the direct `lake env lean` and
`lake build -q` checks for `FullLevelPullback`, `FullLevelTGLObstruction`,
`GammaHDiagKernel`, `GammaHNormalizer`, `GammaHTGLDictionary`,
`GammaHDiagDictionary`, `GammaHLowerUnipotent`, `LowerUnipotentCocycle`, and
`Hecke/WeightTwoNormSqPow`). This note adds no Lean declarations and makes no
new build claim.

**Primary files**

| file | role |
|---|---|
| `Modular/Interface/FullLevel.lean` | full-level `X(N)` interface (partial) |
| `Modular/Interface/FullLevelPullback.lean` | inclusion/diagonal full-level maps and `q`-expansion compatibility |
| `Modular/Interface/FullLevelTGLObstruction.lean` | deck/determinant obstructions and diagonal subgroup indices |
| `Modular/Interface/GammaHDiagKernel.lean` | `diagKernel`, `Γ_H(Mq, ker)` curve identification, slash forms |
| `Modular/Interface/GammaHNormalizer.lean` | `NormalizerRatio`, `normalizerHomXH`, `normalizerEquivXH`, `tGLAutXH` |
| `Modular/Interface/GammaHTGLDictionary.lean` | `tGL` `q`-expansion twist and dictionary compatibility |
| `Modular/Interface/GammaHDiagDictionary.lean` | diagonal pullback and norm scaling by `q` |
| `Modular/Interface/GammaHLowerUnipotent.lean` | `γ_k` automorphism, dictionary compatibility, unitarity |
| `Modular/Interface/LowerUnipotentCocycle.lean` | lower cocycle arithmetic and nebentypus slash relation |
| `Modular/Interface/CellPairing.lean` | automorphism unitarity and finite-pullback degree scaling |
| `ModularForms/HeckeTGL.lean` | algebraic `tGL` translate-sum identity |
| `Hecke/WeightTwoNormSqPow.lean` | cell-pair weight-two `NormSqPow` headline |
| `Hecke/WeightTwoNormBounds.lean` | strict weight-two eigenvalue bound using the package |
| `Hecke/WeightTwoSMO.lean` | clean weight-two strong multiplicity one consumer |

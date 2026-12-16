# How HOL Light Fermat closes the modular Abel–Jacobi / Deligne–Serre route

**Status: research note. Read-only survey of the HOL Light Fermat proof at commit
`c44f3106b58b270b3ce4e68f5df5a6f3082aa85a`.** The target is the HOL Light / simple-type-theory
FLT refactor. All HOL links below are pinned to that commit. Port-side links are relative links
to tracked files only.

**Terminology.** Deligne–Serre here means **weight-one modularity lifting** in the
Langlands–Tunnell route, not level lowering. Ribet level lowering is a separate track. The
port's `817` is
`ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`
and its current modular mouth is
[`AbelJacobiMap.lean`](../../FLTForHuman/ModularCurve/Period/AbelJacobiMap.lean); the port-side
state of that row and its `(C₀)`/`(C₁)` split is recorded in
[PLAN-consumers-clearance.md](PLAN-consumers-clearance.md),
[TOPIC-modular-period-bridge.md](TOPIC-modular-period-bridge.md),
[PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md),
[TOPIC-modular-period-comparison.md](TOPIC-modular-period-comparison.md), and
[PLAN-consumers.md](../aj/PLAN-consumers.md).

**Short answer.** HOL does **not** prove a Hecke-equivariant Abel–Jacobi isomorphism at general
`X_H`, and it does **not** compare the geometric period lattice of `X_H(C)` with the cusp-form
period lattice. It avoids both by using the modular-side Abel–Jacobi theorem only on `X_1(M)`
(where it is the generic complex-curve theorem), and by using a cusp-form period lattice plus
a p-power isogeny to the Tate module of `J_0(N)` for Ribet level lowering. The analytic input
for weight-two eigenforms is supplied by the period functionals `eperiod` and the
Eichler–Shimura period realization, not by a Riemann bilinear relation. The general `X_H`
uniformization of the port's `817` is not part of HOL's proof of Deligne–Serre or level
lowering.

## 1. Where the modular-side Abel–Jacobi map is actually used

HOL's modular Abel–Jacobi work is split into two different objects. They should not be read as
one map `Pic⁰(X_H) ≅ Dual(SH)/ΛH`.

### 1.1 The geometric complex curve `X_1(M)`

The full Abel–Jacobi theorem is applied to the function field of `X_1(M)` over C:

* `FLT/mg_lat_xone.ml` (371 lines):
  [mg_lat_xone.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_lat_xone.ml).
  `X1_COMPLEX_FUNCTION_FIELD_CURVE` proves the X_1(M) function field over C satisfies the
  generic curve hypotheses. `X1_COMPLEX_PIC0_REAL_TORUS` then applies the generic torus
  theorem.
* `FLT/mg_lat_module.ml` (643 lines):
  [mg_lat_module.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_lat_module.ml).
  `JONE_COMPLEX_HECKE_REAL_TORUS`: `J_1(M)(C)` as a real torus on which the Hecke algebra acts
  by integer matrices.
* `FLT/mg_lat_hecke.ml` and `FLT/mg_lat_diamond.ml`: Hecke and diamond correspondences act on
  the torus, with complex matrices on regular differentials and integer matrices on the period
  lattice (`X1_COMPLEX_HECKE_INTEGER_MATRIX`, `X1_COMPLEX_DIAMOND_INTEGER_MATRIX`). The engine
  is the generic correspondence theorem `CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX` in
  `FLT/curvecorrabel.ml` (7,483 lines):
  [curvecorrabel.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curvecorrabel.ml).
* `FLT/mg_lat_compare.ml` (919 lines):
  [mg_lat_compare.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_lat_compare.ml).
  `JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT`: an injective Hecke-equivariant map from `J_1`
  over an algebraic closure of Q into `J_1` over C, onto the torsion, via constant-field
  extension and conorm.
* `FLT/mg_lat_rank.ml` (874 lines):
  [mg_lat_rank.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_lat_rank.ml).
  `RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL`: the rational Tate module of `J_1(M)` has
  rank two over its rational Hecke algebra. The proof uses the complex torus, the torsion count
  `X1_COMPLEX_PIC0_TORSION_SIZE`, and the real/cyclic Hecke matrices on regular differentials
  (`REGULAR_DIFFERENTIALS_X1_HECKE_MATRICES_REAL`,
  `REGULAR_DIFFERENTIALS_X1_FIRST_COEFFICIENT_CYCLIC`).

What this identifies is the **complex Picard group of the specific curve `X_1(M)`** as a real
torus with a Hecke action, plus its arithmetic comparison with `J_1` over Qbar. HOL also has
the q-expansion dictionary identifying regular differentials of `X_1(M)` over C with
weight-two cusp forms on Gamma_1(M):

* `FLT/mg_tie_diffcusp.ml` (475 lines):
  [mg_tie_diffcusp.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_tie_diffcusp.ml).
  `REGULAR_DIFFERENTIALS_X1_COMPLEX_CUSP_FORMS`.
* `FLT/mg_tie_matrices.ml` (406 lines):
  [mg_tie_matrices.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_tie_matrices.ml).
  `X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE`: from a real basis of regular differentials it
  constructs cusp forms with the corresponding q-expansions and ties the period-lattice rows
  to the Hecke matrices on those forms.

This is the closest HOL analogue of the port's modular uniformization, but it is at `X_1(M)`,
not at general `X_H`, and it is a torus presentation rather than the port's
`Pic⁰(X_H) ≅ Dual(SH)/ΛH` statement.

### 1.2 No general `X_H` period or Abel–Jacobi theorem

General `X_H(M)` is `Gamma_H(M)` with H a subgroup of the units modulo M. HOL has:

* `FLT/mf_levelhgauss.ml` (36 lines):
  [mf_levelhgauss.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_levelhgauss.ml).
  `xh_function_field_c` and `xh_function_field`.
* `FLT/xhoperators.ml` (381 lines):
  [xhoperators.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/xhoperators.ml).
  `jacobian_xh_c`, the degree-zero Picard group of the `X_H` function field, plus Tate and
  diamond operators.
* `FLT/xhhecke.ml`, `FLT/mg_ops_inputs_h.ml`, `FLT/mg_genus_qexp_gamma0.ml`: Hecke and diamond
  correspondences and the genus formula for `X_H`.

No period lattice or Abel–Jacobi map for general `X_H` was found. The function-field users of
`xh_function_field_c` are the modularity-lifting and reduction files, not the weight-one
Deligne–Serre files. In particular, no `xh_function_field` or `jacobian_xh_c` occurrence was
found in the `mg_s_*`, `rds_*`, `ds*` or `lt*` weight-one files.

The general `X_H` Jacobian is also not where HOL compares period lattices. `xhoperators.ml`
defines `jacobian_xh_c` for arbitrary H, and `mg_bridge_field_l.ml` identifies the H = units
case with `jzero_c` (`CB1_XH_UNITS_C`), but there is no A–J or period-lattice theorem for
general H.

### 1.3 Does HOL ever compare the geometric `X_H(C)` period lattice with the cusp-form one?

No. The available evidence is:

1. No HOL file mentions both `curve_period_lattice` and `gamma0_period_lattice` (checked by
   intersecting the grep hit lists). The generic curve period lattice is in
   `FLT/curveperiods.ml` (9,069 lines), and the cusp-form period lattice is defined in
   `FLT/cohperiodlattice.ml` (586 lines). They meet only through `mg_jzero_period_isogeny.ml`
   and the `J_0` Tate module, not through an equality.
2. The `J_0` comparison is **not** with the geometric period lattice of `X_0(C)`. It is
   `JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY` in `FLT/mg_jzero_period_isogeny.ml` (2,701
   lines):
   [mg_jzero_period_isogeny.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_jzero_period_isogeny.ml).
   For `J_0(N)` over an algebraic closure of Q and a prime p, it gives an injective
   Hecke-equivariant map from the p-adic Tate module of `J_0(N)` to
   `Z_p ⊗ gamma0_period_lattice_group N`, whose cokernel is killed by `p^m`. This is a
   p-power isogeny, not an equality, and the target is the cusp-form period lattice
   (`eperiod` at Gamma_0(N)), not `curve_period_lattice` of `X_0(C)`.
3. Ribet's use of this comparison is entirely in this weaker form. `FLT/mg_jzero_period_exchange.ml`
   (1,887 lines) derives `JZERO_TORSION_KILLER_LATTICE_DECOMPOSITION`: if `a + i = 1`, `a`
   kills the p-torsion of `J_0(M)`, and `i` is in the maximal ideal, then every element of the
   period lattice is `p v + i w` with `v, w` in the lattice. `FLT/mg_rb_real.ml` (499 lines)
   then uses this and `GAMMA0_PERIOD_LATTICE_MAXIMAL_IDEAL_PRODUCT` (in `FLT/mg_rb_jzero.ml`,
   554 lines) to prove that a suitable Hecke ideal has nontrivial torsion in `J_0(M)`, giving
   `MG_RB_REAL`. No `curve_period_lattice` occurs there.

Thus the geometric period lattice of `X_H(C)` is never compared with the cusp-form period
lattice. The generic Abel–Jacobi theorem is used at `X_1`, and a cusp-form period-lattice /
Tate-module isogeny is used at `X_0`. The general `X_H` comparison is absent, and the proof
does not need it.

### 1.4 Dependency chains

**Deligne–Serre / Langlands–Tunnell, weight-one side.** The weight-one form itself is produced
by the trace-formula and theta-series route (`lt*` and `cbd_*`); the Deligne–Serre weight-two
comparison enters through the residual representation:

```text
MG_S_LT_WT1                      FLT/mg_s_ltjoin.ml:875
  <- LTWF_FORM_PAIR_PINNED       FLT/mg_s_ltjoin.ml:774
  <- LT_PINNING_OF_WEIGHT_ONE_FORM  FLT/mg_s_ltjoin.ml:609
  <- LTWF_G3_RESIDUAL            FLT/mg_s_ltjoin.ml:492
  <- LT_RESIDUAL_DS_OF_EIGENFORM_GALOIS_REP  FLT/rds_ltresidual.ml
  <- DS_RESIDUAL_REP_OF_WEIGHT_TWO_EIGENFORM  FLT/rds_residual.ml
  <- JONE_EIGENFORM_GALOIS_REP   FLT/mg_top_g1.ml:97
  <- FLT/mg_top_rep.ml
  <- RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL  FLT/mg_lat_rank.ml:706
  <- JONE_COMPLEX_HECKE_REAL_TORUS  FLT/mg_lat_module.ml:402
  <- X1_COMPLEX_PIC0_REAL_TORUS   FLT/mg_lat_xone.ml:219
  <- generic complex-curve Abel–Jacobi
     (CURVE_PIC0_REAL_TORUS, CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT,
      CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL, ...)
```

`MG_S_LT_WT1` is then used in `MGSL_NEWFORM_DATA` and `MG_S_LT_DATA`. `MG_S_DS_TAME_NEW`
(`FLT/mg_s_ltjoin.ml:373`) uses the Deligne–Serre Euler-factor/tame-level theorem
`DS_EULER_FACTOR_TAME_LEVEL_LIFT48` in `FLT/dstamelevel.ml` (4,548 lines), which lives on the
L-series/Artin side, not on the curve Abel–Jacobi side. The step-6 rationality theorem
`MG_S_PROP_C` in `FLT/mg_s_rational.ml` (3,376 lines) uses `eperiod` and the Eichler–Shimura
period realization, discussed in §3.

**Ribet level lowering.** The chain at the level-lowering end is:

```text
MG_H_RIBET                       FLT/mg_ribet_join.ml:299
  <- ML_LL_Q                     FLT/ml_q_llq.ml:433
  <- MG_SPF                      FLT/mg_g8_close.ml:961
       <- MG_RB_REAL             FLT/mg_rb_real.ml:426
       <- JZERO_TORSION_KILLER_LATTICE_DECOMPOSITION  FLT/mg_jzero_period_exchange.ml:1739
       <- JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY    FLT/mg_jzero_period_isogeny.ml:1412
       <- gamma0_period_lattice_group / gamma0_period_lattice_hecke_end
          (FLT/cohperiodlattice.ml, FLT/modcurve_periodlatticefree.ml,
           FLT/mg_period_lattice_hecke.ml)
```

`MG_RIBET_MAIN` uses both the descent at q (`ML_LL_Q`) and the step at p (`MG_SPF`); the
indented branch is the `J_0`/period-lattice support branch behind `MG_SPF` and `MG_RB_REAL`.

The algebraic `J_0` side also uses `jzero` (`FLT/jzerohecke.ml`), the Hecke module and
faithfulness facts (`FLT/mg_jzero_heckehom.ml`, `FLT/mg_jzero_heckefaith.ml`), and
`GAMMA0_PERIOD_LATTICE_MAXIMAL_IDEAL_PRODUCT`. The `J_1` rank-two theorem enters `J_0` through
the descent/rank arguments (`FLT/mg_jzero_ranktwo.ml`), but the level-lowering support step
itself uses the `J_0` Tate module and the cusp-form period lattice in the p-power-isogeny form.
No general `X_H` uniformization occurs.

## 2. What replaces the port's `817` at general `X_H`

HOL does not have the port's theorem. It replaces it with a collection of Hecke-algebra,
q-expansion, Hecke-module and Tate-module statements at `X_0`/`X_1`, and with no A–J statement
at general `X_H`.

### 2.1 At `X_1`: the A–J theorem is used only to get the rank-two Tate module

The `X_1` route is:

* `CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX` turns Hecke and diamond correspondences into
  complex matrices on regular differentials and integer matrices on the period lattice.
* `X1_COMPLEX_HECKE_INTEGER_MATRIX` and `X1_COMPLEX_DIAMOND_INTEGER_MATRIX` are the resulting
  integer matrices.
* `JONE_COMPLEX_HECKE_REAL_TORUS` packages them as a representation of the Hecke algebra on the
  real torus.
* `JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT` transports the construction to `J_1` over Qbar.
* `RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL` gives the rank-two basis over the rational
  Hecke algebra.
* `JONE_EIGENFORM_GALOIS_REP` then produces the p-adic Galois representation of a weight-two
  eigenform; this is what the Deligne–Serre residual-representation argument and the
  Langlands–Tunnell pinning use.

HOL never needs the stronger statement that `Pic⁰(X_H)` is a quotient of the cusp-form dual
by the period lattice. It needs a rank-one/rank-two module basis over the Hecke algebra and
the Hecke action on the Tate module. At `X_1`, the geometric A–J theorem supplies the torus and
the correspondence theorem supplies the Hecke matrices; neither the port's `(C₀)`/`(C₁)`
converse Abel at `X_H` nor the full `817` quotient appears.

### 2.2 At `X_0`: a cusp-form period lattice, not a geometric period lattice

For `J_0(N)`, HOL uses:

* the algebraic Jacobian `jzero` as the degree-zero divisor class group of the q-expansion
  function field (`FLT/jzerohecke.ml`, 347 lines);
* the cusp-form period lattice `gamma0_period_lattice` as a Z-module with a faithful Hecke
  action (`FLT/cohperiodlattice.ml`, `FLT/mg_period_lattice_hecke.ml`, 427 lines);
* the p-power isogeny `JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY` between the Tate module of
  `J_0(N)` and `Z_p ⊗ gamma0_period_lattice_group N`;
* the resulting torsion-killer decomposition and the maximal-ideal product theorem.

The Hecke equivariance here is not an equivariance of an A–J isomorphism. It is the statement
that the p-power isogeny carries the Hecke action `tate_hecke_rep ... t` to the action
`gamma0_period_lattice_hecke_end N (gamma0_hecke_proj N t)` on the cusp-form period lattice
(the last clause of `JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY`), together with the Hecke
faithfulness and maximal-ideal statements for `J_0`.

### 2.3 At general `X_H`

`xh_function_field_c`, `jacobian_xh_c`, `xhhecke.ml` and `mg_ops_inputs_h.ml` provide the
function field, Pic⁰, and Hecke/diamond/Tate actions for general H. The modularity-lifting and
reduction files use these algebraic Hecke-module and Tate-module facts. They do not use a
period lattice or an A–J map at general `X_H`. The general `X_H` theory that the port's `817`
states is not a theorem of HOL and is not a prerequisite of HOL's Deligne–Serre or level-lowering
proofs.

### 2.4 How HOL formulates the Hecke equivariance it actually needs

The equivariance is spread over several concrete statements rather than one `HeckeEquivariant`
A–J map:

* on `X_1`: `X1_COMPLEX_HECKE_INTEGER_MATRIX` and `X1_COMPLEX_DIAMOND_INTEGER_MATRIX` give
  the commutation of Hecke/diamond correspondences with the A–J torus; `JONE_COMPLEX_HECKE_REAL_TORUS`
  packages the action; `JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT` makes the comparison with
  `J_1` over Qbar Hecke-equivariant;
* on `X_0`: `JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT` and the `J_2`/`J_1` descent facts
  feed `JZERO_RATIONAL_TATE_MODULE_HECKE_MODULE` and the rank-two theorem
  `RATIONAL_TATE_MODULE_JZERO_RANK_TWO_NONTRIVIAL`;
* the cusp-form period lattice itself is a Hecke module
  (`gamma0_period_lattice_group`, `gamma0_period_lattice_hecke_end`, faithfulness
  `GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO`);
* the comparison to the Tate module is Hecke-equivariant as a p-power isogeny, not as an A–J
  isomorphism `Pic⁰ ≅ Dual/Λ`;
* for general `X_H`, the Hecke/diamond actions are defined on `jacobian_xh_c` and on the Tate
  module, with no period-lattice counterpart.

This is exactly the sense in which HOL replaces the port's `817` by "Hecke algebra / q-expansion
/ Hecke-module statements and a p-power-isogeny to the Tate module".

## 3. Analytic and period input without Riemann bilinear relations

HOL has no Riemann bilinear relation in the complex-analytic A–J sense. It uses several
different analytic inputs, none of which is the port's missing Petersson/Riemann-bilinear block.

### 3.1 The cusp-form period lattice

* `FLT/mf_periods.ml` (491 lines):
  [mf_periods.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_periods.ml).
  `cprim` and `eperiod`; `EPERIOD_PRIMITIVE`, `EPERIOD_HECKE`, `EPERIOD_UOP`.
* `FLT/cohperiodlattice.ml` (586 lines):
  [cohperiodlattice.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/cohperiodlattice.ml).
  `gamma0_period_lattice N`, the Z-span of `eperiod f A` at Gamma_0(N), and its Hecke
  stability.
* `FLT/modcurve_periodbasis.ml` (1,502 lines): a Z-basis of the Gamma_0(N) period lattice that
  is an R-basis of the complex-linear functionals on weight-two cusp forms.
* `FLT/modcurve_periodlatticefree.ml` (2,757 lines): the period lattice is rank two over the
  Hecke algebra up to a nonzero multiple (`GAMMA0_PERIOD_LATTICE_HECKE_PAIR_EXISTS`).
* `FLT/mg_period_lattice_hecke.ml` (427 lines): the Hecke action is faithful
  (`GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO`).

These are linear algebra, dimensions, and Hecke module facts. No Petersson pairing or Riemann
bilinear identity is used to prove them.

### 3.2 Eichler–Shimura period realization

The key analytic fact for the Deligne–Serre step-6 rationality is not the port's `petersson`
pairing. It is the Eichler–Shimura realization of parabolic homomorphisms by periods:

* `FLT/mf_esinj.ml` (1,076 lines):
  [mf_esinj.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_esinj.ml).
  `EPERIOD_PARABOLIC_HOM`, `EICHLER_SHIMURA_INJECTIVE`, and the dimension bound.
* `FLT/mf_parlattice.ml` (1,134 lines):
  [mf_parlattice.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_parlattice.ml).
  `GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA`: under the genus lower bound
  `gamma0_genus_formula_le_dim_s2`, every parabolic homomorphism `Gamma_0(N) -> C` is
  `A |-> eperiod f A + conj(eperiod g A)` for cusp forms `f, g` of weight two.
  `GAMMA0_EICHLER_SHIMURA_PERIODS_BASIS` gives the corresponding basis.
* `FLT/mg_s_rational.ml` (3,376 lines) uses this theorem at line 250 and
  `EICHLER_SHIMURA_INJECTIVE` at line 285 to prove `MG_S_PROP_C`, rationality of the type
  character. `FLT/mg_s_class.ml` and `FLT/mg_s_defs.ml` similarly use `eperiod` directly.

The proof of `GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA` uses the maximum modulus principle and the
dimension count, not a Riemann bilinear relation. This is the HOL analogue of the port's
already-delivered real period realization `exists_cuspForm_re_period_eq` in
[`PeterssonPeriodPairing.lean`](../../FLTForHuman/ModularForms/EichlerShimura/PeterssonPeriodPairing.lean);
the missing port-side block is the Petersson/period pairing identity, not this realization.

### 3.3 Generic Abel–Jacobi without Riemann bilinear relations

The generic complex-curve Abel–Jacobi theorem does not use Riemann bilinear relations either.
HOL proves the converse of Abel by constructing the local inverse of the A–J map:

* `FLT/curveabelinverse.ml` (2,273 lines) constructs `CURVE_ABEL_POLYDISC` and
  `CURVE_SIMPLE_ZEROS_MOVE` by the local inverse function theorem;
* `FLT/curveabeladditive.ml` (3,097 lines) extends the local inverse to a homomorphism
  `C^n -> Pic⁰`, `CURVE_ABEL_INVERSE`;
* `FLT/curveabelperiods.ml` (1,554 lines) proves `CURVE_ABEL_INVERSE_KERNEL`,
  `CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL` (the converse of Abel) and
  `CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT`.

No dissection into cells and no Riemann bilinear relation are used. `doc/ABSENT.tsv` row A25
records that the cell-dissection files (`FLT/curveabeldissect.ml`, `FLT/curvecellperiods.ml`)
named in comments are absent from this clone. The proof is by the polydisc/local-inverse route.

### 3.4 The Manin pairing is not a Riemann bilinear relation here

`FLT/manin_form.ml` (4,548 lines) and `FLT/manin_pairing.ml` (4,013 lines) prove a bilinear,
antisymmetric, unimodular intersection form on parabolic homomorphisms via Manin symbols;
`ML_MANIN_FORM` is the packaged form. It is used in modularity lifting through
`FLT/ml_aut_pairing.ml` (4,590 lines), for the pairing on parabolic homomorphisms of
Gamma_0(M) and its Hecke/Fricke adjointness.

It is **not** connected to `eperiod`, `gamma0_period_lattice`, or the generic curve period
lattice: no occurrence of `eperiod` or `gamma0_period_lattice` was found in the Manin files.
It is a modular-symbols pairing, not the analytic Riemann bilinear identity, and it is not on
the route to the port's `(C₁)`. The port's missing `petersson_mem_periodLatticeOf_iff` block is
a different analytic identity.

## 4. Lessons for the port's `817` / `(C₁)`

### 4.1 What the current Lean tree already has

* The modular mouth is in the tree:
  [`AbelJacobiMap.lean`](../../FLTForHuman/ModularCurve/Period/AbelJacobiMap.lean) proves
  `exists_abelJacobi_bijective` from `hC0` and `hC1`, with the Hecke divisor row
  `exists_mapDomain_heckeDivHBar`. `(C₀)` is in
  [`CriterionC0XH.lean`](../../FLTForHuman/ModularCurve/Period/CriterionC0XH.lean).
  The full `817` statement and `(C₁)`
  (`isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`) are now closed in the tree module
  [`ModularUniformization.lean`](../../FLTForHuman/ModularCurve/Period/ModularUniformization.lean),
  formerly isolated in `Reserve/AbelJacobi/`.
* General curve Abel–Jacobi (side B) is delivered, including the converse and period lattice.
  `ModularCurve/TateModuleFiniteness.lean` proves finite/free Tate modules for `J_H` and `J_1`
  using the generic torsion count, and
  [`PeriodLatticeBasis.lean`](../../FLTForHuman/ModularCurve/Period/PeriodLatticeBasis.lean)
  and [`CuspHeckeRep.lean`](../../FLTForHuman/ModularCurve/Period/CuspHeckeRep.lean) provide
  the modular period lattice basis/rank and its Hecke module structure.
* The real period realization analogue of HOL's Eichler–Shimura theorem is delivered in
  [`PeterssonPeriodPairing.lean`](../../FLTForHuman/ModularForms/EichlerShimura/PeterssonPeriodPairing.lean):
  `exists_cuspForm_re_period_eq` and `period_mul_and_parabolic`.
* The missing block named by the port is the Petersson/Riemann-bilinear pairing block
  (`bilRe`, the tiled fundamental-set boundary identity, the period/parabolic-hom realization
  by edge integrals, and the `exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf`
  transport at `Γ_H`), measured in
  [PLAN-consumers-clearance.md](PLAN-consumers-clearance.md) §5b as roughly 1,100–1,600 port
  lines for the `.mp` direction, not currently in the tree.
* The port has only **definitions** of the HOL rank-two predicates:
  [`X1/HeckeModule.lean`](../../FLTForHuman/ModularCurve/X1/HeckeModule.lean) defines
  `RationalRankTwoNebentypus` and
  [`X1/JZeroTateModule.lean`](../../FLTForHuman/ModularCurve/X1/JZeroTateModule.lean) defines
  `RationalRankTwoCyclotomic`. No theorem in the tree proves them.
  [`ModularCurve/TateModule/EichlerShimura.lean`](../../FLTForHuman/ModularCurve/TateModule/EichlerShimura.lean)
  contains the Hecke-torsion and Galois-representation data structures, including a
  `MultiplicityOneData` field `finrank_two`, but not the rank-two theorem itself.

### 4.2 The HOL alternative, as an architecture

Following HOL would mean not proving the general `X_H` uniformization `817` and not proving the
missing `X_H` Riemann bilinear block. Instead:

1. **For weight-two Galois representations of eigenforms**, specialize to `X_1(M)` (the port
   already has `JOne`, `JOne` function field, Hecke/diamond operators and the X_1 regular-
   differential/cusp-form dictionary in tensor form). Prove the complex `X_1` torus/Hecke
   matrix theorem and then the rank-two Tate module over the rational Hecke algebra, and derive
   the Galois representation of an eigenform. This mirrors HOL's `mg_lat_xone`,
   `mg_lat_module`, `mg_lat_rank`, `mg_top_g1`.
2. **For level lowering and the Deligne–Serre congruence**, use the algebraic `J_0` over Qbar
   with its Hecke module, the cusp-form period lattice at Gamma_0(N) as a Hecke module, and a
   p-power isogeny between the Tate module and the period-lattice base change. This mirrors
   HOL's `mg_jzero_period_isogeny`, `mg_jzero_period_exchange`, `mg_rb_real`. The arithmetic
   input for the support argument is the maximal-ideal product/faithfulness of the period
   lattice, not a general curve period comparison.
3. **For step-6 rationality and the type character**, use the already-delivered Eichler–Shimura
   period realization `exists_cuspForm_re_period_eq` and the parabolic-hom basis, not the
   missing Petersson/RBR pairing.
4. **For general `X_H`**, keep only the algebraic function-field, Jacobian, Hecke/diamond and
   Tate-module theory used by modularity lifting; do not build a period lattice or A–J map
   there.

This is precisely the pattern the HOL proof uses: the modular A–J theorem is needed only at
`X_1`, and at `X_0` only in the p-power-isogeny/hecke-module form. It is not a claim that the
current Lean tree already has these `X_1`/`X_0` theorems.

### 4.3 Availability in the current Lean tree

The HOL route is **not currently available as a drop-in**. New material would be needed:

* a complex-curve/Abel–Jacobi presentation of `X_1(M)` with a basis of regular differentials
  and Hecke/diamond correspondence matrices (the generic B-side A–J exists, but the X_1
  specialization and the Hecke-equivariant comparison at `X_1` are not in the tree);
* the `X_1` differential–cusp-form dictionary over C (the existing
  `ModularCurve/X1/RegularDifferentialsCuspForm.lean` is a tensor-form statement over Qbar and
  does not give the complex period-lattice comparison);
* the rank-two Tate module theorem for `J_1` over its rational Hecke algebra and the
  subsequent Galois representation of an eigenform (only the predicates and data structures
  are present);
* the `J_0` p-power isogeny to the cusp-form period lattice, the torsion-killer lattice
  decomposition, and the `MG_RB_REAL`-style support argument used in Ribet;
* the port's `X_0`/`X_1` counterparts of the HOL `mg_jzero_heckehom`/`mg_jzero_heckefaith`
  Hecke-module faithfulness statements if the level-lowering route is to be followed.

What is available now is the generic curve Abel–Jacobi side and the period-realization half of
the modular analytic input. The missing `(C₁)` at general `X_H` is a real obligation only for
the port's chosen general-`X_H` architecture. HOL's architecture suggests that the `817` row
can be bypassed for the Deligne–Serre and level-lowering consumers by moving the weight-two
Galois-representation work to `X_1` and the level-lowering work to `X_0`, at the cost of
porting the `X_1`/`X_0` specializations and the Hecke/Tate isogeny machinery.

## 5. Uncertainties and scope

1. **"Deligne–Serre" means weight-one modularity lifting here**, not Ribet level lowering.
   HOL's Deligne–Serre files and its Ribet files are separate; the weight-one route uses
   weight-two Galois representations, while level lowering uses `J_0` and the p-power
   isogeny to the period lattice.
2. **"X_H" in HOL is `Gamma_H(M)`**, with H a subgroup of the units modulo M. It is not the
   Lean port's arbitrary open-compact `X_H` object. No general `X_H` period/A–J development was
   found in HOL.
3. **"Uniformization" here is torus uniformization of `Pic⁰`/`J`**, not analytic
   uniformization of the modular curve as `H/Gamma_H`. HOL has no such `H/Gamma_H`
   uniformization theorem.
4. **No Riemann bilinear relation** was found in HOL. The Manin pairing is a different
   modular-symbols intersection form and is not connected to `eperiod` or the period lattice.
5. **No equality of the two period lattices** was found: no HOL file mentions both
   `curve_period_lattice` and `gamma0_period_lattice`. The available bridge is the p-power
   isogeny between the `J_0` Tate module and the cusp-form period lattice.
6. **Bounded effort.** This note is based on targeted reading of the relevant files and file
   heads, not the whole 4-million-line proof. Search terms included `curve_period_lattice`,
   `gamma0_period_lattice`, `JONE_EIGENFORM_GALOIS_REP`,
   `RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL`, `JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY`,
   `MG_RB_REAL`, `MG_H_RIBET`, `eperiod`, `EICHLER_SHIMURA`, `manin_form`, and
   `gamma0_period_lattice`/`curve_period_lattice` intersection.
7. **Port-side status is moving.** The Lean reserve module still isolates `(C₁)` as a `sorry`;
   the exact remaining port cost and the availability of the `X_1`/`X_0` specializations should
   be re-measured against the current Lean tree before scheduling. This note proposes an
   architecture, not a completed port.
